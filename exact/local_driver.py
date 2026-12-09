"""Resource-capped launcher for this project's local Windows and Linux runs."""

import ctypes as ct
import json
import os
import sys
from pathlib import Path


MIB = 1 << 20
RESERVE = 2048 * MIB


class MemoryStatus(ct.Structure):
    _fields_ = [("length", ct.c_uint32), ("load", ct.c_uint32)] + [
        (name, ct.c_uint64) for name in ("total", "available", "page", "page_free",
                                        "virtual", "virtual_free", "extended")]


class BasicLimits(ct.Structure):
    _fields_ = [("process_time", ct.c_int64), ("job_time", ct.c_int64),
                ("flags", ct.c_uint32), ("minimum_ws", ct.c_size_t),
                ("maximum_ws", ct.c_size_t), ("active", ct.c_uint32),
                ("affinity", ct.c_size_t), ("priority", ct.c_uint32),
                ("scheduling", ct.c_uint32)]


class ExtendedLimits(ct.Structure):
    _fields_ = [("basic", BasicLimits), ("io", ct.c_uint64 * 6),
                ("process_memory", ct.c_size_t), ("job_memory", ct.c_size_t),
                ("peak_process", ct.c_size_t), ("peak_job", ct.c_size_t)]


def free_bytes():
    if os.name == "nt":
        status = MemoryStatus()
        status.length = ct.sizeof(status)
        if not ct.windll.kernel32.GlobalMemoryStatusEx(ct.byref(status)):
            raise ct.WinError()
        return status.available
    with open("/proc/meminfo", encoding="ascii") as stream:
        for line in stream:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    raise RuntimeError("Available physical memory could not be read")


def check_pressure():
    if free_bytes() < RESERVE:
        raise RuntimeError("Stopped the restricted audit to restore the 2 GiB system reserve")


def restrict(memory_mib=128, minimum_mib=64, *, concurrent_jobs=2):
    """One CPU and an equal share of available memory after the system reserve."""
    available = free_bytes()
    limit = min(memory_mib * MIB, (available - RESERVE) // concurrent_jobs)
    if limit < minimum_mib * MIB:
        raise RuntimeError(f"Insufficient headroom: {available // MIB} MiB free")
    if os.name == "nt":
        kernel = ct.WinDLL("kernel32", use_last_error=True)
        mask, system_mask = ct.c_size_t(), ct.c_size_t()
        kernel.GetProcessAffinityMask.argtypes = [ct.c_void_p, ct.POINTER(ct.c_size_t), ct.POINTER(ct.c_size_t)]
        if not kernel.GetProcessAffinityMask(-1, ct.byref(mask), ct.byref(system_mask)):
            raise ct.WinError(ct.get_last_error())
        cpus = [i for i in range(ct.sizeof(mask) * 8) if mask.value & (1 << i)]
    else:
        cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < 3:
        raise RuntimeError(f"Only {len(cpus)} logical CPUs available")
    cpu = cpus[len(cpus) // 2]
    if os.name == "nt":
        kernel.CreateJobObjectW.restype = ct.c_void_p
        job = kernel.CreateJobObjectW(None, None)
        limits = ExtendedLimits()
        limits.basic.flags = 0x10 | 0x200  # JOB_OBJECT_LIMIT_AFFINITY | JOB_OBJECT_LIMIT_JOB_MEMORY
        limits.basic.affinity = 1 << cpu
        limits.job_memory = limit
        kernel.SetInformationJobObject.argtypes = [ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_uint32]
        kernel.AssignProcessToJobObject.argtypes = [ct.c_void_p, ct.c_void_p]
        if not (job and kernel.SetInformationJobObject(job, 9, ct.byref(limits), ct.sizeof(limits))
                and kernel.AssignProcessToJobObject(job, -1)):
            raise ct.WinError(ct.get_last_error())
        # The job handle lives until process exit, so children inherit these caps.
    else:
        import resource
        os.sched_setaffinity(0, {cpu})
        _, inherited = resource.getrlimit(resource.RLIMIT_AS)
        if inherited != resource.RLIM_INFINITY:
            limit = min(inherited, limit)
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    return {"logical_cpus": len(cpus), "available_mib": available // MIB,
            "threads": 1, "cpu_id": cpu, "memory_limit_mib": limit // MIB}


def run():
    from .cyclic import Family, VERSION, census, controls, triangle_score
    root = Path.home() / ".local/share/openresearch/files/book-ramsey/exact-two-block-26"
    out = root / os.environ["ORX_RUN_ID"]
    print(json.dumps({"solver": VERSION, "python": sys.version, "seed": None,
                      "block": 13, "red": 3, "blue": 10, "output": str(out)}), flush=True)
    checks = controls()
    print(f"Compared {checks} six-vertex parameter/threshold combinations against explicit triangle counts.", flush=True)
    print('::orx:: {"phase":"census","step":0,"of":1}', flush=True)
    result = census(Family(13, 3, 10), out, check_pressure)
    for name, expected in [("lex", result["min_violated_then_excess"]),
                           ("excess", result["min_excess_then_violated"][::-1])]:
        graph = json.loads((out / f"best-{name}.json").read_text())
        if triangle_score(graph, 3, 10) != expected:
            raise ValueError(f"Witness {name} failed full labelled triangle check")
    print(json.dumps(result, sort_keys=True), flush=True)
    print("::orx:: " + json.dumps({"phase": "census", "step": 1, "of": 1, "m": {
        "covered": result["labelled_assignments"], "solutions": result["labelled_solutions"],
        "min_violated": result["min_violated_then_excess"][0],
        "min_excess": result["min_excess_then_violated"][0]}}), flush=True)
