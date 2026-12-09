"""Run one local CPU search and preserve its best coloring and improvement trace."""

import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from verifier import evaluate


MIB = 1024**2
RESERVE = 2 * 1024 * MIB
MEMORY_LIMIT = 512 * MIB
ORDER = 25
PAIRS = tuple((u, v) for u in range(ORDER) for v in range(u + 1, ORDER))


def windows_limits():
    """Limit the runner and its descendants in a Windows job object."""
    from ctypes import wintypes as win

    class BasicLimits(ctypes.Structure):
        _fields_ = [
            ("process_time", ctypes.c_int64),
            ("job_time", ctypes.c_int64),
            ("flags", win.DWORD),
            ("min_working_set", ctypes.c_size_t),
            ("max_working_set", ctypes.c_size_t),
            ("process_count", win.DWORD),
            ("affinity", ctypes.c_size_t),
            ("priority", win.DWORD),
            ("scheduling", win.DWORD),
        ]

    class ExtendedLimits(ctypes.Structure):
        _fields_ = [
            ("basic", BasicLimits),
            ("io_counters", ctypes.c_uint64 * 6),
            ("process_memory", ctypes.c_size_t),
            ("job_memory", ctypes.c_size_t),
            ("peak_process_memory", ctypes.c_size_t),
            ("peak_job_memory", ctypes.c_size_t),
        ]

    class MemoryStatus(ctypes.Structure):
        _fields_ = [
            ("size", win.DWORD),
            ("load", win.DWORD),
            ("total_physical", ctypes.c_uint64),
            ("available_physical", ctypes.c_uint64),
            ("other", ctypes.c_uint64 * 5),
        ]

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.GetCurrentProcess.restype = win.HANDLE
    kernel.GetProcessAffinityMask.argtypes = [
        win.HANDLE, ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t)
    ]
    kernel.GlobalMemoryStatusEx.argtypes = [ctypes.POINTER(MemoryStatus)]
    kernel.CreateJobObjectW.argtypes = [ctypes.c_void_p, win.LPCWSTR]
    kernel.CreateJobObjectW.restype = win.HANDLE
    kernel.SetInformationJobObject.argtypes = [
        win.HANDLE, ctypes.c_int, ctypes.c_void_p, win.DWORD
    ]
    kernel.AssignProcessToJobObject.argtypes = [win.HANDLE, win.HANDLE]
    kernel.CloseHandle.argtypes = [win.HANDLE]

    def available():
        status = MemoryStatus()
        status.size = ctypes.sizeof(status)
        if not kernel.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError(ctypes.get_last_error())
        return status.available_physical

    process = kernel.GetCurrentProcess()
    process_mask = ctypes.c_size_t()
    system_mask = ctypes.c_size_t()
    if not kernel.GetProcessAffinityMask(process, ctypes.byref(process_mask), ctypes.byref(system_mask)):
        raise ctypes.WinError(ctypes.get_last_error())
    check_headroom(process_mask.value.bit_count(), available())
    limits = ExtendedLimits()
    limits.basic.flags = 0x10 | 0x200  # Job affinity and aggregate committed memory.
    limits.basic.affinity = 1 << (process_mask.value.bit_length() - 1)
    limits.job_memory = MEMORY_LIMIT
    job = kernel.CreateJobObjectW(None, None)
    if not job:
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        if not kernel.SetInformationJobObject(job, 9, ctypes.byref(limits), ctypes.sizeof(limits)):
            raise ctypes.WinError(ctypes.get_last_error())
        if not kernel.AssignProcessToJobObject(job, process):
            raise ctypes.WinError(ctypes.get_last_error())
    finally:
        # The job outlives this handle while its assigned processes still run.
        kernel.CloseHandle(job)
    return available


def check_headroom(cpus, available):
    if cpus < 3 or available < RESERVE + 2 * MEMORY_LIMIT:
        raise RuntimeError(f"Insufficient local headroom: {cpus} CPUs, {available // MIB} MiB free")
    print(json.dumps({"logical_cpus": cpus, "available_mib": available // MIB,
                      "threads": 1, "memory_limit_mib": MEMORY_LIMIT // MIB}), flush=True)


def apply_limits():
    if sys.platform == "win32":
        return windows_limits()
    import resource

    def available():
        return os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")

    cpus = os.sched_getaffinity(0)
    check_headroom(len(cpus), available())
    os.sched_setaffinity(0, {max(cpus)})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    return available


def report(phase, step, total, **metrics):
    print("::orx:: " + json.dumps({"phase": phase, "step": step, "of": total, "m": metrics}),
          flush=True)


def violations(graph):
    edges = {tuple(edge) for edge in graph["red_edges"]}
    neighbors = [set() for _ in range(graph["n"])]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    spines = []
    for u in range(graph["n"]):
        for v in range(u + 1, graph["n"]):
            red = (u, v) in edges
            pages = (len(neighbors[u] & neighbors[v]) if red
                     else graph["n"] - 2 - len(neighbors[u] | neighbors[v]))
            cap = 2 if red else 9
            if pages > cap:
                spines.append({"edge": [u, v], "color": "red" if red else "blue",
                               "pages": pages, "excess": pages - cap})
    return spines


def write_json(path, data):
    temporary = path.with_suffix(".tmp")
    payload = (json.dumps(data, separators=(",", ":")) + "\n").encode("utf-8")
    temporary.write_bytes(payload)
    temporary.replace(path)
    return hashlib.sha256(payload).hexdigest()


def save_best(output, graph, score, start):
    result = evaluate(graph)
    if (result["violated_spines"], result["excess_pages"]) != score:
        raise RuntimeError("Native best result disagrees with verifier")
    spines = violations(graph)
    if (len(spines), sum(spine["excess"] for spine in spines)) != score:
        raise RuntimeError("Exported violation list disagrees with verifier")
    degrees = [
        sum(vertex in edge for edge in graph["red_edges"]) for vertex in range(graph["n"])
    ]
    if min(degrees) < 8 or max(degrees) > 10:
        raise RuntimeError("Search exceeded the red-degree range")
    digest = write_json(output / "best.json", graph)
    write_json(output / "violations.json", spines)
    summary = dict(result, **start, sha256=digest, min_red_degree=min(degrees),
                   max_red_degree=max(degrees))
    write_json(output / "best_summary.json", summary)
    return summary


def neighborhood_starts():
    rows = json.loads(Path("certificates/neighborhood-starts.json").read_text(encoding="utf-8"))["starts"]
    if len(rows) != 3 or len({row["sha256"] for row in rows}) != 3:
        raise RuntimeError("Expected three previously reviewed starts")
    starts = []
    for row in rows:
        graph = row["graph"]
        raw = (json.dumps(graph, separators=(",", ":")) + "\n").encode("ascii")
        if graph["n"] != ORDER or hashlib.sha256(raw).hexdigest() != row["sha256"]:
            raise RuntimeError("Start does not match the recorded order and hash")
        result = evaluate(graph)
        edges = {tuple(edge) for edge in graph["red_edges"]}
        if not edges <= set(PAIRS):
            raise RuntimeError("Start has a noncanonical edge order")
        bits = "".join("1" if edge in edges else "0" for edge in PAIRS)
        starts.append((row["source"], bits))
        print(json.dumps({"neighborhood_start": row["source"], "sha256": row["sha256"],
                          "initial_score": [result["violated_spines"], result["excess_pages"]]}),
              flush=True)
    return starts


def run_search(exe, output, available, cases, smoke):
    output.mkdir(exist_ok=True)
    best = None
    with (output / "trace.jsonl").open("w", encoding="utf-8") as trace:
        report("search", 0, len(cases))
        for index, (seed, source, bits) in enumerate(cases, 1):
            if available() < RESERVE + MEMORY_LIMIT:
                print("Ending search at memory reserve", flush=True)
                break
            steps = 24 if smoke else 1200
            max_seconds = 3 if smoke else 20
            config = {"seed": seed, "mode": "neighborhood", "start": source}
            args = [str(exe), "neighborhood", str(seed), str(steps), str(max_seconds), bits]
            native_log = output / f"seed-{seed}.jsonl"
            error_log = output / f"seed-{seed}.stderr"
            started = monotonic()
            with native_log.open("wb") as stdout, error_log.open("wb") as stderr:
                child = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=stdout,
                                       stderr=stderr, timeout=max_seconds + 10)
            last = None
            with native_log.open(encoding="utf-8") as stdout:
                for line in stdout:
                    last = json.loads(line)
                    graph = last.pop("graph", None)
                    if last["event"] == "end":
                        last["elapsed_seconds"] = round(monotonic() - started, 3)
                    trace.write(json.dumps({**config, **last}) + "\n")
                    trace.flush()
                    score = last["violated_spines"], last["excess_pages"]
                    if graph is not None and (best is None or score < best):
                        best = score
                        summary = save_best(output, graph, score, dict(config, step=last["step"]))
                        print(json.dumps({"new_best": summary}), flush=True)
            if child.returncode != 0 or not last or last["event"] != "end":
                error = error_log.read_text(encoding="utf-8", errors="replace").strip()
                if (child.returncode & 0xffffffff) == 0xc0000005 and shutil.which("gdb"):
                    # Reproduce only startup, inside the same memory and CPU limits.
                    debug_args = args[:]
                    debug_args[3] = "1"
                    try:
                        subprocess.run(
                            ["gdb", "--batch", "-ex", "run", "-ex", "bt", "--args", *debug_args],
                            stdin=subprocess.DEVNULL, timeout=12, check=False,
                        )
                    except subprocess.TimeoutExpired:
                        print("Native startup diagnostic timed out", flush=True)
                raise RuntimeError(
                    f"Native search did not complete: {config}, exit={child.returncode} "
                    f"(0x{child.returncode & 0xffffffff:08x}), stderr={error!r}"
                )
            print(json.dumps({**config, **last}), flush=True)
            report("search", index, len(cases), best_violated_spines=best[0],
                   best_excess_pages=best[1])
            if last["reason"] in {"found", "memory"}:
                break
    if best is None:
        raise RuntimeError("No search seed ran")
    return best


def run(smoke=False):
    available = apply_limits()
    report("build", 0, 1)
    with tempfile.TemporaryDirectory(prefix="book-heuristic-") as tmp:
        scratch = Path(tmp)
        exe = scratch / ("heuristic.exe" if sys.platform == "win32" else "heuristic")
        compiler = "g++"
        print(subprocess.check_output([compiler, "--version"], text=True).splitlines()[0], flush=True)
        subprocess.run([compiler, "-std=c++14", "-O3", "-g", "-Wall", "-Wextra",
                        "-static-libgcc", "-static-libstdc++", "src/heuristic.cpp", "-o", str(exe)],
                       check=True, timeout=30)
        subprocess.run([str(exe), "check"], check=True, timeout=15)
        starts = neighborhood_starts()
        cases = [(202612600 + 2 * i + j, source, bits) for i, (source, bits) in enumerate(starts)
                 for j in range(1 if smoke else 2)]
        report("build", 1, 1)
        output = scratch / "smoke" if smoke else Path("heuristic-output")
        run_search(exe, output, available, cases, smoke)
        report("recheck", 0, 1)
        graph = json.loads((output / "best.json").read_text(encoding="utf-8"))
        result = evaluate(graph)
        print(json.dumps({"best_graph": graph, "verification": result}), flush=True)
        report("recheck", 1, 1, best_violated_spines=result["violated_spines"],
               best_excess_pages=result["excess_pages"], red_max=result["red_max"],
               blue_max=result["blue_max"])


if __name__ == "__main__":
    if sys.argv[1:] != ["--smoke"]:
        raise SystemExit("Usage: python -m experiments.heuristic --smoke")
    run(smoke=True)
