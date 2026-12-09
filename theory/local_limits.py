"""Resource guard for the Windows local experiment."""
import ctypes as ct
from ctypes import wintypes as wt
import os
import threading
import time


class BasicLimits(ct.Structure):
    _fields_ = [('process_time', ct.c_int64), ('job_time', ct.c_int64),
                ('flags', wt.DWORD), ('min_ws', ct.c_size_t), ('max_ws', ct.c_size_t),
                ('active', wt.DWORD), ('affinity', ct.c_size_t),
                ('priority', wt.DWORD), ('scheduling', wt.DWORD)]


class ExtendedLimits(ct.Structure):
    _fields_ = [('basic', BasicLimits), ('io', ct.c_uint64 * 6),
                ('process_memory', ct.c_size_t), ('job_memory', ct.c_size_t),
                ('peak_process', ct.c_size_t), ('peak_job', ct.c_size_t)]


def limit_process(cpu_index=-1):
    import psutil

    gib = 1 << 30
    free = psutil.virtual_memory().available
    allowed = psutil.Process().cpu_affinity()
    mem = min(512 << 20, (free - 2*gib)//2)
    if mem < 160 << 20 or len(allowed) < 4:
        raise RuntimeError(f'Insufficient local headroom: {free=} {allowed=}')
    psutil.Process().cpu_affinity([allowed[cpu_index]])
    api = ct.WinDLL('kernel32', use_last_error=True)
    api.CreateJobObjectW.restype = wt.HANDLE
    job = api.CreateJobObjectW(None, None)
    limits = ExtendedLimits()
    limits.basic.flags = 0x100  # JOB_OBJECT_LIMIT_PROCESS_MEMORY
    limits.process_memory = mem
    if not (job and api.SetInformationJobObject(wt.HANDLE(job), 9, ct.byref(limits), ct.sizeof(limits))
            and api.AssignProcessToJobObject(wt.HANDLE(job), wt.HANDLE(-1))):
        raise ct.WinError(ct.get_last_error())
    print(f'local resources: available={free}, hard process cap={mem}, CPU={allowed[cpu_index]}', flush=True)

    def guard():
        while True:
            time.sleep(0.5)
            if psutil.virtual_memory().available < 2*gib:
                print('Stopped for system memory headroom', flush=True)
                os._exit(75)

    threading.Thread(target=guard, daemon=True).start()
