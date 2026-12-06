"""Measure peak resident memory and bound one serial verification subprocess."""
import ctypes
import os
import subprocess
import sys
import time
from pathlib import Path

LIMIT = 850 * 1024 * 1024


if os.name == "nt":
    from ctypes import wintypes
    class WindowsMemory(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("faults", wintypes.DWORD)] + [
            (name, ctypes.c_size_t) for name in ("peak_ws", "working_set", "peak_paged_pool", "paged_pool",
                "peak_nonpaged_pool", "nonpaged_pool", "pagefile", "peak_pagefile")]


def resident(proc, allow_trim=False):
    if os.name == "nt":
        mem = WindowsMemory()
        mem.cb = ctypes.sizeof(mem)
        if ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(proc._handle), ctypes.byref(mem), mem.cb):
            trimmed = False
            if allow_trim and mem.working_set > 740 * 1024 * 1024:
                # Release pageable memory owned by this child alone, leaving other applications untouched.
                trimmed = bool(ctypes.windll.psapi.EmptyWorkingSet(wintypes.HANDLE(proc._handle)))
            return mem.peak_ws, trimmed
        if proc.poll() is None:
            raise ctypes.WinError()
    elif sys.platform.startswith("linux"):
        try:
            for line in Path(f"/proc/{proc.pid}/status").read_text().splitlines():
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) * 1024, False
        except FileNotFoundError:
            pass
    elif proc.poll() is None:
        sample = subprocess.run(["ps", "-o", "rss=", "-p", str(proc.pid)], capture_output=True, text=True)
        if sample.stdout.strip():
            return int(sample.stdout.strip()) * 1024, False
    return 0, False


def run_monitored(cmd, cwd, env, output, stderr=None):
    """Redirect logs to named paths; enforce the resident guard and record the high water mark."""
    start = time.monotonic()
    with open(output, "wb") as stdout:
        err = open(stderr, "wb") if stderr is not None else None
        try:
            p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=stdout, stderr=err or subprocess.STDOUT)
            peak, trims = 0, 0
            limited = False
            try:
                while p.poll() is None:
                    measured, trimmed = resident(p, True)
                    peak = max(peak, measured)
                    trims += int(trimmed)
                    if peak > LIMIT:
                        limited = True
                        p.kill()
                        p.wait()
                        break
                    time.sleep(0.025)
                peak = max(peak, resident(p)[0])
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()
        finally:
            if err is not None:
                err.close()
    return {"exit": p.returncode, "peak_resident_bytes": peak, "resident_guard_triggered": limited, "working_set_trims": trims,
            "seconds": round(time.monotonic()-start, 3)}
