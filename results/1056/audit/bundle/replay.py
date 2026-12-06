"""Replay the checks on Linux with an installed Lean 4.36.0 toolchain."""
import os
import pathlib
import resource
import shutil
import signal
import subprocess
import sys
import time


def replay(lean, source, verifier):
    cpus = os.sched_getaffinity(0)
    meminfo = pathlib.Path("/proc/meminfo").read_text().splitlines()
    available = int(next(x.split()[1] for x in meminfo if x.startswith("MemAvailable:")))
    cpu = max(cpus)
    print(f"Preflight: {len(cpus)} allowed CPUs, {available} KiB available memory, "
          f"load {os.getloadavg()[0]:.2f}; using CPU {cpu}", flush=True)
    if available <= 786432:
        raise SystemExit("Insufficient available memory for the configured Lean limit")
    os.sched_setaffinity(0, {cpu})
    os.nice(max(0, 15-os.getpriority(os.PRIO_PROCESS, 0)))

    def bounded(name, cmd, payload, wall, cpusec, vmem, rss_limit):
        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (vmem, vmem))
            resource.setrlimit(resource.RLIMIT_CPU, (cpusec, cpusec))
        start = time.monotonic()
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, start_new_session=True,
                              preexec_fn=limits) as p:
            p.stdin.write(payload.encode())
            p.stdin.close()
            while True:
                pid, status, usage = os.wait4(p.pid, os.WNOHANG)
                if pid:
                    p.returncode = os.waitstatus_to_exitcode(status)
                    break
                try:
                    lines = pathlib.Path(f"/proc/{p.pid}/status").read_text().splitlines()
                    rss = int(next(x.split()[1] for x in lines if x.startswith("VmRSS:")))
                except (StopIteration, FileNotFoundError, ProcessLookupError):
                    rss = 0
                if rss > rss_limit or time.monotonic() - start > wall:
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                time.sleep(0.05)
        print(f"{name}: exit {p.returncode}, peak {usage.ru_maxrss} KiB, "
              f"CPU {usage.ru_utime+usage.ru_stime:.2f}s, wall {time.monotonic()-start:.2f}s",
              flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)

    bounded("Version", [lean,"--version"], "", 10, 8, 8 << 30, 786432)
    bounded("Lean", [lean,"-j1","-DElab.async=false","-M640","--stdin"], source,
            85, 80, 8 << 30, 786432)
    bounded("Enumeration", [sys.executable,"-B","-"], verifier, 55, 50, 192 << 20, 196608)


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    lean = sys.argv[1] if len(sys.argv) == 2 else shutil.which("lean")
    if not lean:
        raise SystemExit("Pass the path to a Lean 4.36.0 binary")
    replay(lean, (here / "Coalescent1056.lean").read_text(),
           (here / "independent_check.py").read_text())
