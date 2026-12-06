"""Run both checks on Linux using preinstalled Lean and mathlib artifacts."""
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

def sample():
    shared = Path("/workspace/shared/math-open-100-20261130/resources.py")
    if shared.is_file():
        s = json.loads(subprocess.check_output([sys.executable, "-B", str(shared)]))
    else:
        def cpu():
            row = [int(x) for x in Path("/proc/stat").read_text().splitlines()[0].split()[1:9]]
            return sum(row), row[3]
        a, i = cpu()
        time.sleep(1)
        b, j = cpu()
        mem = {line.split(":")[0]: int(line.split()[1]) for line in
               Path("/proc/meminfo").read_text().splitlines() if line.startswith(("MemTotal:", "MemAvailable:"))}
        disk = shutil.disk_usage(".")
        pct = [100*(1-(j-i)/max(1,b-a)), 100*os.getloadavg()[0]/len(os.sched_getaffinity(0)),
               100*(1-mem["MemAvailable"]/mem["MemTotal"]), 100*disk.used/disk.total]
        s = {"cpu_load_ram_disk_pct": [round(x, 1) for x in pct], "launch_safe": max(pct)<75}
    print(json.dumps(s), flush=True)
    if not s["launch_safe"]:
        raise SystemExit("Resource sample above the launch threshold.")

def run(args, source, env, ram_mib, address_mib, seconds):
    sample()
    core = min(os.sched_getaffinity(0))
    def limits():
        os.sched_setaffinity(0, {core})
        os.nice(15)
        resource.setrlimit(resource.RLIMIT_AS, (address_mib << 20, address_mib << 20))
        resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))
    start = time.monotonic()
    p = subprocess.Popen(args, stdin=subprocess.PIPE, env=env, preexec_fn=limits)
    try:
        p.stdin.write(source)
        p.stdin.close()
        while p.poll() is None:
            if time.monotonic() - start > seconds:
                raise SystemExit("Wall-time limit reached.")
            try:
                status = Path(f"/proc/{p.pid}/status").read_text()
            except FileNotFoundError:
                continue
            for row in status.splitlines():
                if row.startswith("VmRSS:") and int(row.split()[1]) > ram_mib * 1024:
                    raise SystemExit("RSS limit reached.")
            time.sleep(0.1)
        if p.returncode:
            raise SystemExit(p.returncode)
        print(f"exit=0 elapsed={time.monotonic()-start:.2f}s", flush=True)
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()

def verify(lean, mathlib, proof, checker):
    root = Path(mathlib).resolve()
    libdirs = [root / ".lake/build/lib/lean", *sorted(root.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libdirs)), OMP_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1", LEAN_NUM_THREADS="1", MIMALLOC_ARENA_RESERVE="32768")
    run([str(Path(lean).resolve() / "bin/lean"), "-j1", "-DElab.async=false", "--stdin"],
        proof, env, 1900, 12288, 105)
    run([sys.executable, "-B", "-"], checker, env, 256, 512, 60)

if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: python3 verify.py LEAN_ROOT MATHLIB_ROOT")
    directory = Path(__file__).resolve().parent
    verify(*sys.argv[1:], (directory / "ConnectedSubtraction386.lean").read_bytes(),
           (directory / "check_graphs.py").read_bytes())
