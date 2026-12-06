"""Check the three artifacts sequentially on a single low-priority Linux CPU."""
import argparse
import glob
import io
import os
from pathlib import Path
import resource
import subprocess
import sys
import time
import zipfile

parser = argparse.ArgumentParser()
parser.add_argument("--lean19", required=True)
parser.add_argument("--mathlib", required=True)
parser.add_argument("--lean36", required=True)
parser.add_argument("--cpu", type=int)
parser.add_argument("--archive-stdin", action="store_true",
                    help="read the replay bundle from standard input")
args = parser.parse_args()

allowed = sorted(os.sched_getaffinity(0))
cpu = args.cpu if args.cpu is not None else allowed[-1]
if cpu not in allowed:
    raise SystemExit(f"CPU {cpu} is outside affinity {allowed}")
with open("/proc/meminfo") as f:
    mem_kib = int(next(line for line in f if line.startswith("MemAvailable:")).split()[1])
print(f"Allowed CPUs {allowed}, selected {cpu}, available memory {mem_kib} KiB",
      flush=True)
archive = zipfile.ZipFile(io.BytesIO(sys.stdin.buffer.read())) if args.archive_stdin else None

def source(name):
    if archive is not None:
        return archive.read(name)
    return Path(__file__).resolve().with_name(name).read_bytes()

def limited_run(label, command, data, environment, wall, cpu_seconds, virtual_gib, rss_kib):
    def limit_soft_hard(kind, limit):
        soft, hard = resource.getrlimit(kind)
        if hard != resource.RLIM_INFINITY:
            limit = min(limit, hard)
        if soft != resource.RLIM_INFINITY:
            limit = min(limit, soft)
        resource.setrlimit(kind, (limit, limit))

    def restrict_child():
        os.sched_setaffinity(0, {cpu})
        current = os.getpriority(os.PRIO_PROCESS, 0)
        if current < 15:
            os.nice(15-current)
        limit_soft_hard(resource.RLIMIT_CPU, cpu_seconds)
        limit_soft_hard(resource.RLIMIT_AS, virtual_gib*1024**3)

    start = time.monotonic()
    peak = 0
    proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=environment, preexec_fn=restrict_child)
    proc.stdin.write(data)
    proc.stdin.close()
    while proc.poll() is None:
        try:
            with open(f"/proc/{proc.pid}/status") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        peak = max(peak, int(line.split()[1]))
                        break
        except FileNotFoundError:
            pass
        if peak > rss_kib or time.monotonic()-start > wall:
            proc.kill()
        time.sleep(0.07)
    out = proc.stdout.read().decode()
    print(out, end="")
    print(f"{label} exit {proc.returncode}, peak sampled RSS {peak} KiB, elapsed {time.monotonic()-start:.2f}s",
          flush=True)
    if proc.returncode or "sorryAx" in out:
        raise SystemExit(f"{label} failed")

env = os.environ.copy()
env.pop("LEAN_PATH", None)
root = Path(args.mathlib).resolve()
paths = [str(root/".lake/build/lib/lean")]
paths += sorted(glob.glob(str(root/".lake/packages/*/.lake/build/lib/lean")))
env19 = dict(env, LEAN_PATH=os.pathsep.join(paths))
limited_run("Full real theorem", [args.lean19, "-j1", "--stdin"], source("Gap1007.lean"),
            env19, 145, 140, 8, 3*1024**2)
limited_run("Original comparisons", [args.lean36, "-j1", "--stdin"], source("OriginalComparisons.lean"),
            env, 145, 140, 8, 3*1024**2)
limited_run("Rational intervals", [sys.executable, "-I", "-"], source("decimal_check.py"),
            env, 30, 24, 1, 512*1024)
