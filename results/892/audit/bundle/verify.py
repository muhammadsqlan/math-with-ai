#!/usr/bin/env python3
"""Replay the #892 audit in a local Lean 4.19 / mathlib4 checkout on Linux."""
import argparse
import hashlib
import io
import tarfile
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument("--lean", required=True, type=Path, help="Lean 4.19.0 executable")
parser.add_argument("--mathlib", required=True, type=Path, help="Built 4.19 mathlib checkout")
parser.add_argument("--archive-stdin", action="store_true",
                    help="Read the .tar.xz archive on standard input instead of local members")
args = parser.parse_args()
root = Path.cwd() if args.archive_stdin else Path(__file__).resolve().parent
if args.archive_stdin:
    packed = tarfile.open(fileobj=io.BytesIO(sys.stdin.buffer.read()), mode='r:xz')
    def member(name):
        return packed.extractfile(name).read()
else:
    def member(name):
        return (root/name).read_bytes()
lean, mathlib = args.lean.resolve(), args.mathlib.resolve()
cpus = sorted(os.sched_getaffinity(0))
def sample():
    with open('/proc/stat') as f:
        v = list(map(int, f.readline().split()[1:9]))
    return sum(v), v[3]
samples = []
for _ in range(3):
    a, i = sample()
    time.sleep(1)
    b, j = sample()
    samples.append(100 * (b-a-j+i)/max(1, b-a))
with open('/proc/meminfo') as f:
    mem = {x.split(':')[0]: int(x.split()[1]) for x in f
           if x.startswith(('MemTotal:', 'MemAvailable:'))}
disk = shutil.disk_usage(root)
metrics = [*samples, 100 * (1-mem['MemAvailable']/mem['MemTotal']),
           100 * disk.used/disk.total, 100 * os.getloadavg()[0]/len(cpus)]
print('Preflight CPU samples, memory, disk, one-minute load per allowed CPU:',
      [round(x, 2) for x in metrics], flush=True)
if max(metrics) >= 75:
    sys.exit('Replay deferred by the shared preflight threshold of 75 percent.')
os.sched_setaffinity(0, {cpus[-1]})
if os.nice(0) < 15:
    os.nice(15-os.nice(0))
def limits(memory, seconds):
    def set_limits():
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))
    return set_limits
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "1"
env["LEAN_PATH"] = os.pathsep.join(map(str, [mathlib/'.lake/build/lib/lean',
    *sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
version = subprocess.check_output([lean, '--version'], text=True, timeout=10)
if 'version 4.19.0,' not in version:
    sys.exit(version)
commit = subprocess.check_output(['git', '-C', mathlib, 'rev-parse', 'HEAD'],
                                 text=True, timeout=10).strip()
if commit != 'c44e0c8ee63ca166450922a373c7409c5d26b00b':
    sys.exit('Unexpected mathlib commit '+commit)
source = member('Audit892.lean')
print(version.strip(), commit, 'source SHA-256', hashlib.sha256(source).hexdigest(), flush=True)
if re.search(rb'(?m)^\s*(?:axiom\s|sorry\b|admit\b)|\b(?:sorryAx|native_decide)\b', source):
    sys.exit('Proof shortcut detected')
cp = subprocess.run([lean, '-j1', '--stdin'], input=source, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, env=env, timeout=150,
                    preexec_fn=limits(6*1024**3, 148))
out = cp.stdout.decode()
print(out, end='', flush=True)
if cp.returncode or 'sorryAx' in out or 'error:' in out:
    sys.exit('Lean failed')
lines = [line for line in out.splitlines() if 'depends on axioms:' in line]
if len(lines) != source.count(b'#print axioms ') or any(
        not line.endswith('[propext, Classical.choice, Quot.sound]') for line in lines):
    sys.exit('The axiom inventory or declaration count differed.')
for name in ('six.py','test_transfers.py'):
    subprocess.run([sys.executable, '-B', '-c', member(name).decode()], check=True, timeout=65,
                   preexec_fn=limits(512*1024**2, 60))
