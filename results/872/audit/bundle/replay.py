#!/usr/bin/env python3
"""Replay Open Math Chat 872 with a compiled mathlib checkout. No network access is used."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

MATHLIB_REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
SOURCE_SHA = "775cc90bd49f4971e1b57f3c0f96c39e91c02825767a2b1aadee03eea2e2b003"
NAMES = (
    "Audit872.probability_coverage", "Audit872.probability_sharp",
    "Audit872.sharp_left_limit", "Audit872.cdfUpper_eq", "Audit872.mode_tail",
    "OpenMath872.registered_coverage", "OpenMath872.registered_sharp",
    "OpenMath872.boundary_failure", "Audit872.beta_minus_uniform",
    "Audit872.atom_minus_uniform",
)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True, help="compiled mathlib4 checkout")
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--cpu", type=int, help="one allowed Linux CPU, default first allowed")
    parser.add_argument("--stdin", action="store_true", help="read Audit872.lean from standard input")
    args = parser.parse_args()
    if hasattr(os, "sched_getaffinity"):
        available = os.sched_getaffinity(0)
        cpu = min(available) if args.cpu is None else args.cpu
        if cpu not in available:
            parser.error("requested CPU is outside the allowed affinity mask")
        os.sched_setaffinity(0, {cpu})
    elif args.cpu is not None:
        parser.error("this platform does not expose Linux CPU affinity")
    if hasattr(os, "nice") and os.nice(0) < 15:
        os.nice(15 - os.nice(0))

    root = args.mathlib.resolve()
    binary = shutil.which(args.lean)
    if binary is None:
        parser.error("Lean 4.19.0 was not found; use --lean with its path")
    binary = os.path.abspath(binary)
    source = sys.stdin.buffer.read() if args.stdin else Path(__file__).with_name("Audit872.lean").read_bytes()
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        parser.error("source digest differs from the checked Audit872.lean")
    rev = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if rev != MATHLIB_REV:
        parser.error(f"mathlib revision {rev} differs from the checked revision")
    version = subprocess.check_output([binary, "--version"], cwd=root, text=True).strip()
    if "version 4.19.0," not in version:
        parser.error(f"unexpected toolchain: {version}")
    lib = root / ".lake/build/lib/lean"
    paths = [lib, *sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    run = subprocess.run([binary, "-j1", "--stdin"], cwd=root, env=env,
                         input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = run.stdout.decode("utf-8")
    print(version)
    print(f"mathlib {rev}")
    print(output, end="")
    if run.returncode:
        return run.returncode
    expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in NAMES]
    if output.splitlines() != expected:
        parser.error("the declarations or their axiom reports differ from the recorded output")
    return 0

if __name__ == "__main__":
    sys.exit(main())
