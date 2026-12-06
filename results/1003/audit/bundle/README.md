# Pentahex fence audit · 1 December 2026

Read Audit.md for the statement, proofs, earlier literature and formalization boundary. Pentahex597.lean contains the complete checked Lean module. replay.py contains the independent geometric and arithmetic reconstruction. The two input reports are preserved byte for byte. replay.txt records the actual witness, counts, five final bounds, resource preflight and Lean axioms. SHA256SUMS lists the SHA-256 of every other member.

## Replay the Python

Extract the files together. Python 3.9 or newer on Linux suffices. The script first reconstructs both bounds and the witness from its embedded masks. When its companion files are present, it also compares all 500 entries with the Lean table and runs the original second certificate after verifying the source digest.

```sh
audit_cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
taskset -c "$audit_cpu" nice -n 15 timeout 60s prlimit --as=268435456:268435456 -- python3 -B replay.py
```

## Replay Lean

Use an existing built mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b, using leanprover/lean4:v4.19.0. Set MATHLIB_ROOT to the path of that checkout. The following command runs the kernel and the axiom reports from that environment.

```sh
audit_lean="$PWD/Pentahex597.lean"
cd "$MATHLIB_ROOT"
taskset -c "$audit_cpu" nice -n 15 timeout 150s prlimit --as=6442450944:6442450944 -- lake env lean -j1 -s8192 "$audit_lean"
```

The recorded check used CPU 2, nice value 15, one Lean worker, a 6 GiB address-space limit, an additional 2,400 MiB resident-memory guard and a 150-second deadline. Its peak child RSS was 2,174,228 KiB. Python had a 256 MiB address-space limit and a 60-second deadline. Resource preflight measured the host before starting the pinned computation. The source check runs with asynchronous elaboration disabled.

The exact-statement theorem takes the geometric reduction as an explicit argument. The witness score and uniqueness, finite enumerative arithmetic, determinant identities and five sector minima are unconditional. The complete proof of the geometric reduction is in Audit.md and 1003-attempt2.md.
