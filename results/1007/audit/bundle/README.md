# Replaying the six-mark packing verification

The report is in AUDIT.md. Gap1007.lean is the complete proof of both uniform bounds. The last four commands print the axioms of the registered proposition, root uniqueness, the analytic bound and the rational bound.

Use Lean 4.19.0, commit 6caaee842e94, with mathlib4 commit c44e0c8ee63ca166450922a373c7409c5d26b00b and compiled dependencies. OriginalComparisons.lean uses the standard library of Lean 4.36.0. The independent interval check uses Python 3 with its standard library.

The Linux replay driver checks available CPU affinity and memory, pins each child to one CPU at niceness 15, enforces CPU and wall timeouts, and caps address space and sampled resident memory. It runs the checks sequentially. Give it the paths to the two Lean executables and the prebuilt mathlib directory. From the extracted directory run

```sh
python3 replay.py --lean19 /path/to/lean-4.19.0/bin/lean \
  --mathlib /path/to/mathlib4 --lean36 /path/to/lean-4.36.0/bin/lean
```

In an ordinary v4.19.0 mathlib project, the mathematical proof can also be run with `lake env lean -j1 /path/to/Gap1007.lean`. KernelOutput.txt records the original clean runs. DecimalOutput.txt records the separate exact-fraction enclosure check. SHA256SUMS covers all other content files, including the replay driver.
