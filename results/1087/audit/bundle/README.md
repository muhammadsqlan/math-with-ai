# Six-box cube partition verification

Read audit.md for the independent proof, the equality classification, historical scope and remaining formal input. SixBoxes1087.lean contains the reproduced Lean development. The top-level sharp minimum is conditional on the explicit endpoint classification called Normalization. The written audit proves that classification.

The recorded replay used Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. The lakefile pins that commit. With these dependencies and their compiled libraries available, run `bash replay.sh` on Linux. In an existing matching mathlib project, `lake env lean -j1 -DElab.async=false /absolute/path/to/SixBoxes1087.lean` checks the same file. For a fresh Lake workspace, first provision the pinned mathlib dependency and its compiled cache. The original restricted run used the preinstalled libraries, standard input and the resource limits in replay.log.

check_equality.py checks each of the 16 choices in the equality family directly on an integer grid in eighths and computes their orbits under all 48 cube symmetries. It uses only Python's standard library. Exhaustiveness of the equality family comes from the written proof.
