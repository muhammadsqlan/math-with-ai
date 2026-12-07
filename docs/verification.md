# Verification

Every record links to its supporting text. The catalog uses three labels.

- **Audit** links to an archived examination of the statement, argument or computation. The report identifies the scope of the examination.
- **Written notes** links to a proof, working paper or mathematical notes.
- **Exposition** is a written explanation reconstructed from the surviving research material.

**Lean source** means that proof code is included. Some files establish arithmetic, a witness, a finite subcase or a conditional lemma. The result page and accompanying reports describe how that code relates to the mathematical claim. Independent human review and publication priority require their own evidence.

## Run the archive checks

From the repository root, with Python 3.9 or later and its standard library, run

```sh
python3 -B scripts/verify.py
```

The command checks every catalog path, verifies the original source hashes in the 33-module Lean receipt and runs the following exact calculations. Each program can also be run directly.

| Record | Calculation |
| --- | --- |
| [593](../results/593/research/check_math.py) | Weighted-voter probabilities using rational arithmetic |
| [1117](../results/1117/research/math_check.py) | Two finite Ferrers-diagram folding cases |
| [1342](../results/1342/research/mathdata.py) | Feasible forests and the matching upper certificate for 26/3 |
| [1381](../results/1381/research/check_math.py) | Three maximal-matching counts showing a strict dip |
| [1386](../results/1386/research/witness.py) | All neighbor sums for the weight-18 cylinder witness |
| [1464](../results/1464/research/source/proof.py) | Periodicity, maximality and density of the straight-tromino packing |
| [1499](../results/1499/research/verify.py) | The archived examples and rational comparisons for the odd-torus bound |

## Replay the recovered proofs

Eleven entries have proof code recovered from the original mathematical notes and archived research chats. Five prove the stated result and six prove a component or a finite case. The [Lean report](lean-status.md) gives the scope of each. The [replay manifest](../lean/recovered.json) records the toolchain, source digest and named declarations.

With Lean 4.36.0 on the path, run this command from the repository root to replay ten entries.

```sh
python3 -B scripts/replay_recovered.py --version 4.36.0 --output "$(mktemp -d)"
```

The quintic radius theorem uses Lean 4.19.0 and [mathlib at its v4.19.0 revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `archive` to the absolute path of this repository and run these commands in that mathlib checkout.

```sh
lake exe cache get Mathlib/Analysis/Complex/Polynomial/Basic.lean Mathlib/Tactic/ComputeDegree.lean
lake env python3 -B "$archive/scripts/replay_recovered.py" --version 4.19.0 --output "$(mktemp -d)"
```

The replay verifies each source digest, compiles the file and inspects the axioms of each named declaration. For #168 the original source uses three anonymous examples, which Lean checks during compilation. For #454 the original source defines the model and a new companion file repeats the 24 finite checks described in the research notes. [GitHub Actions replays](https://github.com/muhammadsqlan/math-with-ai/actions/workflows/recovered-lean.yml)

## Rebuild the November Lean project

The pinned project uses Lean 4.24.0 and its standard library. The original build receipt records each module and its digest. Some finite decisions use Lean’s native compiler. To reproduce the build with that toolchain installed, run

```sh
python3 -B lean/november-2026/verify.py --lean /path/to/lean
```

The other formal projects keep the versions, imports and replay instructions supplied by their respective authors. [November build receipt](../lean/november-2026/RECEIPT.json) · [November proof scope](../lean/november-2026/README.md)

GitHub Actions also builds the full 33-module November project with the official Linux release of Lean 4.24.0. The workflow checks the release digest before compilation. [Workflow runs](https://github.com/muhammadsqlan/math-with-ai/actions/workflows/verify.yml)
