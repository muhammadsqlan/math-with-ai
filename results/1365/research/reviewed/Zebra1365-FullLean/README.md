# No open (2,3)-knight tour on the 15×9 board (#1365)

`Zebra1365.no_open_tour` rules out a spanning path through the 135 squares of a 9-row, 15-column board. The model uses `Fin 9 × Fin 15` and the exact ordinary, non-wrapping legal move: the absolute row and column differences are 2 and 3 in either order. A tour is a bijection from visit indices to squares whose consecutive visits are legal moves. The theorem is stronger than ruling out tours whose endpoints are nonadjacent: it rules out any spanning path.

The proof kernel-checks the original 24-square set `X`, the 24-square full neighbor set `N(X)` (both containments), and the 67-square minority color class. All moves alternate checkerboard colors; a path starting on the minority color would have 68 minority visits, which is impossible. The last square has the same color as the first. Every square in `X` therefore has a successor and a predecessor. Successors are distinct, and the predecessor of the first visited member of `X` lies before all those successors. Their 25 distinct neighbors contradict `|N(X)| = 24`.

This is one exception left out of Theorem 8 in [Mohd Yusof, Ong and Wong, On (2,3)-Knight’s Tours on Rectangular Chessboards](https://doi.org/10.3390/math14142601). Other boards are not covered. Correctness does not imply publication priority.

The transcript named an archival Lean proof whose file was unavailable on the connected computer. This is an independent reconstruction using the same exact sets and endpoint/Hall-style argument. The independent Python script additionally checks all 324 legal edges.

Run `./replay.sh` with Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b ready. Set LEAN_SETUP to the directory containing lean-4.19.0-linux and mathlib4 if using another computer. The theorem and finite checks are ordinary kernel proofs; only standard axioms appear. For the separate numerical audit, run `python3 verify1365.py`.
