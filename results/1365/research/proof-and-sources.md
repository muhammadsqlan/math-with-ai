# Mathematical review for film 1365

The film presents the privately reviewed 15 × 9 case. An open tour means a list of 135 distinct board squares, each occurring once, with absolute row and column changes 2 and 3 in either order at each step. The two endpoints are unrestricted. Rotation puts the rectangle in 9-row, 15-column coordinates.

Theorem 8 and Section 5 of Nur Narimah Mohd Yusof, Siew Hui Ong and Kok Bin Wong's paper explicitly leave this rectangle among the exceptional cases. It is dated 17 July 2026. [Original paper](https://www.mdpi.com/2227-7390/14/14/2601)

The literature check used both board orientations, the terms zebra and leaper, Hamilton path and traceability, and searches for a subsequent resolution of the exceptions. Jelliss discusses the 5 × 11 and 5 × 13 boards and other historical tours. Beluhov studies closed tours and sufficiently large boards. I found no published resolution of this exact case in the checked material. Priority remains unverified. [Jelliss, Zebra section](https://www.mayhematics.com/t/pl.htm) · [Beluhov](https://arxiv.org/abs/2104.13017)

## Exact obstruction

With one-based coordinates the 24 mint circles form X. Rows 1, 3, 7, 9 contain columns 2, 8, 14. Rows 2 and 8 contain columns 1, 3, 7, 9, 13, 15. The gold diamonds form its entire one-jump neighborhood. Rows 1, 3, 7, 9 contain columns 5 and 11. Rows 4 and 6 contain columns 4, 6, 10, 12. Row 5 contains all eight odd-numbered columns.

Every legal jump switches checkerboard color. The board has 68 even cells and 67 odd cells. A spanning path would start and finish on even cells. Thus each chosen odd cell has a successor. The 24 successors would be different and each would lie in the neighborhood. The predecessor of the earliest chosen cell is also a neighbor, and appears before every chosen cell. Therefore it differs from every successor. A set of size 24 cannot contain those 25 different squares.

## Reproduction

The reviewed private proof bundle `Zebra1365-FullLean.zip` contains `ExactZebra.lean`, its original check log, replay instructions and an independent finite verifier. For this film the reviewed Lean theorem `Zebra1365.no_open_tour` was replayed under Lean 4.19.0 with the installed mathlib, CPU affinity one, and a timeout. All six printed theorem axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. The verifier independently confirmed 135 cells, 324 undirected legal edges, the 67/68 split, and both 24-cell sets. The review covers every choice of endpoints on this particular rectangle. Questions for other rectangles remain separate.

The seven-stop diagram is an analogy in visit order. It marks positions 2, 4 and 6, identifies 3, 5 and 7 as their successors, then adds 1 as the predecessor of the first mark. In the final animation the row of visits and the 24 slots are hypothetical. Board coordinates are shown in the preceding scenes. The extra diamond is drawn outside the slot bank.
