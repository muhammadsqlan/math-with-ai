# Independent verification of the 597 cell pentahex fence

**The maximum is 597 cells** for one copy of each of the 22 free pentahexes on the infinite hexagonal tiling. The occupied union is edge-connected and the score counts the largest single finite component of empty cells. The attaining fence has exactly one such component, and its pieces meet in a simple 22-cycle with one shared edge between consecutive pieces.

## Independent checks

A fresh inventory and boundary enumeration produced 22 free classes and 500 piece–vector entries. The 35 by 35 witness box contains 110 occupied cells, 518 exterior cells and 597 enclosed cells. A separate area calculation from the actual contact midpoints gives 4,980/8 − 1,836/72 = 597.

The first proof narrows the answer to 597 or 598. Its final multiset has upper bound 38,592,759,041 / 64,464,502. The second proof covers arbitrary contact graphs, including branches, repeated contacts and multiple holes. The separating cycle can use a subset of the pieces. Connectivity of the occupied union is unnecessary for the upper bound.

| Case | Least pair cost across six sectors | Upper bound on 144 times the hole size |
| ---: | ---: | ---: |
| 0 | 42 | 85,980 |
| 1 | 44 | 86,004 |
| 2 | 46 | 86,028 |
| 3 | 48 | 86,052 |
| 4 | 51 | 86,040 |

A 598-cell component requires 86,112. Two independent linear lower bounds for the pair costs, together with explicit attaining distributions, establish all five minima.

## Lean and written proofs

Lean 4.19.0 proves the 22-piece classification, the witness’s unique finite component, and its exact score of 597 on the infinite lattice. It also proves the table arithmetic, both determinant identities, the five six-sector minima, and the upper bound from the geometric inequalities. The general reduction from an arbitrary hole to the enumerated arcs and sector inequalities has a written proof. The Lean theorem `pentahexMaximum` states that reduction as an explicit hypothesis. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

## Prior literature

The 2024 workshop paper lists the pentahex maximum as unknown. The November 12, 2026 preprint and its November 30 author manuscript still pose the problem. The published tetrahex optimum of 35 uses the seven four-cell pieces. I found no earlier public 597 construction or proof in the December 1, 2026 search. The inventory and the reference-polygon method are prior work. [Workshop §3.6](https://arxiv.org/html/2411.10207v1#S3.SS6) · [November preprint §8](https://arxiv.org/html/2611.16883v1#S8) · [November 30 manuscript, p. 48](https://page.mi.fu-berlin.de/rote/Papers/pdf/Optimal%2Bpolyomino%2Bfences.pdf#page=48) · [Tetrahex theorem](https://doi.org/10.1515/dmvm-2025-0056)

## Portable verification archive

The archive contains the full independent audit, the checked Lean module, the Python replay, both original proofs and their verification logs. Copy and run the Python block below to save `pentahex-597-audit.zip` with owner-only permissions. It verifies the SHA-256 digest before writing. The archive is 49,839 bytes.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `d70e11ba4622b8ac20ba658fda2875de98f09e369bd5aec070a2c55c7789c88c`.
