# An obstruction to folding a Ferrers diagram onto a cube

These mathematical notes accompany the original research record.

## The exact result

Orient an uncut Ferrers diagram with the full bottom row horizontal and the full left column vertical. These are finite nonempty unit-square downsets. If the width is W and height H, the following conditions are equivalent.

1. There exists a continuous map of the diagram onto the full surface of a unit cube that is an isometry on each cell.
2. There exists a valid folding onto the six cube faces in the published grid-folding model with quarter- and half-turn creases, layered coverage and an embedded separated realization ambient isotopic to the flat sheet.
3. W and H are both at least four and every cell in the northeast three-by-three block of the tight bounding box is empty. Equivalently the cell with zero-based lower-left index (W−3,H−3) is absent.

A valid folding gives a blueprint. For the converse implication through the test, name the physical horizontal-edge axis of column i by u_i and vertical-edge axis of row j by v_j. These are well defined because neighboring squares agree on their common edge and opposite edges of a unit square are parallel. Set u_0=X and v_0=Y. Since every column meets the bottom row, u_i is X or Z. Every row meets the left column, so v_j is Y or Z.

A square on an X-normal wall must have u_i=Z. All squares in that column then have v=Y and are in X-normal walls. Contiguous neighbors share a full edge, and opposite walls are disjoint, so the whole column lies on one signed wall. Each of the two X walls must thus occur in the bottom row. Neither can be column zero; they cannot be adjacent. The earlier index i satisfies 1≤i≤W−3, so W≥4. Interchanging the axes gives 1≤j≤H−3 with v_j=Z and H≥4. Cell (i,j) would have both edge axes Z, so it is absent. Downward closure forces all cells northeast of that absence to be empty. This includes the stated block.

Conversely, let s be the length of row H−3. Then 1≤s≤W−3. Its right boundary at the row's bottom ends at the point (s,H−3). This is a boundary grid vertex, even if it lies along a straight vertical segment of the staircase. Follow that interior staircase in opposite directions to reach the top and right bounding sides. Hence northeast is a valid corner for this point in the sense of the published theorem. Its horizontal and vertical distances to that corner are W−s≥3 and 3. Aichholzer, Lehner and Lindorfer's valid-corner theorem supplies a physical cube fold. The unrestricted disk-shaped polyomino question remains open.

## Worked pair

Rows (4,1,1,1), bottom to top, form a seven-square L. Its bottom row A,B,C,D reaches floor, right wall, top and left wall in that order. From A the upward arm E,F,G reaches back, top, front. F can lie over C. The nine top-right grid positions are all empty. Rows (4,2,1,1) have one more square at (1,1), joined to B and E. In a four-by-four box the required i and j must both be 1, so its two perpendicular edges would have to be parallel to Z.

The independent exact enumerator in `math_check.py` fixes the image and orientation of square A, enumerates all compatible maps of the remaining grid vertices to cube vertices, and counts those that cover six signed faces. The two examples respectively have 64 maps with 1 onto, and 48 with 0 onto. Physical validity for the L follows from the explicit folding and the valid-corner theorem.

## Verification scope and sources

The original Lean 4.36 check proved the discrete necessity implication. The later independent Lean 4.19 review verified both directions for a globally continuous Euclidean face-isometric blueprint onto the full cube surface. The physical separated-layer realization and ambient-isotopy sufficiency invoke the published theorem outside Lean. The video teaches the reviewed Ferrers result. Its scope is limited to Ferrers diagrams.

- Aichholzer et al., *Folding Polyominoes with Holes into a Cube*, Computational Geometry 93 (2021), 101700, §5. https://doi.org/10.1016/j.comgeo.2020.101700
- Oswin Aichholzer, Florian Lehner, Christian Lindorfer, *Folding polyominoes into cubes*, Journal of Computational Geometry 16(1) (2025), 601–634. https://doi.org/10.20382/jocg.v16i1a17
- The valid-corner condition and its physical construction are Theorem 8.2 in the preprint. https://arxiv.org/pdf/2402.14965v1#page=34
- Private independent review, `Publication-shortlist.md`, #1117, and `Ferrers1117-ExactBlueprint-Lean.zip`.
