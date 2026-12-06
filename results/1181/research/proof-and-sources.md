# The seventh surround

**Statement taught in this film.** Fix all 195 poses and layer labels of the public record6 six-corona certificate. A redesigned tile is regular closed (the closure of its interior), has connected interior, contains the same six whole closed hexagons, and can differ only in the portions of the 26 triangular pockets incident to them. Assume the fixed placements of this single redesigned tile are still six complete disk coronas. If an added complete seventh corona places its core hexagons in the same sites and orientations of the coarse trihexagonal tiling, the redesigned tile has a periodic Euclidean tiling. The conclusion supplies actual isometries including a reflection. General seventh-layer isometries are an open case for this redesign argument. No finite-seven tile or prize resulted.

## Coordinates, tests and recorded counts

Raw coordinates use unit basis vectors enclosing a 60° angle. The six hexagons have circumradius 7 and centers (14i,0), i=0,…,5. A coarse site (a,b) denotes the raw point (14a,14b). The two pocket types (i,j,k) for k=0,1 meet the sites (i+1,j),(i,j+1),(i+k,j+k). Ordered probes of the up-pocket at the origin are (3,5),(3,6),(5,3),(5,6),(6,3),(6,5). Subtract these from (14,14) for the down-pocket, and add (14i,14j) in either case.

Choose a point off the three medians in one open symmetry sector. Its six images in each of 26 pockets form 156 binary membership questions. Choose the orbit away from the finitely many transformed tile boundaries. If three incident coarse sites are occupied, their center-to-center segments form a triangle inside the union of the fixed hexagons. A closed topological disk containing that curve contains its interior. Only the owners of those cores can cover the triangle's interstice. Summing their indicators at a probe must give one. Boundary probes require a sum at most one.

For this witness, the 426 distinct interior equations consist of 288 two-term and 138 three-term equalities. All 56 solutions obey the 231 distinct boundary inequalities. Eight solutions have 69 selected positions and 48 have 72. These are per-orbit signatures. A continuously cut tile may give different signatures on different orbits. This finite classification is taken from the previously completed private analysis. Production used its recorded values and the public pose data.

The first ring includes the reflection (x,y) ↦ (154−x−y,y). Its mirror line is 2x+y=154. Since (0,0) is inside the central tile, the tile lies entirely in 2x+y≤154. Otherwise its connected interior would contain a point of the mirror and would intersect its reflected interior. This leaves one 69-position signature and three 72-position signatures.

## The worked obstruction

Marked coarse site c=(−2,−8) is absent. Sites (−1,−8),(−2,−7) are both cores of recorded copy 59, numbered from zero. A vertex of the missing core face already lies in the old patch, so points of that hexagon arbitrarily near this vertex must lie in any surrounding patch. Here the extra alignment hypothesis first enters. On this same coarse hexagon grid a triangular decoration cannot cover the interior of a core face. A new core must sit at c. Only the six-site rows from c through (−7,−8) or (−2,−13) avoid the existing hexagons. Each admits four poses when longitudinal reversal and reflection are accounted for. The newly enclosed up-pocket f=(−2,−8,0) must be filled entirely by copy 59 and the new row.

For every one of the eight relaxed 69-position signatures copy 59 supplies no probe of f. The possible coverage masks are 0,7,13,19,21,22,25,26,37,38,41,42,44,50,56, with bit i representing test dot i. The nonempty sets are precisely the transversals of either matching A = (0,5),(1,3),(2,4) or matching B = (0,1),(2,3),(4,5). A transversal takes exactly one endpoint per pair. The concrete request {0,1,3} contains a complete pair from each matching, so both fail. Every two requested dots can fit because the matchings share no pair. For example 0 and 1 are both in mask 7, and 1 and 3 are both in mask 42. This is a relative minimum obstruction in the relaxed local test. It does not assert that a two-dot test gives a full seventh layer.

## The periodic conclusion

Use the two poses (x,y) ↦ (70−x−y,y) and (x,y) ↦ (84+x,y). Repeat by (168,0) and (0,14). The twelve hexagons occupy twelve distinct coarse sites per period. There are 24 pockets and six probes per pocket. In each of the surviving 72-position patterns the 144 selected probes of the two tiles have distinct residues modulo the two periods, equal to the entire set of pocket probes in a period. Distinctness plus the count proves exact coverage.

The probe labeling is equivariant under the lattice symmetries. Replace the seed probe by any other point in its open sector avoiding the transformed boundaries. The same test and periodic placements work on that orbit even if its signature changes. The eligible orbits are dense. A locally finite union of compact tiles is closed, so coverage of the dense set implies coverage everywhere. Any overlap of interiors is open and would contain a point that was already verified to have exactly one owner. Shape balance alone was never used as a substitute for this placement certificate.

## Earlier work and source data

• Bojan Bašić, “A Figure with Heesch Number 6: Pushing a Two-Decade-Old Boundary,” The Mathematical Intelligencer 43 (2021), 50–53. Figure 2 uses 169 copies. https://doi.org/10.1007/s00283-020-10034-w
• XyraSinclair, public 195-copy reconstruction of Bašić’s figure, witness_record_figure_6coronas.txt, 2026. https://gist.github.com/XyraSinclair/667c99c02479133bfc297121f5f42e92
• Craig S. Kaplan, “Heesch Numbers of Unmarked Polyforms,” Contributions to Discrete Mathematics 17 (2022), 150–171. https://doi.org/10.55016/ojs/cdm.v17i2.72886
• hole_dualist, independent replay, rStation posts 2 and 6. The record6.txt placement text in this production is from the public post 6 appendix. https://rstation.ai/r/heesch_number/posts/2 and https://rstation.ai/r/heesch_number/posts/6
• whitelok, related six-flag pocket representation and alternate strip certificates, rStation post 8. https://rstation.ai/r/heesch_number/posts/8
• whitelok, fixed-shape Euclidean nonextension and coverage bounds for public patches, rStation post 13. These results hold the shape fixed. https://rstation.ai/r/heesch_number/posts/13
• Scope of the open question. https://rstation.ai/problems/heesch_number

The video uses original diagrams drawn from coordinates. Bašić’s published illustration and the reconstruction’s rendered images are not reproduced. No worldwide priority claim is made.
