# Open Math Chat 1087 independent verification

## Result

The minimum of the largest interior face area among partitions of the unit cube into six closed, positive-volume, axis-aligned boxes is 7/8. Interior face area is the two-dimensional area of a box boundary inside the open cube. The assertion allows nonguillotine layouts and arbitrary volumes. It gives the same minimum under the original per-box volume cap of 1/2.

Two boxes of size 1 by 1/2 by 3/8 form the upper layer in the published example. Four boxes of size 1/2 by 1/2 by 5/8 form the lower layer. The respective volumes are 3/16 and 5/32. The respective areas are 1/2 + 3/8 and 1/4 + 2(1/2)(5/8). The construction is due to Castejón and Ostrovskii. The potentially new conclusion is its optimality within the single-box class. [Published article, §3.2, pp. 515–516](https://doi.org/10.7151/dmgt.1461) · [Authors’ text, p. 5](https://facpub.stjohns.edu/ostrovsm/CastejonOstrovskii.pdf#page=5)

## Corner and midpoint counts

Write \(A\) for the interior face area of a box with side lengths \(x,y,z\). If \(f,g,k\) count its inward faces perpendicular to the three axes, then \(A=fyz+gxz+kxy\). Edges have zero area, so T-junctions do not change this formula. Suppose every area is at most 7/8. A box spanning two axes has an inward face of area one. The whole cube cannot be a piece because the five other pieces have positive volume.

At a cube vertex two owners would overlap on the inward side in every coordinate. Coverage gives one owner. A piece may own zero, one or two vertices. A piece owning two contains a cube edge and has area \(u+v\) and volume \(uv\), for transverse widths \(u,v\). Hence \(uv\le49/256\). If \(u\ge1/2\), then \(uv\le u(7/8-u)\le3/16\), since \((u-1/2)(u-3/8)\ge0\).

A nonspanning piece satisfies \(27fgk(xyz)^2\le A^3\) by AM–GM. A one-vertex piece has \(fgk=1\), so its volume is less than \(81/512\). A zero-vertex piece has \(fgk\ge2\) when it spans no axis, giving a volume less than \(9/80\). A zero-vertex piece spanning one axis has \(A=fv+gu\) and \(fg\ge2\), hence \(uv\le (7/8)^2/8=49/512<9/80\). The bound \(9/80\) is a convenient strengthening of the submitted \(29/256\).

Let \(e\) count the pieces owning two vertices. The pieces owning one and zero vertices number \(8-2e\) and \(e-2\), so \(e=2,3,4\). If \(e=4\), total volume is at most \(4(49/256)+2(9/80)=317/320\). If \(e=3\) and even one transverse width is at least \(1/2\), total volume is at most \(3/16+2(49/256)+2(81/512)+9/80=1279/1280\). Both bounds contradict coverage. The same corner census appears under a different hypothesis in an integer-box problem. [Lago Gómez, Lemma 9](https://arxiv.org/html/2607.15894v1#S4)

If \(e=3\), all three edge boxes are therefore narrow in both transverse directions. Each covers exactly one cube-edge midpoint, on its own edge. A one-vertex box reaches at most three midpoints because every cube edge it meets has its owned vertex as an endpoint. For a zero-vertex box, some coordinate interval misses both cube endpoints. Every cube edge it meets must be parallel to that axis. Reaching three such edges would require both other intervals to span the cube. At most two midpoints are therefore available to it. Even allowing shared midpoints, the six pieces cover at most \(3+2\cdot3+2=11\) of the twelve. This eliminates \(e=3\), including when some areas equal \(7/8\).

## The three coordinate layouts

For the lower bound, suppose from now on that all six areas are strictly below 7/8. All six boxes own vertices. Any box that meets a cube edge contains an endpoint of that edge. Indeed, combine its owned vertex’s coordinate along the edge with the other two coordinates of a point of intersection. The product of intervals contains that new point. If the endpoint owners differ, only their two intervals cover the edge, and their lengths along it add to one. Any positive overlap along that edge would also give an interior overlap because both pieces extend inward from the same two exterior faces.

For parallel contained edges, take their direction as \(x\). On each \(x\)-end face there are four rectangles anchored at its four corners. With bottom and top split positions \(u,v\), and left and right split heights \(l,r\), area additivity gives \(ul+(1-u)r+v(1-l)+(1-v)(1-r)=1\), hence \((u-v)(l-r)=0\). This straight-cut lemma, including the factorization, appears in the earlier preprint. [Lago Gómez, Lemma 10](https://arxiv.org/html/2607.15894v1#S4)

* **Diagonally opposite footprints.** The two edge boxes fix all four splits, hence the same straight cut works on both end faces. Each strip has one edge box with transverse dimensions \(w,t\) and two complementary corner pieces with the shared dimensions \(w,1-t\). Their \(x\)-lengths sum to one. Choose the strip with \(w\ge1/2\). If the edge box has area below \(7/8\), then \(t<3/8\). At least one complementary piece has dimensions at least \(1/2,1/2\) and greater than \(5/8\), so its area exceeds \(1/4+2(1/2)(5/8)=7/8\).
* **Adjacent footprints.** Place them along the bottom of each end face. If their depths differ, the four-rectangle identity forces both end faces’ top splits to coincide with the bottom split. The preceding strip argument applies. If their common depth is \(t\), one footprint has width at least \(1/2\). Assuming all areas below \(7/8\) gives \(t<3/8\). All four other boxes have height \(1-t>5/8\). Whichever owns the center point of the opposite cube face has both planar lengths at least \(1/2\), giving the same strict contradiction.
* **Perpendicular contained edges.** Put the spanning boxes at \(T=[0,1]\times[0,a]\times[d,1]\) and \(D=[0,c]\times[0,1]\times[0,d]\). They meet along the edge at \(x=y=0\), so the displayed heights are complementary. The bounds for these two boxes give \(a+c\le3/4\). The remaining four boxes have the following coordinates, forced along the outer cube edges by the endpoint rule.

| Piece | \(x\) | \(y\) | \(z\) |
|---|---|---|---|
| \(U\) | \([0,p]\) | \([a,1]\) | \([d,1]\) |
| \(V\) | \([p,1]\) | \([a,1]\) | \([s,1]\) |
| \(W\) | \([c,1]\) | \([0,q]\) | \([0,d]\) |
| \(X\) | \([c,1]\) | \([q,1]\) | \([0,s]\) |

All six cut parameters lie strictly between zero and one. When \(s=d\), the taller layer has height at least \(1/2\), and its edge box and two corner boxes give the strip contradiction. When \(s\ne d\), compare a horizontal slice between \(s\) and \(d\). Its boxes are \(T,U,X\) for \(d<s\), or \(D,W,V\) for \(s<d\). In each slice, coverage on \(y=1\) gives \(p=c\), and coverage on \(x=1\) gives \(q=a\). One of \(V,X\) has height \(h\ge1/2\). Its area satisfies
\[
(1-c)(1-a)+h(2-a-c)
\ \ge\ 1-a-c+ac+\tfrac12(2-a-c)
\ \ge\ \tfrac78+ac>\tfrac78 .
\]
This includes the nonaligned middle slice. The Lean argument gets the same equations from separation and volume additivity. Specifically, \((s-d)[(1-c)(1-q)-(1-p)(1-a)]=0\). Separation orders the two bases in both coordinates, so equality of their positive areas gives equality of both side lengths.

## Equality

Keeping all six areas at most 7/8 forces \(e=2\) by the same volume and midpoint bounds. In each strip argument the wider strip must have width exactly \(1/2\). Any larger width forces its edge strip depth below \(3/8\) and gives a strict contradiction. Applying the argument to both half strips forces each edge-strip depth to be \(3/8\). Each remaining pair has complementary lengths, and each length must be exactly \(1/2\), since any greater length would give area above \(7/8\).

In the adjacent common-depth case the center argument forces \(t=3/8\), and the two edge boxes both have width \(1/2\). The opposite four rectangles have height \(5/8\). Their end square has a straight cut. A strip wider than \(1/2\), or a complementary length greater than \(1/2\) in a half-width strip, yields area above \(7/8\). Thus the opposite face is divided into four half-by-half squares. In the perpendicular case the nonaligned slice has strict excess \(ac>0\). The remaining case forces both horizontal layers to have height \(1/2\), their edge strips width \(3/8\), and both length splits \(1/2\).

Consequently every minimizer can be made from two thickness-\(1/2\) slabs. Viewed normally to their common face, each slab has a full-length strip of width \(3/8\), with the remaining width-\(5/8\) strip bisected in the long direction. The side carrying the first strip can be chosen independently in the two slabs. Conversely each such partition has area \(7/8\) for all six boxes. There are three classes up to cube symmetries and relabeling. The two strips occupy the same side, opposite sides, or adjacent sides of their common square. The contained cube edges distinguish the three possibilities. Exhaustiveness is a written deduction. The bundled exact-integer check verifies all sixteen choices, including the three orbit sizes 4, 4 and 8, and checks every grid cell and all six areas.

## Priority

* **Castejón and Ostrovskii, 2009.** Theorem 4 bounds graph congestion. Its proof on pp. 515–516 constructs six individual boxes and asks about an improvement with six pieces. The half-size condition is explicit in the discrete question on p. 519. Their construction already gives the sharp upper bound for the present class. [Published paper](https://doi.org/10.7151/dmgt.1461) · [Author manuscript](https://facpub.stjohns.edu/ostrovsm/CastejonOstrovskii.pdf#page=5)
* **Law and Ostrovskii, 2010.** Theorem 1 constructs six rectilinear bodies with volumes at most \(1/2\) and maximum interior area \(\sqrt{15}-3\), about 0.872983. A rectilinear body is a finite union of bricks. Figure 1 and the definitions of \(A_3,\ldots,A_6\) use stepped cross-sections. This proves a strict improvement for the broader six-piece question. Their theorem is an existence result. [Theorem 1 and Figure 1](https://facpub.stjohns.edu/ostrovsm/Products.pdf#page=2)
* **Lago Gómez, July 2026.** Theorems 1 and 2 address total surface or total interface in integer-sided tilings. Lemmas 9 and 10 contain the corner census under the paper’s own low-floating-area hypothesis and the four-corner straight-cut lemma. Both overlaps deserve attribution. The preprint’s total-area optima and its configuration analysis do not imply this per-piece minimax value. [Theorems 1–2](https://arxiv.org/abs/2607.15894) · [Lemmas 9–10 and Proposition 11](https://arxiv.org/html/2607.15894v1#S4)
* **Relative isoperimetry.** Chambers and Mouillé treat a single cubical set of prescribed volume in Theorem 1.7. Deng, Li and Liu’s preprint, revised November 9, 2026, treats a single arbitrary finite-perimeter set at fixed volume. Neither problem imposes a simultaneous six-box tiling. For instance a corner-anchored edge prism of volume \(1/6\) has area \(2/\sqrt6<7/8\), illustrating why a one-set bound at the average volume is insufficient. [Chambers and Mouillé](https://arxiv.org/html/2302.04382v2#S1) · [Deng, Li and Liu, v2](https://arxiv.org/abs/2610.08644v2)

Searches through December 1, 2026 covered the cited authors and work citing their graph-congestion papers, arXiv, archival and thesis records, and targeted searches of HAL, Zenodo and public mathematics forums. The queries used brick and cuboid dissections, relative perimeter, maximum internal boundary and min–max-boundary domain decomposition, together with both numerical constants. No earlier exact six-single-box lower bound was located. This is a provisional priority assessment.

## Lean and replay

The source defines legal positive-volume closed boxes by real endpoints in dimension three, pairwise separation by a coordinate, pointwise coverage of the whole cube and the interior face count for each axis. The unrestricted and balanced statements are both formal propositions. For positive-volume coordinate boxes, failure of separation in every coordinate gives three nonempty open overlaps. Choosing their midpoints gives an interior point common to both boxes. This identifies the Lean separation condition with the geometric one. The identification of the face-sum definition with two-dimensional boundary measure uses the elementary fact that the edges of finitely many rectangles have zero area. These interpretations are written. The replay proves that the unrestricted and balanced statements are equivalent. It proves volume additivity, unique vertex ownership, the corner and edge-midpoint censuses, the exclusions of \(e=3,4\), the exact edge-split law, the three explicit coordinate-layout bounds, and coverage, pairwise interior disjointness, volume cap and area for the attaining partition.

The remaining input for the general lower bound is named `Normalization`. Given a partition with four one-vertex and two two-vertex boxes, it says some piece relabeling, coordinate permutation and coordinate reflections put its endpoints into one of the three displayed families. The written edge-owner argument gives this step. The file proves the conditional theorem `sharp_of_normalization`. The complete lower bound and the equality classification above have written proofs. The initial report's original Lean source was unavailable on the shared mount. This source was reconstructed independently.

The only reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` were used. The audit ran with no filesystem writes from the compiler, one low-priority CPU and bounded address space, CPU time and wall time. The replay log records the exact run and peak resident memory.
