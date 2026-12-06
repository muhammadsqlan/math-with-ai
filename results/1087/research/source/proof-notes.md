# The six-box bound

Let Q = [0,1]³. A box is the product of three closed intervals of positive lengths; all faces are parallel to the coordinate planes. Six boxes have disjoint interiors and cover Q. For each box B, A(B) is the two-dimensional area of its boundary inside (0,1)³. Thus a face on the outer cube wall contributes zero. Any other face contributes its full rectangular area, since its rim has area zero. If several neighbors tile that face, their areas add to the same face area. When scoring both neighbors, each counts its own contact. The objective is the largest of the six individual scores.

**Result.** The smallest attainable value of max A(B) is 7/8. The same value holds with the additional requirement that each box have volume at most 1/2.

## Attainment

Castejón and Ostrovskii describe the following construction in §3.2 of *Minimum congestion spanning trees of grids and discrete toruses*, in the proof of Theorem 4, author PDF p. 5. At height 5/8 cut the cube horizontally. Split the upper layer at y = 1/2. Split the lower layer at x = 1/2 and y = 1/2.

- A top box has dimensions 1 × 1/2 × 3/8. Its underside has area 1/2, including both patches touching the two lower neighbors. Its shared vertical face has area 3/8. Its score is 7/8 and its volume is 3/16.
- A bottom box has dimensions 1/2 × 1/2 × 5/8. Its interior horizontal face has area 1/4. Two vertical faces each have area 5/16. Its score is 14/16 = 7/8 and its volume is 5/32.

## Lower bound

Assume every individual score is strictly less than 7/8. Below, a “corner” means a vertex of the big cube, and “width” means one of a box's side lengths.

### Count owned vertices

A box spanning the cube in two directions has an internal face of area 1. The full cube cannot be one piece of a six-piece positive-volume partition. A box can therefore contain zero, one, or two cube vertices. If it contains two, the segment joining them is a cube edge. Each vertex is in exactly one box: two boxes sharing a cube vertex would both contain a small open cube next to it.

Let E, C, F count the boxes with two, one, and zero vertices. Then E+C+F=6 and 2E+C=8. The triples (E,C,F) are (4,0,2), (3,2,1), or (2,4,0).

### Use volume

1. A two-vertex box spans its owned edge. Its two transverse side lengths u,v give A=u+v and V=uv. From (u−v)²≥0 we get V ≤ (u+v)²/4 < 49/256. If u≥1/2, then V < u(7/8−u) ≤ 3/16. The last inequality follows from (u−1/2)(u−3/8)≥0.
2. A one-vertex box with side lengths a,b,c has A=ab+ac+bc. Its three face areas multiply to V². The arithmetic–geometric mean inequality gives V²≤(A/3)³<(7/24)³, so V<81/512.
3. A no-vertex box misses both cube walls in at least one direction. If it spans no direction, every direction contributes at least one face and at least one contributes two. The product of the three area contributions is at least 2V², hence V²<(7/24)³/2. If it spans one direction, let u,v be its transverse widths. One transverse interval misses both outer walls, so, after naming the widths appropriately, A≥u+2v. Then 8V=8uv≤(u+2v)²<(7/8)². In either case V<29/256.

Four edge boxes and two no-vertex boxes hold total volume strictly below (4·49+2·29)/256 = 254/256. They cannot fill Q.

With three edge boxes, if any transverse width is at least 1/2, the improved limit gives a strict upper bound of
3/16 + 2·49/256 + 2·81/512 + 29/256 = 1
for the total. Hence all three edge boxes are thin in both transverse directions. Of the twelve cube edges, remove their three owned edges and at most six edges incident to the two single-corner boxes' vertices. At least three edges remain. A single-corner box can touch cube edges only at its three incident edges. A thin two-vertex box cannot reach the midpoint of an unowned edge: any such edge it touches is transverse and it extends less than halfway from an endpoint. Thus the unique no-vertex box must contain at least three of the remaining midpoints. Because it misses both outer walls along one axis, the only cube edges it can touch run along that axis. Meeting three of these four parallel edges would span both of the other axes. This contradicts the unit-face observation.

### The layouts with two edge boxes

The four other boxes each own one corner. The two owned cube edges are disjoint. After rotating or reflecting the cube they are parallel (on adjacent or diagonally opposite corners of an end face), or perpendicular on opposite cube faces. Looking along an edge of Q, its coverage splits between the owners of its endpoints when these are distinct. In this case every box owns a vertex, so any box meeting the interior of that cube edge must also contain one of its endpoints. These edge splits determine the end coordinates below. The formal endpoint classification, including permutations and reflections, is in the bundled proof archive.

**The wide-strip test.** Suppose one strip in an end face has width w≥1/2. The edge box uses transverse length t in that strip, so w+t<7/8 forces t<3/8. The two corner boxes filling the rest in depth have side lengths w and 1−t and depths adding to one. One has depth ≥1/2. Its score is strictly greater than (1/2)(1/2) + 2(1/2)(5/8) = 7/8.

For parallel edges each end face is tiled by four rectangles anchored at its four corners. If the top and bottom edge division points have horizontal coordinates u,v, and the left and right division heights are l,r, adding the four corner areas gives 1+(u−v)(l−r), up to the choice of the vertical orientation. Their areas sum to 1; hence u=v or l=r. There is a cut across the square. For diagonally opposite edge boxes, their fixed footprints determine the end-face divisions at both ends. Whichever orientation provides the full cut, its wider strip contains an edge footprint and the two complementary corner boxes in depth. Apply the wide-strip test.

For adjacent parallel edges, orient their footprints along one side of the end face. If their heights differ, the full-cut identity forces the opposite division to align with their shared division at both ends. The wider strip again gives the test. If the two heights are equal, their common height t is below 3/8, since the wider edge footprint has width at least 1/2. The far layer then has thickness 1−t>5/8. One of its four corner boxes covers the center of its outside face. Both of that box's side lengths along the face are at least 1/2, so the same three-face estimate applies.

For perpendicular edges put the top edge box at [0,1]×[0,a]×[d,1] and the bottom edge box at [0,c]×[0,1]×[0,d]. Their scores a+1−d and c+d would both be below 7/8, so a+c<3/4. The other four boxes extend from their respective top or bottom corners. The splits on cube edges fix all their vertical endpoints except the split at height s on the far vertical edge.

If s=d, one of the two uniform layers has height at least 1/2. Its perpendicular edge strip and two other corner boxes give the wide-strip test. If s≠d, write p for the x split among the upper corner boxes and q for the y split among the lower corner boxes. The two far boxes have footprints [p,1]×[a,1] and [c,1]×[q,1]. The area identity from adding all six volumes is
(s−d)·((1−c)(1−q)−(1−p)(1−a))=0.
Thus the far footprints have equal area. Disjointness in a horizontal slice between s and d forces one footprint to contain the other: for s<d we get c≤p and q≤a, and for d<s we get p≤c and a≤q. Equal area and positive widths force p=c and q=a. The far pair is a vertical stack with common base (1−a)×(1−c); its larger height h is at least 1/2. The base area is 1−a−c+ac>1/4. Its two side lengths sum to 2−a−c>5/4. Hence the larger box scores more than 1/4+(1/2)(5/4)=7/8.

All three vertex counts lead to a contradiction. This proves the lower bound; the explicit six pieces attain it.

## Verification and sources

The original written argument treats arbitrary real endpoints. The discovery-stage Lean checks included area arithmetic, volume estimates and local layout inequalities. The later nine-file private development connects every geometric partition to the verified cases. A fresh, offline replay with Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b checked Audit1087.six_box_lower_bound, Audit1087.six_box_sharp and Audit1087.six_box_balanced_sharp. Their axiom reports list propext, Classical.choice and Quot.sound. The theorem proves existence of a minimizer and its value. Uniqueness of the equality construction is a separate question.

- Castejón and Ostrovskii, §3.2, proof of Theorem 4, example attaining 7/8. https://facpub.stjohns.edu/ostrovsm/CastejonOstrovskii.pdf#page=5 and https://doi.org/10.7151/dmgt.1461
- Law and Ostrovskii, §2, Theorem 1 and Figure 1. Their allowed pieces are finite unions of boxes. Stepped pieces attain √15−3<7/8. https://facpub.stjohns.edu/ostrovsm/Products.pdf#page=2
- Lago Gómez, Theorems 1–2, concerns a different objective, the sum of areas for integer-sided tilings. https://arxiv.org/html/2607.15894v1

The attribution above describes the sources checked for the scope of this lesson. It makes no claim about who first proved the lower bound.
