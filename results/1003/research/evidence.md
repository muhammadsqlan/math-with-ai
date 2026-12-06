The 597-Cell Fence · Open Math 1003

Problem and score
Use each of the 22 free pentahexes exactly once in the regular hexagonal tiling. Each piece has five cells connected by shared edges. Translate, rotate or reflect pieces. The 110 occupied cells must be disjoint between pieces and their union edge-connected. A region consists of free cells linked by shared edges. The score is the size of the largest finite such component or zero when there is none.

Published problem sources
1. “Insights from a workshop on gamification of research in mathematics and computer science,” arXiv:2411.10207v1 (2024), §3.6, Pentahexes. https://arxiv.org/html/2411.10207v1#S3.SS6
2. Alexis Langlois-Rémillard et al., “Optimal Polyomino Fences,” arXiv:2611.16883v1 (2026), §2.1 for the fence convention, §4.1 for reference polygons, §8 for the 22-pentahex question. https://arxiv.org/html/2611.16883v1#S8
3. November 30 author manuscript, §8, p. 48. https://page.mi.fu-berlin.de/rote/Papers/pdf/Optimal%2Bpolyomino%2Bfences.pdf#page=48

Review scope
The private Open Math results-significance audit, revision 7, December 4, 2026, lists #1003 as a full mathematical result with a finite upper certificate and partial Lean coverage (Markdown line 84 and CSV line 60). The video uses the original discovery chat's attaining coordinates and proof. The original and later problem statements identify the question. No public solution giving the reviewed 597 maximum was found in the production check of December 5, 2026. This is a report of the checks performed and makes no worldwide priority claim.

The construction
The renderer imports the very same axial coordinates that the checker uses. Inside a padded 35-by-35 axial rectangle there are 1,225 cells. The fence occupies 110. Flooding free cells connected to the rectangle border reaches 518. The 597 remaining cells form one connected component. Directed neighbors are (1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1). Every cell outside the padded box connects to infinity. The small opening/closing ring is a separate illustration of the scoring rule.

The two-arrow example
Use adjacent 60-degree axis vectors e and n. One unit parallelogram (a rhombus) has determinant area one. The large teaching hexagon has axial vertices (0,0),(3,0),(3,3),(0,6),(-3,6),(-3,3). Replace the corner (0,0),(3,0),(3,3) by the two arrows (0,0) → (2,1) → (3,3). Their displacements are (2,1) and (1,2). Opening each one into its axial steps contributes a triangle of area one. Expanding both separately yields e,e,n,e,n,n. Moving the middle n past the next e gains one more rhombus, for e,e,e,n,n,n. The total cut is 3 units. This is an example in reference-polygon area units. The final conversion back to real cells includes the scale of the doubled contact coordinates.

How the global bound uses this loss
For any bounded region, follow an occupied walk around one of its cell centers. At a hex-tiling vertex only three cells meet. Each pentahex is a disk, as the single-boundary check confirms. Replace passages in a piece by paths through a fixed interior point. Splitting the resulting contact multigraph walk at repeated pieces leaves a simple cycle of nonzero winding around the center. Its lift through piece interiors is a Jordan curve containing the connected free region. Hence this argument also covers fences with branches or repeated contacts.

For a passage through a piece let v be twice the vector between contact midpoints. Let z/72 be the signed area of the clockwise piece-boundary arc closed by the return chord. Subtracting the disjoint occupied portions on the inside gives area(R) ≤ signed area(Q)/4 + sum(z)/72, where Q uses the doubled contacts. An unused piece contributes (0,0). Sorting the edge vectors by direction maximizes signed area. Indeed, swapping two adjacent blocks with vector sums u,v changes the signed area by −det(u,v), so a maximizing order has every cyclic triple of vertices counterclockwise or collinear.

A vector in a 60-degree sector is a e + b n. Write x=max(a,b), y=min(a,b). Opening each arrow adds xy/2. Two arrows in angular order in one sector additionally cost min(a_i b_j,b_i a_j); C denotes the sum of these pair costs. Expanding and grouping all axial steps gives a six-sided figure of perimeter L=sum(x+y) and determinant area at most L²/12. This last inequality follows by shoelace: with u,v,w the averages of opposite side lengths and t the alternating difference of opposite sides, the area is uv+vw+wu−t²/4 ≤ (u+v+w)²/3=L²/12. Thus
144 R ≤ 3 L² − 18 sum(xy) + 2 sum(z) − 36 C.
Here R denotes the cell count. Each pair costs at least y_i y_j. Using the six sector sums and the inequality between their mean square and squared mean gives
144 R ≤ 3 L² − 3 Y² + sum(f), where Y=sum(y) and f=2z−18y(x−y).

Finite certificate
The 22 tables have 500 entries. For each piece put m=max(x+y), q=max(f−198y | x+y=m), u=max(531(x+y)+f−198y). Their sums are 178, −12,096 and 82,422. If L≤177, then 3L²≤531L and −3Y²≤3267−198Y, so 144R≤85,689. For L=178 each piece must use its maximum length. Its deficit is q−(f−198y). A putative 598-cell fence has total deficit plus 3(Y−33)² at most 111. Ten pieces must have y=0, three y=5, and nine can choose y=2 at deficit 0 or y=3 at deficit 12. Write j for the number of switches from 2 to 3. Then Y=33+j and j≥5 is already excluded. The five surviving j values are 0 through 4.

For those patterns it is valid to underestimate the pair costs using vectors of types (4,2), (3,3) and (5,5) with multiplicities a=9−j, b=j, c=3. For a single sector with counts a,b,c, set T(n)=n(n−1)/2. The least pair cost is
4T(a)+4[T(floor(a/2))+T(ceil(a/2))]+6ab+10ac+9T(b)+15bc+25T(c).
The two orientations of the (4,2)-type vectors minimize their cost when as evenly split as possible. Minimize the sum of this formula over all six-sector distributions. The five minima are 42,44,46,48,51. With these minima the five upper bounds for 144R are 85,980; 86,004; 86,028; 86,052; 86,040. All are less than 144×598=86,112. The integer score is at most 597. The exhibited fence attains this score.

Verification scope
The boundary reduction, sorting lemma and sector-area inequalities are a written geometric proof. The Python checker reproduces the catalog, exact placement, flood fill, local bounds and five remaining cases. Lean 4.36.0 independently evaluated and guarded the five sector minima in the original discovery check. The entire geometric upper bound is not a Lean theorem in this project.
