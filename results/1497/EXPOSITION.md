# Four-rainbow domination on cylindrical graphs

These mathematical notes accompany the original research record.

## The mathematics

The graph has m six-site rings connected along a path. Each vertex receives zero or one of four colors. Each empty vertex sees all four colors among its immediate neighbors. Every end vertex has degree three and is forced to carry a color. Each interior six-cycle has at least three colored vertices. With exactly three they alternate, and every pair of colored sites shares an empty neighbor, so all three colors are distinct. In three consecutive such rings, the middle ring's three empty sites would require three copies of its missing color in distinct columns of the outer two rings. Those rings have at most two copies together. Each disjoint interior triple therefore costs at least ten.

The six cyclic rows shown in the film are 102030, 040102, 313040, 040201, 201030 and 030424. Repeat them down the infinite cylinder. The fourth, fifth and sixth rows are the first three rotated by three sites and relabeled by swapping colors 1 with 2 and 3 with 4. Check the gaps in the first three rows, in left-right-above-below order. For A they read 1234, 2341 and 3142. For B they read 2413, 4123 and 1234. For C they read 3412 and 4321. The symmetry handles the other rows and the join. To build the finite board, start the m−2 interior rows at A and fill the zeros on the two adjoining end rows. The weights repeat 3, 3, 4. The exact minimum is 12 + 3(m−2) + floor((m−2)/3), or 3(m+2) + floor((m−2)/3), for every m ≥ 3. At m = 7 the two caps, one triple and two leftover rows contribute 12 + 10 + 6 = 28.

Žerovnik gave the bounds 3(m+2) and 4(m+2) for singleton four-rainbow domination at circumference six. His theorem for circumferences divisible by four and his question about missing cases appear in Theorem 2, Corollary 2 and §5. [Primary paper](https://doi.org/10.22049/cco.2025.30780.2616). The published work of Gao and coauthors on unrestricted rainbow domination permits several colors at a site. [Cylinder paper](https://doi.org/10.1142/S0129054123500272). This lesson concerns circumference six and makes no historical priority claim.
