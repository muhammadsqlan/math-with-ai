# Four cut vertices

The Wiener index W is the sum over unordered pairs of vertices of their shortest-path distances. Graphs in this lesson are finite, simple, connected and undirected. A cut vertex is a vertex whose removal disconnects the graph.

## Worked examples

The four-vertex path has W = 3×1 + 2×2 + 1×3 = 10.
For a 15-cycle, the sum of the distances from any vertex is 2(1+2+3+4+5+6+7)=56. Inside the cycle, W=15×56/2=420. Attach a path of four edges to a cycle vertex. From the four new vertices, the distance sums to the cycle are 71, 86, 101 and 116. They total 374. The new vertices alone contribute 10. Thus W=420+374+10=804.

## Reviewed result 1498

For every n≥19 the unique maximizer with exactly four cut vertices is the (n−4)-cycle with a four-edge path attached at one vertex. Its value is [n³−4n²+64n−176−(n+4)(n mod 2)]/8.

Represent each equality graph by two end pieces of orders a and b joined at their roots by a three-edge path, inserting two vertices, so a+b+2=n. An end of order 2 is a rooted edge, order 3 is a three-vertex path rooted at its center, and order 4 or more is a rooted cycle. Here are all smaller equality cases up to isomorphism.

n   W     End orders
6   35    (2,2)
7   52    (2,3)
8   74    (2,4), (3,3)
9   102   (3,4)
10  137   (4,4)
11  175   (4,5)
12  224   (4,6)
13  277   (5,6)
14  343   (6,6)
15  412   (6,7)
16  496   (6,8)
17  584   (6,9), (7,8)
18  689   (2,14), (4,12), (6,10), (8,8)

## The comparison in the film

With F(j)=floor(j²/4), the root distance sum is F(j) for each end type. The internal index is V(j)=jF(j)/2 plus one if j=3. Counting inside the ends, between the ends, and from the two middle vertices gives W(a,b)=V(a)+V(b)+(b+2)F(a)+(a+2)F(b)+3ab+3(a+b)+1.

In the large-order reduction b≥11, a≥2 and n≥23. Put s=a+b=n−2 and P(a,b)=(a+2b+4)(a mod 2)+(b+2a+4)(b mod 2). Subtracting the two scores gives
8[W(2,s−2)−W(a,b)]=(n−18)(a−2)(b−2)+P(a,b)−P(2,s−2)−8·[a=3].
For even s the subtracted parity term vanishes. For odd s the parity difference is e−2, with e the even end order. Thus for a≥3 the right side is at least 5×1×9−8=37. Equality at the maximum forces a=2 and forces equality in the three-cut replacement.

## What was checked

In the written proof the cut vertices and internal blocks form one of four incidence trees. Vertex budgets and distance bounds on those four templates give the exhaustive finite calculation. For a block of b vertices, at any root, each nonfinal positive distance layer has at least two vertices, hence the root distance sum is at most F(b) and the diameter is at most floor(b/2). With outside populations c_i at each entrance, that block contributes at most bF(b)/2+(n−b)F(b)+floor(b/2)×sum_{i<j} c_i c_j. Graph distances add over blocks on the block-cut tree. The proof also characterizes the allowed end groups in a maximizer. The finite arithmetic for orders 6–22 covers 234,837 admissible labelled-template configurations, including repetitions by symmetry. For orders 19,20,21,22 the maxima are 804,938,1080,1243.

At n≥23 choose the smaller of two disjoint terminal groups (excluding their cut-vertex roots). Removing its t≤(n−4)/2 vertices leaves m=n−t≥14 vertices and precisely three cuts. Pandey's theorem gives the unique unconstrained three-cut maximizer on m vertices. For any possible attachment root, at most three nonfinal distance layers can consist of a single vertex, since such a vertex is a cut. The tip of the cycle-with-three-edge-path attains the resulting maximum transmission. When reattaching the removed group, the contribution splits into two internal Wiener sums and the transmissions from the common root weighted by the numbers of outside vertices. Maximizing both rest terms therefore bounds the original graph. Comparing the remaining two-end candidates finishes the large-order reduction.

The reviewed argument is a computer-assisted classification at exactly four cuts. Python and Lean checked the finite inequalities. The Lean finite enumeration used native_decide, which trusts the compiler. Lean also checked the large-order algebra. The graph reductions are in the written proof and have no established end-to-end Lean formalization. No worldwide priority or classification at arbitrary cut count is asserted.

## Primary literature

Dinesh Pandey, On vertex peripherians and Wiener index of graphs with fixed number of cut vertices, Ricerche di Matematica (2025), especially Theorems 4.8 and 5.9. https://arxiv.org/abs/2407.10288 and https://doi.org/10.1007/s11587-025-00971-z
Dinesh Pandey and Peruvemba Sundaram Ravi, On a conjecture of DeLaViña and Waller (2026), section 6. https://arxiv.org/html/2605.24855v1#S6
Stéphane Bessy, François Dross, Katarína Hriňáková, Martin Knor and Riste Škrekovski, structural and sharp fixed-block results. https://arxiv.org/abs/1905.02633 and https://doi.org/10.1016/j.amc.2020.125274
Dinesh Pandey and Kamal Lochan Patra, Wiener index of graphs with fixed number of pendant or cut-vertices, Czechoslovak Mathematical Journal (2022). https://doi.org/10.21136/CMJ.2022.0515-20
