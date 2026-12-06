# Why height three needs unbounded spare space

## Statement

For every integer K ≥ 0 there is a finite starting board whose tubes each hold at most three balls, with exactly K initially empty tubes, all other tubes full, and exactly three balls of every color, which has no legal sorting sequence. The same initial arrangements of color units are unsolvable under the water-pour rule.

A ball move takes the top ball from a tube and places it into another tube with free space. The destination must be empty or already show that color on top. A legal water move transfers the largest amount of a single top color that fits under the same destination rule. A sorted board has each color in its own full tube. Only the necessary condition that all tubes eventually contain at most one color is used below.

## Make the incidence graph into a board

Start with a finite simple bipartite graph, in which every vertex has three neighbors. One side consists of tubes. The other side consists of colors, partitioned into three families A, B, C. Every tube meets exactly one neighbor in each family. Load it with these three colors in order from top to bottom. Each color appears exactly three times. Add K empty tubes, separate from the graph.

A tube is pure if it is empty or monochromatic. A pure tube stays pure. Until an original mixed tube first becomes pure, its only possible stacks are (a,b,c), (b,c), and (b,b,c), with the original top, middle and bottom labels a, b and c. Indeed, (a,b,c) is full, so the first move involving it removes a. From (b,c) a matching b can arrive or the b can leave. From (b,b,c) a b can leave. Once the last b leaves the tube becomes pure. A single move makes at most one additional original tube pure, since a mixed destination stays mixed.

## Count the pure tubes at a proposed checkpoint

Let K be positive. Choose such a graph whose shortest simple cycle has length greater than 4K. The construction below supplies one with more than K original tubes. All originals start mixed. Any sorting sequence must reach a time when exactly K of the originals are pure. Mark them. At that time exactly 2K tubes are pure, including all K original spares.

For each distinct middle color of a marked tube that is showing on top of some mixed tube, select one such mixed tube as its helper. Write s for the number of helpers. Different helped colors require different helpers, and s ≤ K. A helper showing its middle color has already lost its original top.

The following distinct colors each require a separate pure tube at this moment.

- Every top color of a marked or helper tube. The only copies of a top color that can remain in mixed tubes occupy their original positions in untouched full tubes. At least one of those positions has been lost.
- Every bottom color of a marked tube. Whenever a mixed tube contains a bottom-family ball, that ball is in its original bottom position. At least one original mixed position for this color has been lost.
- Every marked middle color without a helper. All mixed occurrences of that color must then lie in untouched original tubes. One of its original middle positions belonged to a marked tube and is no longer available there.

These arguments count available mixed positions, so they also work if balls of the same color are indistinguishable or a formerly pure original later becomes empty.

In the graph keep all three incidences from each marked tube and only the top and middle incidences from each helper. Retain their endpoints. There are K+s square vertices for tubes and 3K+2s lines. A simple cycle alternates square and color vertices, so its length is at most 2(K+s) ≤ 4K. The selected graph is a nonempty forest, because the board contains no cycle that short.

Each tree has one more vertex than edge. The forest has at least 3K+2s+1 vertices. Subtracting its K+s tube vertices leaves at least 2K+s+1 distinct colors. At most s of those are helped middle colors. Each other color needs its own pure tube by the preceding conservation argument. Thus at least 2K+1 pure tubes are needed, while only 2K are available. This rules out the checkpoint and hence sorting.

## Build the long-cycle graphs

Begin with the complete bipartite graph on three tubes and three colors, one per family. It has shortest cycle length four. For a finite graph with edge set E, replace every vertex v by copies (v,S), one for each subset S of E. For each old edge d joining u to v, join (u,S) to (v,S with membership of d toggled). The lift is finite, simple and bipartite. At each copy there is exactly one neighbor above every old neighbor. Degrees and the three color families therefore have the required incidence counts.

Write g for the length of the shortest old cycle. Any simple cycle of the lifted graph projects to a nonempty closed walk in the original graph that has no immediate reversal, including at its joining point. Reversing an old line immediately would reverse the unique lifted line and repeat a vertex. The subgraph of distinct edges used by the projected walk has no leaf, since the walk would have to reverse at a leaf. It is finite and nonempty and contains a cycle, hence at least g distinct edges. The lifted cycle restores its starting switch row, so every used old edge is crossed an even positive number of times. The lifted cycle therefore has length at least 2g.

Iteration produces shortest cycle length greater than 4K after finitely many steps. A finite graph with all degrees three contains a cycle. A shortest cycle in this bipartite graph uses more than 2K tube vertices, so there are more than K original tubes. This justifies the checkpoint. For K = 0 the starting three-by-three graph already yields a full mixed board with no legal first move.

Ito and coauthors proved equality of the sets of initial boards sortable under the ball and water rules. This transfers the obstruction to water sort. [Corollary 4](https://arxiv.org/html/2202.09495v1#S2).

## Worked boards and the numerical count

The nine-tube board in the film has, in row i and column j with i,j in {0,1,2}, the stack A(i+1), B(j+1), C(1+((i+j) modulo 3)). The displayed number is part of a color label. The two family labels of any two balls determine at most one tube, so there is no four-cycle. Applying the checkpoint argument at K=1 rules out a solution with one spare. With two spares the three illustrated moves are legal and leave C1, A1, and A2 in three separate pure tubes. That sequence demonstrates a middle-color helper.

In the illustrative hypothetical two-spare checkpoint, marked square 1 keeps lines to A1, B1, C1, marked square 2 keeps lines to A1, B2, C2, and the helper keeps lines to B1 and A2. These eight lines connect three squares and six color circles in a tree. Setting aside B1 leaves five colors needing pure tubes. The available count at that checkpoint would be four. This small tree illustrates the counting calculation, independently of the nine-tube starting board.

## Scope and references

Ito, Kawahara, Minato, Otachi, Saitoh, Suzuki, Uehara, Uno, Yamanaka, and Yoshinaka give their own unsolvable nine-color height-three board with two empty bins. They ask whether the separating number of spares at fixed height depends on the number of full bins. In their notation n is the number of initially full bins and h is their capacity. Theorem 16 gives the general upper bound ceiling((h−1)n/h). Theorem 17 gives the lower bound ceiling((19/64) min(n,h)), which evaluates to one for h=3 and n≥3. Their finite nine-color example specifically rules out two spares. The checkpoint and lift above apply to every fixed K. The exact worst-case function of the number of initially full bins at height three, and its sharp growth rate, remain open here. Priority is provisional. [Preprint §6 and Figure 10(a)](https://arxiv.org/html/2202.09495v1#S6) · [FUN 2022](https://doi.org/10.4230/LIPIcs.FUN.2022.16) · [Theoretical Computer Science, 2023](https://doi.org/10.1016/j.tcs.2023.114158).

The edge-parity construction uses the usual binary homology-cover idea. Girth doubling for that cover is recorded by Goulnara Arzhantseva and Damian Osajda. The argument above proves the needed inequality directly for the displayed switch construction. [Proof of Lemma 7.1](https://arxiv.org/html/1404.6807v2#S7).
