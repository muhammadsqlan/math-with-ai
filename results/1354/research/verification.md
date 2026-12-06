# Mathematics and verification

## Statement

For every integer $m\ge0$, the maximum number of unordered triangles in a finite simple 8-regular graph on $17+9m$ vertices is $124+84m$. The unique maximizer, up to relabeling, consists of the 17-vertex base drawn in the film and $m$ disjoint copies of $K_9$. An 8-regular graph gives every vertex precisely eight distinct neighbors. All graphs here are undirected.

## The published base and the drawing

Let the two teams be $A_1,\dots,A_8$ and $B_1,\dots,B_8$. Join every pair within each team. Add edges $A_iB_i$ for $i=1,2,3,4$. Add a new vertex $X$ joined to $A_i,B_i$ for $i=5,6,7,8$. Every vertex has degree eight. There are $2\binom83=112$ triangles inside the teams. No matching edge is in a triangle because the two ends have no common neighbor. The neighbors of $X$ form two disjoint complete four-vertex graphs, giving $2\binom42=12$ further triangles. Thus the drawing has 124.

Its complement is obtained from $K_{8,8}$ by deleting four independent edges and joining their eight ends to $X$. Proposition 21 of Cambie, de Joannis de Verclos and Kang identifies this complement as the unique graph minimizing triangles in the 17-vertex 8-regular class. Its triangle count is 12. In an 8-regular graph $J$ on 17 vertices, a triple with one or two edges has exactly two vertices at which a neighbor and a nonneighbor occur. There are $17\cdot8\cdot8/2=544$ such triples. Thus $t(J)+t(\overline J)=\binom{17}{3}-544=136$. Complementation transforms the published minimum uniquely into the maximum $136-12=124$. [Cambie, de Joannis de Verclos and Kang, Proposition 21](https://doi.org/10.1002/jgt.22857)

## Why the larger orders reduce to 17

Write $\delta(v)$ for the number of missing edges among the eight neighbors of $v$. Its value is the number of induced paths on three vertices centered at $v$. If $P=\sum_v\delta(v)$ and $T$ is the triangle count, $28n=P+3T$. The displayed candidate has $P=104$ at order 17. Adding any number of $K_9$ components preserves $P$, since each has zero open paths and contributes $\binom93=84$ triangles. Consequently a maximizer at any target order has $P\le104$.

### The edge exchange

If $S$ is a $K_9$ missing only $ab$, the only edges across its cut are $ax,by$. Every other vertex in $S$ has full degree inside. The two cut edges belong to no triangle, including when $x=y$. Delete both and insert $ab$, creating seven triangles. Work in the outside graph $R=G-S$ to restore its degrees.

- For distinct nonadjacent $x,y$, add $xy$.
- If $x=y$, it has six neighbors $U$ in $R$. Some $u\in U$ has a neighbor $p$ outside $U\cup\{x\}$, by its degree eight. Vertex $p$ has a neighbor $s$ outside the same set since it misses $x$. Replace $ps$ by $xp,xs$. At most seven triangles disappear, and the triangle $xup$ appears.
- If $xy$ is present and the closed neighborhoods of $x,y$ in $R$ differ, take $p\in N[y]\setminus N[x]$ and a neighbor $s$ of $p$ outside $N[y]$. Such $s$ exists because $p$ has degree eight. Replace $ps$ by $xp,ys$. Edge $ps$ is in at most six triangles since $y$ neighbors $p$ and misses $s$.
- If $xy$ is present and their closed neighborhoods coincide, take a common neighbor $u$ and its neighbor $p$ outside their common eight-set. Vertex $p$ misses both $x,y$ and has a neighbor $s$ outside the set. Replace $ps$ by $xp,ys$. The deletion costs at most seven triangles and the new triangle $xup$ exists.

Each edit gives the same degrees and a strict net increase in triangle count. Hence no maximizer contains a nine-set with precisely one missing edge.

### Four open paths per vertex on average

Assume both a complete nine and a nine missing one edge are absent. For nine-vertex sets $S,T$ with $s,t$ missing edges and $j=|S\cap T|$,


$$
j(9-j)\le s+t.
$$


Every intersection vertex misses at least $9-j$ vertices in the union, since its closed neighborhood has size nine. A missing pair inside the intersection appears twice in this incidence count and twice in $s+t$. Any other counted pair appears at most once in both. Two different overlapping nine-sets require at least eight missing edges in total. Therefore distinct closed neighborhoods with only two or three missing edges are disjoint. Outside their union, $\delta\ge4$.

For one such neighborhood $S$, let $F$ be the graph of its missing edges, let $a_x=d_F(x)$, and let $p$ count triangles with two vertices in $S$ and one outside. Counting paths wholly in $S$, then mixed pairs of neighbors at centers in $S$, gives


$$
\sum_{x\in S}\delta(x)\ \geq\ 25s-2\sum_x a_x^2+3t(F)-2p.
$$


In detail, each missing pair $xy$ has $9-a_x-a_y+|N_F(x)\cap N_F(y)|$ common neighbors inside $S$. Mixed pairs add $\sum_x a_x(8-a_x)-2p$. For each present edge $xy$ in $S$, the number of its common outside neighbors is at most $\min(a_x,a_y)$. For three missing edges the possibilities after omitting isolated vertices are three disjoint edges, a two-edge path and a separate edge, a three-edge star, a three-edge path, or a triangle. The corresponding lower bounds are 39, 45, 45, 49 and 54. A two-edge path of missing edges gives at least 36. Two disjoint missing edges give at least 38 except when all four endpoints have the same outside neighbor $u$, in which case the lower bound is 34. In fact the four possible common-neighbor pairs between the missing edges form a four-cycle. If three pairs share their corresponding outside neighbor, connectivity forces all four endpoints to share it.

In this exceptional case $u$ has four neighbors inside the block and four outside. All sixteen mixed pairs are absent because each inside neighbor has only one outside edge. Their two missing inside edges are absent too. Thus $\delta(u)\ge18$. Such $u$ is outside every selected neighborhood because in any selected neighborhood each member has at most three neighbors outside. Its degree permits it to serve at most two exceptional blocks. Its surplus over four exceeds their combined shortfall of at most four. Summing gives $P\ge4n$.

### The equality condition

Equality in this accounting leaves every vertex outside the selected nine-blocks with $\delta=4$. An edge from such a vertex to a selected block would give two intersecting, different closed nine-sets with at most $4+3$ missing edges, contradicting the overlap bound. The complement of the union of the blocks is closed under neighbors.

In the remainder let $v,w$ be adjacent. Their closed neighborhoods intersect in at least two vertices and have eight missing edges in total. The overlap inequality forces intersection size eight or nine. Every neighbor $w$ of $v$ therefore misses at most one adjacency inside $N[v]$. The four missing edges in $N[v]$ form a matching on its eight neighbors. Each $w$ has a unique outside neighbor $z_w$ replacing its missing partner. In $N[w]$ the four gaps form a matching too. Since $v z_w$ is one gap, $z_w$ joins every other vertex of $N(v)$ except possibly the partner of $w$. Two adjacent vertices of $N(v)$ therefore have the same outside neighbor. The graph on $N(v)$, a complete eight minus a matching, is connected. All eight have the same outside neighbor. The resulting ten vertices exhaust their degrees and form a complete ten minus a perfect matching. Iteration shows $n=9b+10c$ in equality, for nonnegative integers $b,c$. The nine-vertex blocks in this argument need not themselves be separate complete components.

At 26 vertices, the candidate has 208 triangles and 104 open paths. A maximizer without a $K_9$ would have $104\ge P\ge4\cdot26=104$, forcing $26=9b+10c$. Trying $c=0,1,2$ leaves 26, 16 or 6 to be divisible by nine. Larger $c$ is impossible. Starting at 35 vertices the lower bound $4n$ is strictly greater than 104. Hence all maximizers beyond 17 in the target sequence contain a $K_9$, necessarily isolated by regularity. Its removal leaves a maximizer, since otherwise a better remainder would improve the original. Conversely adjoining complete nines to a best base achieves the maximum. The published unique base then gives uniqueness at every target order.

## Literature and machine checks

Petingi and Rodríguez state the clique-addition conjecture for minimizing induced three-vertex paths. Chen, Gong, Lu, Tu and Yuan establish the exact regular triangle result in the residues $r$ of $n$ modulo $k+1$ for odd $k$, odd $r$, or $3r\le2(k+1)$. At $k=8$ this covers $r=0,\dots,7$; $r=8$ gives $24>18$. Their larger-degree counterexample and recursive theorem apply from even degree 18. Romero and Petingi obtain an eventual threshold $n\ge d^3$. A November 28 manuscript treats degree six. Searches of regular triangle maximization, induced three-vertex path minimization, clique deletion and complementary formulations found no earlier full proof for this precise degree and residue. They do not establish global priority. [Original conjecture](https://doi.org/10.1016/S0012-365X(01)00095-4) · [Chen et al., Theorems 1.1–1.4](https://arxiv.org/html/2610.39461v1) · [Romero and Petingi](https://arxiv.org/abs/2610.36127) · [Degree-six manuscript](https://projectdiderot.com/papers/7294f9ac-26da-43fe-91c1-8f7ed4934296)

The discovery run cleanly compiled the three structural modules with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. `Triangle1354.Classification.unordered_classification` proves both directions of the structural equivalence for the actual unordered triangle count. `peeled_triangle_count` proves the exact $84m$ increment. The printed axioms were only `propext`, `Classical.choice`, and `Quot.sound`. A separate Lean 4.36.0 check computed the explicit 17-vertex graph and its complement. An independent reviewer also replayed the structural theorem and increment.

The classification proof constructs its own explicit 17-vertex comparison graph and imports no published base theorem. Its conclusion is a decomposition into complete nines and a triangle-maximizing 17-vertex remainder. The published proposition supplies the remainder’s universal optimality and unique isomorphism type in the numerical corollary.

The film production machine restored a workspace snapshot predating those three Lean modules. Their checks above refer to the recorded discovery and independent replays. The film’s own `Examples.lean` checks the explicit 17-, 26-, and 35-vertex constructions and the arithmetic obstruction. The Python verifier reconstructs the drawings, counts their triangles and open paths directly, and independently checks all 58,380 local boundary patterns. For that enumeration, the outside neighbors are joined into a clique, which minimizes the number of gaps at centers inside the block. The enumeration provides a lower bound even when some freely joined outside vertices would exceed degree eight.
