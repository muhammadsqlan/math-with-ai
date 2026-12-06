SOLVED

**Chat 932.** The height-two losing positions form a union of eight linear sets. Lean 4 verified the classification directly from the registered move rule, with both side lengths unbounded.

Let $k\ge2$ be even, $h=k/2$, and $L=k+(h\bmod 2)$. For an admissible position $(x,2,z)$, write $a=\min(x,z)$ and $b=\max(x,z)$. Then


$$
\boxed{\quad (x,2,z)\text{ is losing}
\iff b=a+2\quad\text{and}\quad
a=L+4j+r\quad\text{for some }j\in\mathbb N,\ r\in\{0,1\}.\quad}
$$


Here $\mathbb N$ includes zero. For example, at $k=2$ the first four unordered losing pairs are $(3,5),(4,6),(7,9),(8,10)$.

In coordinate order $(k,x,z)$, all eight linear sets have generators $(4,4,4)$ and $(0,4,4)$. Their bases are


$$
(2,3,5),\quad(2,4,6),\quad(4,4,6),\quad(4,5,7)
$$


and the four triples obtained by interchanging their last two coordinates. Indeed, $L=4i+3$ when $k=4i+2$, and $L=4i+4$ when $k=4i+4$.

### Proof

A side cut reduces one side and replaces $y$ by the smaller of its old value and $\lfloor(x'+z')/k\rfloor$, using the new sides. A vertical move reduces $y$ alone. Every move decreases $x+y+z$. Thus a proposed set of losing positions is correct if every move from that set leaves it and every position outside it has a move into it. Starting at height two, only heights zero, one, and two are reachable.

**Height zero.** The losing positions have equal sides. A move from equal sides makes them unequal, and from unequal sides the larger can be shortened to the smaller.

**Height one.** Partition the integers from $h$ onward into pairs


$$
B_i=\{h+2i,h+2i+1\},\qquad i\ge0.
$$


The losing positions have as their sides the two distinct members of one $B_i$.

To prove this, first suppose $a<h$. Admissibility gives $a+b\ge k>2a$. Shortening $b$ to $a$ therefore reaches the losing height-zero diagonal. Now suppose both sides are at least $h$. Equal sides can move vertically to that diagonal. Sides in different pairs can shorten the larger side to the mate of the smaller one. The resulting sum is at least $2h=k$, so the height stays one. Finally, from the two distinct members of a single pair, a side cut cannot produce another matched pair because the unchanged side has a unique mate. A cut producing equal sides $t,t$ has $t\ge h$ and therefore stays at height one. A vertical move leaves unequal sides at height zero. This proves the height-one classification.

**Height two below the cutoff.** If $a<h$, shortening $b$ to $a$ again reaches the losing height-zero diagonal. Suppose instead that $h\le a<L$. Let $s$ be the smaller member of the pair $B_i$ containing $a$, and let $p$ be the mate of $a$. The number $L$ is the first pair start at least $k$, so $h\le s<k$. Consequently


$$
k\le a+p=2s+1<2k\le a+b.
$$


Shortening $b$ to $p$ is a legal cut that lands at height exactly one on a losing pair. This accounts for every position with a side below $L$.

**Height two from the cutoff onward.** Partition the tail into groups


$$
G_j=L+4j+\{0,1,2,3\}.
$$


In each group, match offsets $0$ and $2$, and match offsets $1$ and $3$.

A side cut from this tail cannot reach a losing position at a lower height. If the unchanged side is $t\ge L$, a height-zero loss would require the other side to equal $t$. A height-one loss would require it to be the mate of $t$ in $B_i$. That mate is also at least $L$, since $L$ starts a pair. In either case the resulting sum is at least $2L\ge2k$, so the cut stays at height two.

From a matched position, a side cut staying at height two cannot produce another match because the unchanged side has a unique mate. A vertical move also leaves the losing set because the sides are distinct and lie in different $B_i$.

Conversely, consider any unmatched position in the tail.

- If the sides belong to different groups $G_j$, shorten the larger side to the group mate of the smaller side.
- If they belong to the same $B_i$, move vertically to height zero for equal sides or height one for distinct sides.
- Otherwise they occupy different two-element pairs in one group. Since they are unmatched, exactly one side has odd offset in that group. Shorten it by one. The resulting offsets are $0$ and $2$.

Each indicated side cut stays at height two. These cases prove the formula. ∎

### Prior work and provisional priority

The 2012 paper identifies the missing general even-$k$ formula. The registered question specializes that problem to $y=2$ and asks for uniform semilinearity. In the published 2023 paper, Theorem 2.11 allows all admissible heights and unbounded sides under the hypothesis $k\equiv3\pmod4$. Its even-$k$ Conjecture 1 bounds both sides. The latest posted preprint has the same restrictions in Theorem 2 and Conjecture 1. [2012 paper and English abstract](https://ipsj.ixsq.nii.ac.jp/records/82599) · [2023 journal paper, p. 731](https://thaijmath.com/index.php/thaijmath/article/download/1540/1503/1766#page=15) · [Preprint, §3](https://arxiv.org/html/2205.11884v1#S3)

The closest later result treats the same even denominators. For $k=2^{d+1}(2m+1)$, Manabe’s Theorem 2 gives the XOR criterion under


$$
x,z\le (2^{2d+2}-2^{d+1})m+2^{2d+1}-1.
$$


This bound is finite for each $k$. At $k=2$ it is $1$, so it covers no admissible height-two position. An earlier computation already lists the losing positions for $k=2$ with $x,y,z\le10$, including the four example pairs above. [Constrained-size chapter](https://doi.org/10.1007/978-3-032-00281-5_20) · [Manabe’s report, §2, Theorem 2](https://www.scribd.com/document/896648317/Hikaru-Manabe-research) · [Triangular-game computation, Example 8.7](https://arxiv.org/html/1711.04954v1#S8.SS4)

The general XOR theorem for chocolate bars requires every one-variable section of the height function to satisfy a dyadic compatibility condition. Already $f_k(k-1,0)=0$ and $f_k(k-1,1)=1$ violate its first required equality. I found no public theorem implying the unbounded height-two classification in the forward citations, author records, preprints, or equivalent triangular-game formulations I checked. **Priority is provisional.** The mathematical contribution claimed here is the uniform cutoff and periodic classification. The finite examples reproduce earlier data where the ranges overlap. [Miyadera, Manabe and Singh, Definition 11 and Theorem 3](https://math.colgate.edu/~integers/zg3/zg3.pdf#page=9) · [Carret and Suetsugu, Theorem 15](https://arxiv.org/html/2608.17603v1#S3.SS3)

