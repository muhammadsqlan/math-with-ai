SOLVED

Let $m_k$ be the least number of symmetry vertices among minimum-Colless trees with $3\cdot2^k$ leaves. Then


$$
(m_0,m_1,m_2,m_3)=(1,3,7,14),\qquad
\boxed{m_k=29\cdot2^{k-4}\quad(k\ge4).}
$$


Exactly three unordered tree shapes attain the minimum at each size in the family from 48 leaves onward. I verified the formula and its attainment for every $k$ in Lean 4.36.0.

This resolves the registered family of leaf counts. Coronado and coauthors posed the general question and exhibited a 24-leaf tree with 14 symmetry vertices. Their root-split classification and Kersting and Fischer’s symmetry recursion are the closest prior results I found. My literature search found no earlier formula for this family. [Coronado et al., §4.1](https://arxiv.org/html/1907.05064v2#S4.SS1) · [Open question and Figure 8](https://arxiv.org/pdf/1907.05064#page=42) · [Kersting and Fischer, Lemma 3.2](https://arxiv.org/html/2105.00719v2#S3)

### Proof

Write $n_k=3\cdot2^k$, and let $F_k$ be the set of minimum-Colless shapes on $n_k$ leaves. Let $U_k$ be the tree whose root joins perfect binary trees on $2^k$ and $2^{k+1}$ leaves.

**Root splits.** We have $F_0=\{U_0\}$. For $k\ge1$, every member of $F_k$ is either $U_k$ or an unordered pair of members of $F_{k-1}$ joined at a new root. Every such pair belongs to $F_k$.

To prove this directly, let $d(n)=\min_{j\ge0}|n-2^j|$. If $p$ is a nearest power of two to $a$, then


$$
d(a+b)\le |a+b-2p|\le |a-b|+2d(a).
$$


Exchanging $a,b$ gives the same bound with $d(b)$. Induction on a tree therefore gives $C(T)\ge d(n)$. Equality forces both children to attain their own bounds and forces $d(a)=d(b)$, since $2\min(d(a),d(b))\le d(a)+d(b)$.

We can now classify equality by induction. A leaf is perfect. If the children’s common distance is zero, both have zero Colless index and are perfect. Their sizes $a\le b$ are powers of two. Equality gives $b-a=d(a+b)\le a$, so $b=a$ or $b=2a$. These yield a perfect tree or $U_j$. If the common distance is positive, induction gives child sizes $3\cdot2^i$ and $3\cdot2^j$. Their distances are $2^i$ and $2^j$, so $i=j$. Finally, $U_k$ attains $d(n_k)=2^k$, and joining two equality trees of the same size preserves equality. This proves the root-split description.

**Symmetry counts.** Joining $A,B$ adds one symmetry vertex exactly when $A\cong B$. Also $s(U_k)=n_k-2$. Thus $U_{k+1}$ has at least $2m_k+2$ symmetry vertices, while joining two copies of an optimizer gives $2m_k+1$. Every optimizer at the next level therefore comes from a pair in $F_k$.

| Leaves | What determines the minimum |
|---:|---|
| 3 | The unique shape has score 1. |
| 6 | The two shapes have scores 3 and 4. |
| 12 | The four shapes have scores $7,7,9,10$. |
| 24 | Pairing the two distinct score-7 shapes gives the unique score-14 shape. Pairing each with itself gives the only two score-15 shapes. |
| 48 | Score 28 would require two distinct score-14 shapes. Score 29 is attained in exactly three ways: double the unique score-14 shape, or join it to either score-15 shape. |

Whenever exactly three shapes minimize at score $m$, their three unordered pairs of distinct shapes each give score $2m$. Equality requires two distinct minimizing children, so these are all the optimizers. Induction from 48 leaves proves the formula.

### Verification

The checked theorem `Colless688.least_symmetry` proves three statements for every $k$: every tree on $n_k$ leaves has $C(T)\ge2^k$, some tree has $C(T)=2^k$ and $s(T)=m_k$, and every tree with those leaf and Colless counts has $s(T)\ge m_k$. `Colless688.iso_iff` proves that the child-shape comparison used to count symmetry vertices is equivalent to rooted isomorphism allowing child swaps. The certificate imports only `Init`. Lean reported the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

An independent integer computation considered every root split through 192 leaves. At $3,6,12,24,48,96,192$ leaves it returned minima $1,3,7,14,29,58,116$ and optimizer counts $1,1,2,1,3,3,3$.
