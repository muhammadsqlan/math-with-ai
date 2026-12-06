# Limiting covariance for random fringe subtrees

**SOLVED**

The limiting covariance matrix is positive definite. Equivalently, for every nonzero real vector $a$ on the specified distinct nonleaf trees,


$$
\lim_{k\to\infty}\frac{1}{n_k}\operatorname{Var}\!\left(\sum_i a_iX_{ki}\right)>0.
$$


This answers Berzunza Ojeda, Holmgren, and Janson’s Problem 1.9 affirmatively. I verified the finite mathematical argument in Lean 4.19.0. The paper’s covariance-limit theorem is the external probabilistic input. [Problem 1.9 and Theorem 1.5](https://doi.org/10.1002/rsa.70001)

### Proof

Write $A=\{d:p_d>0\}$. Call a finite rooted plane tree *admissible* if all its outdegrees belong to $A$. For such a tree $T$, write $n_T(d)$ for its number of vertices of outdegree $d$, $e_T=|T|-1$, and


$$
\pi(T)=\prod_{v\in T}p_{\deg(v)}>0.
$$


Let $N_T(S)$ count occurrences of $T$ as a fringe subtree of $S$, and let $N_T^\circ(S)=N_T(S)-\mathbf1_{\{T=S\}}$ count occurrences rooted strictly below the root of $S$.

The paper’s limiting covariance formula, including its diagonal, is


$$
\gamma(T,S)=\pi(S)N_T(S)+\pi(T)N_S^\circ(T)
+\pi(T)\pi(S)\left(e_Te_S-\sum_{d\in A}
\frac{n_T(d)n_S(d)}{p_d}\right).
$$


The sum has finite support. [Equations (1.8)–(1.10)](https://arxiv.org/html/2312.04243v1#S1.E8)

Suppose a nonzero coefficient vector has zero limiting variance. Let $Q$ be the set of trees with nonzero coefficient, let $f(T)$ be that coefficient on $Q$ and zero elsewhere, and put $M=\max_{T\in Q}|T|$. For **every** admissible test tree $S$,


$$
\sum_{T\in Q}f(T)\gamma(T,S)=0.
$$


Indeed, Theorem 1.5 also applies after adjoining $S$ to the family. Cauchy–Schwarz in the augmented limiting covariance matrix bounds the square of this expression by zero.

For $d\in A$, define


$$
h(d)=\sum_{T\in Q}f(T)\pi(T)
\left(\frac{n_T(d)}{p_d}-d e_T\right),
\qquad
G(S)=\sum_{v\in S}\bigl(f(S_v)-h(\deg(v))\bigr),
$$


where $S_v$ is the fringe subtree rooted at $v$. Substituting the covariance formula and using $\sum_{v\in S}\deg(v)=e_S$ gives


$$
0=\pi(S)G(S)+\sum_{T\in Q}f(T)\pi(T)N_S^\circ(T). \tag{1}
$$


In particular, **$G(S)=0$ whenever $|S|\ge M$**. Such an $S$ cannot occur strictly below the root of any tree in $Q$. Also, if $S$ has root degree $d$ and children $S_1,\ldots,S_d$, then


$$
G(S)=f(S)-h(d)+\sum_{j=1}^{d}G(S_j). \tag{2}
$$



**Suppose $A$ contains a degree $b\ge2$.** Since every tree in $Q$ has a leaf, $0\in A$. We can therefore build an admissible tree $L$ larger than $M$ by repeatedly replacing a leaf with a root having $b$ leaf children.

For any admissible $U$, make a new $b$-child root with one child $U$ and $b-1$ children equal to $L$. The resulting tree has size greater than $M$, so both its $f$ and $G$ values vanish. Since $G(L)=0$, equation (2) gives $G(U)=h(b)$. Taking $U=L$ gives $h(b)=0$. Thus $G$ vanishes on **every** admissible tree.

For each positive $d\in A$, attach $L$ and $d-1$ leaves to a new root. Equation (2) at this root gives $h(d)=0$. Applying (2) to any $T\in Q$ now gives $f(T)=0$, since its root has positive degree. This contradicts the definition of $Q$.

**Suppose $A$ contains no degree above one.** Every admissible tree is a path. Let $P_j$ be the rooted path on $j$ vertices, and put $a=f(P_M)\ne0$. We have $M\ge2$ and $G(P_M)=G(P_{M+1})=0$. Equation (2) at $P_{M+1}$ gives $h(1)=0$, and at $P_M$ it gives $G(P_{M-1})=-a$.

Among the trees in $Q$, only $P_M$ contains $P_{M-1}$ as a proper fringe subtree, and it contains it exactly once. Equation (1) at $P_{M-1}$ therefore gives


$$
0=-a\pi(P_{M-1})+a\pi(P_M)
  =a\pi(P_{M-1})(p_1-1).
$$


Here $\pi(P_{M-1})>0$ and $p_1<1$ because $p_0>0$. This is the second contradiction. The two cases exhaust all admissible families. $\square$

### Prior work and verification

The authors’ Lemma 5.1 proves positivity for one shape and uses covariance against auxiliary trees. The step above that handles arbitrary linear combinations is equation (1), followed by varying one child of a large branching tree or testing immediately below the longest active path. Janson’s earlier Theorem 1.9 treats Galton–Watson trees conditioned on total size. The authors’ 2026 follow-up treats growing target trees. I found no prior resolution for the joint counts with every outdegree count prescribed. [Lemma 5.1](https://arxiv.org/html/2312.04243v1#S5) · [Janson, Theorem 1.9](https://arxiv.org/pdf/1312.1211#page=6) · [2026 follow-up](https://arxiv.org/abs/2604.06012v2)

The Lean specification uses ordered trees with children indexed by `Fin d` and a proof that each node’s degree is allowed. `Fringe.Tree.kernel_eq_BHJ` verifies the displayed covariance formula. `Fringe.Tree.positive_from_covariance` takes a nonempty finite coefficient support, zero coefficient on the leaf, and positive semidefiniteness of the augmented two-statistic forms. Its conclusion is strict positivity of the coefficient vector’s quadratic form. Theorem 1.5 supplies the identification with the limit and the semidefiniteness hypothesis. Both declarations passed Lean with only `propext`, `Classical.choice`, and `Quot.sound` reported by `#print axioms`.

The checked source uses Lean and mathlib **v4.19.0**.
