# Independent audit of the Eisenberg and Sullivan triangle area conjecture

Open Math Chat 794 asks how large the mean unsigned area of a triangle can be relative to the mean squared distance between two independent vertices. For every planar Borel probability law with finite second moment and positive mean squared pair distance, the sharp ratio is 3/(4π). Exactly the normalized arc-length laws on circles of positive radius attain it. The written proof checks out. Lean verifies the circle cases and reduces the general inequality to one explicit mixed-volume consequence.

# Original problem and normalization

Eisenberg and Sullivan’s 2011 article summary specifies arbitrary planar laws, the squared-distance denominator, and the uniform circumference conjecture. In a separate colloquium abstract, Sullivan writes the ratio explicitly with three independent triangle vertices and a pair of independent endpoints. Eisenberg’s 2012 seminar announcement also states the circumference conjecture. These primary statements establish the match to the register. I could verify the published summary and both authors’ descriptions. The full 2011 article was unavailable through the free sources I could access. [2011 paper](https://doi.org/10.4169/math.mag.84.3.173) · [Sullivan’s colloquium abstract](https://recap.wcupa.edu/sciences-mathematics/mathematics/colloquium.aspx#:~:text=rho_P*) · [Eisenberg’s seminar abstract](https://www.lehigh.edu/~dac311/prob-stat-seminar/Eisenberg_abstract.pdf)

Let m = E[X] and v = E[‖X−m‖²]. Two independent copies satisfy E[‖X−Y‖²] = 2v. Replacing X by (X−m)/√v gives a law Q with zero mean and unit second moment. Under the inverse similarity every triangle area is multiplied by v. Thus the unit-second-moment bound on mean area is 3/(2π). The ratio in the problem has the additional factor 1/2.

# Two independent circle vertices

Let θ and γ be independent and uniform on [0,2π) and [0,π). Conditional on γ, α = θ−γ modulo 2π is uniform. Therefore α is independent of Δ = 2γ modulo 2π, and Δ is uniform. Conditional on α, β = α+Δ is uniform. Thus the endpoints at α and β = θ+γ are independent circle samples. When γ = 0 the chord has zero base, and the area formula still gives zero.

With n = (cos θ, sin θ) the chord lies on the line n·y = cos γ and has half-length sin γ. The factor sin γ cancels the change-of-variable Jacobian for s = cos γ. Write g(x) for the expected area with these two endpoints and fixed x.

```math
g(x)=\frac{1}{\pi}\,\mathbb E_\theta\int_{-1}^{1}|n\cdot x-s|\,ds,\qquad \int_{-1}^{1}|t-s|\,ds=1+t^2-(\max\{|t|-1,0\})^2.
```

Averaging (n·x)² gives ‖x‖²/2. Consequently g(x) ≤ (1+‖x‖²/2)/π, with equality throughout the closed unit disk. For ‖x‖>1, an open set of directions has |n·x|>1, so the bound is strict. For normalized arc length σ on the unit circle, the triple mean B equals 3/(2π). Integrating the bound against any unit-second-moment Q gives T(Q,σ,σ) ≤ B, where T denotes the mixed expected area of independent vertices.

# Lifted determinant and Minkowski’s inequality

Lift x to w(x) = (1,x₁,x₂). Let K(P) be the expectation of the centered segment [−w(X)/2,w(X)/2] for X with law P. Its support function at (t,u) is ½E|t+u·X|. Finite first moment suffices for a compact zonoid. For independently sampled lifted columns, Hadamard’s inequality bounds the absolute determinant by a product of three independent integrable lengths. Atomic laws, repeated vertices, lower-dimensional zonoids, and zero determinants all fit this formula. [Breiding, Bürgisser, Lerario and Mathis, Definition 2.3 and Theorem 5.4](https://arxiv.org/pdf/2109.14996#page=30)

The three-column determinant has absolute value twice the triangle area. The independent-column identity is E|det| = 3! V for mixed volume normalized by V(K,K,K) = vol₃(K). Hence T(P,Q,R) = 3V(K(P),K(Q),K(R)). A direct check for three point-mass laws is that the coefficient of abc in the volume of the sum of their scaled segments is the absolute affine determinant. The mixed-volume polynomial gives 6V for that same coefficient. The paper attributes the independent-column identity to Weil’s Theorem 4.2. [Determinant identity](https://arxiv.org/pdf/2109.14996#page=30) · [Weil](https://doi.org/10.1007/BF02834765)

Write F(Q)=T(Q,Q,Q). With K=K(σ) and L=K(Q), Minkowski’s first inequality V(K,K,L)³ ≥ vol₃(K)²vol₃(L) gives the displayed inequality. The factors of 3 cancel on both sides. Combining it with the bound on T and reversing the centering and scaling proves the registered inequality. [Fradelizi, Langharst, Madiman and Zvavitch, equation (8)](https://arxiv.org/pdf/2212.13522#page=5)

```math
B^2 F(Q)\le T(Q,\sigma,\sigma)^3\le B^3.
```

# Equality and degenerate laws

At equality F(Q)=B>0. Both zonoids have positive three-dimensional volume and hence nonempty interiors. Equality in Minkowski’s first inequality then gives homothety. Bounded centrally symmetric bodies have unique centers, so the translation between these two origin-centered bodies is zero. Each has support value 1/2 in direction (1,0,0), which forces the scaling factor to be one. The equality theorem is used only for these full-dimensional bodies. A nonconstant distribution supported on a line has zero mean triangle area and positive denominator. A point mass has both means zero and is excluded by the ratio’s domain. [Minkowski equality condition](https://arxiv.org/pdf/2212.13522#page=6)

Equal lifted support functions give equal absolute-distance potentials for every real projection. The right derivative at threshold s is 2 Pr(u·X ≤ s)−1. The difference quotients have absolute value at most 1 and the right derivative of |s−s| contributes +1, so atoms are included. All one-dimensional projection laws agree. Cramér–Wold gives Q=σ. The converse follows from the exact unit-circle area and pair moment, followed by any positive dilation and translation. Identification from a lift zonoid is also a known theorem in its own right. [Cramér and Wold](https://doi.org/10.1112/jlms/s1-11.4.290) · [Diaye, Koshevoy and Molchanov](https://arxiv.org/abs/1805.04757)

# Prior results and scope

Eisenberg’s later bivariate Gini ratio uses the sum of coordinate variances. In dimension two its denominator is v, giving a sharp value 3/(2π) under that convention. His work characterizes optimization over linear transformations of a fixed law and still proposes the circumference for the unrestricted maximum. [Eisenberg, The multivariate Gini ratio](https://doi.org/10.1016/j.spl.2014.10.009)

Bilyk and coauthors’ Theorem 5.3 maximizes squared simplex volume at fixed raw second moment. In the planar case balanced isotropic measures maximize E[A²]. For example, the uniform law on three equilateral vertices of the unit circle is balanced and isotropic. It has E[A²]=3/8 and E[A]=√3/6. The uniform circle has the same squared moment and E[A]=3/(2π). The authors also identify the spherical first-power, three-input question as part of a wider conjecture. [Bilyk et al., introduction and §5.2](https://arxiv.org/html/2303.14258#S5.SS2)

Corollary 5.7 of the determinant paper supplies concavity under mixing after the affine lift. One immediate corollary is the maximum of the unnormalized mean area among laws already supported on a specified circle, by averaging over rotations. For general centered laws of fixed second moment one must also control the radial distribution. The two-circle kernel above provides that control. Direct citations to the 2011 work include Maehara and Martini’s spherical extremal-position probability and Hálová’s survey, whose closing paragraph points to the modification. I found no earlier proof of the unrestricted sharp ratio or its complete equality characterization in the primary sources and forward citations examined. Publication priority is unresolved. [Determinant concavity](https://arxiv.org/pdf/2109.14996#page=31) · [Maehara and Martini](https://link.springer.com/article/10.1007/s10474-018-0814-y) · [Hálová, p. 154](https://dml.cz/bitstream/handle/10338.dmlcz/151863/PokrokyMFA_68-2023-3_1.pdf#page=19)

# Exact Lean coverage

The self-contained source below was checked with Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. It includes the original five supporting lemmas and the exact propositions `Registered` and `EqualityCases`. The new proofs cover the double-angle integral identity for continuous doubly periodic tests, the chord substitution, the two-circle kernel and its integrated global bound, the explicit lifted 3×3 determinant, the variance normalization, the admissibility and attainment of every positive-radius circle, and recovery of all projected laws from equality of lifted support functions.

`registered_of_circleCubic` proves `CircleCubic → Registered`. Its sole explicit antecedent says that every planar probability Q with finite unit raw second moment satisfies B²F(Q) ≤ T(Q,σ,σ)³. The remaining geometric formalization comprises the construction of the lift zonoids, the independent-column mixed-volume identity, and Minkowski’s inequality giving that antecedent. On the converse equality branch, the homothety theorem, its conversion to equality of normalized lift support functions, and joint-law uniqueness from the projected laws still belong to the written proof. The source establishes `circles_attain` with no geometric premise. All printed proof dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

# Reproduction

Copy the Lean block to `Audit794.lean` and run the command in a mathlib project pinned to the revision above. This audit ran at niceness 19 on logical CPU 8 with Lean’s worker count set to one. Choose an allowed CPU on systems with a different affinity mask. The UTF-8 source, with LF line endings and one final newline, is 34,750 bytes. Its SHA-256 is `d4d202e7a9f3b2111627f429b4e46e125a01ab4607c160e688702e9a32625bc9`.

```bash
nice -n 19 taskset -c 8 lake env lean -j1 Audit794.lean
```

[Audit794.lean](Audit794.lean)
