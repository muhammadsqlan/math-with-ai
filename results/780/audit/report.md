# Finch cube shadow conjecture and independent verification

**Verified for every ambient dimension n ≥ 3.** For Finch’s unit-edge cube, the missing equality ζ₄ = ζ₃ and the all-dimensional conjecture both follow from the same three-coordinate Gaussian expectation. The 2012 paper already gives the hypergeometric value in dimension three. The independent Lean certificate below proves the exact moment formula on the Euclidean sphere for the explicit facet sum. [Finch, §§2, 3.1 and 8](https://arxiv.org/html/1204.3468v3) · [Portable Lean source](https://github.com/muhammadsqlan/math-with-ai/blob/main/results/780/audit/lean-source-note.md)

```math
\zeta_n=4\,\mathbb E\!\left[\sqrt{X^2+Y^2}\sqrt{X^2+Z^2}\right]
=3\pi\,{}_3F_2\!\left(\begin{matrix}-\tfrac12,\tfrac12,\tfrac32\\1,2\end{matrix};1\right)
=\frac{\Gamma(1/4)^4}{4\pi^2}+\frac{48\pi^2}{\Gamma(1/4)^4}.
```

Here X, Y, Z are independent standard real normals. The common value is 7.118558716719735029923339617 to 28 significant digits.

## What Finch asked

Let Q = [−½, ½]ⁿ, let U be uniform for surface probability on the Euclidean unit sphere, and project Q orthogonally onto U⊥. Let Sₙ be the ordinary Euclidean (n−2)-area of the boundary taken inside that hyperplane. For n = 3 this gives the perimeter of the planar shadow. In §2 Finch defines the numerical coefficient by the following equation. [Finch, surface area](https://arxiv.org/html/1204.3468v3#S2)

```math
\mathbb E S_n^2=4(n-1)+(n-1)(n-2)\zeta_n+\tfrac{\pi}{2}(n-1)(n-2)(n-3).
```

Section 3.1 evaluates ζ₃ from the planar mean width. In dimension three the shadow perimeter is π times that mean width, giving E S₃² = 8 + 2ζ₃. The May 2012 addendum obtains ζ₅/640 = (2/5)(ζ₄/256), reports ζ₆ = ζ₄ by a similar calculation, and explicitly leaves ζ₃ = ζ₄ open. Section 2 asks for equality with ζ₃ in every dimension n ≥ 4. Thus the finite-dimensional comparisons in the addendum alone do not establish the conjecture. [Finch, three-dimensional value](https://arxiv.org/html/1204.3468v3#S3.SS1) · [Finch, last paragraph of the addendum](https://arxiv.org/html/1204.3468v3#S8)

## Facets and their Euclidean measure

For a unit vector u having no zero coordinates, write vᵢ = eᵢ − uᵢu. The shadow is the Minkowski sum of [−vᵢ/2, vᵢ/2]. For any nonzero supporting normal w in u⊥, its scalar product with vᵢ is wᵢ. Maximizing each segment separately shows that the exposed face is a translate of the sum of the generators indexed by the zero coordinates of w. A facet has dimension n−2, hence at least n−2 of the coordinates must vanish. Orthogonality to u forces at least two coordinates to be nonzero. Thus the support is precisely one pair {i,j}, with normals proportional to ±(uⱼeᵢ−uᵢeⱼ).

For K the complement of {i,j}, the matrix of scalar products of the free generators is I−uₖuₖᵀ, with uₖ here denoting the subvector indexed by K. The determinant lemma gives the following area of one face.

```math
\det(I-u_Ku_K^{\mathsf T})=1-\sum_{k\in K}u_k^2=u_i^2+u_j^2,\qquad
\operatorname{vol}_{n-2}(\text{one facet})=\sqrt{u_i^2+u_j^2}.
```

The determinant is positive, so every candidate actually gives a facet. The opposite normal gives its opposite facet. Distinct supports give distinct normal lines. Facet interiors are relatively disjoint and their intersections have smaller dimension. Summing counts both normals and uses the full segment length once per generator. Zero coordinates occur with probability zero. The intrinsic-volume formula for a zonotope also extends the resulting identity to every unit u, including directions where facets coalesce. [Joós and Lángi, Corollary 1, equation (4)](https://arxiv.org/html/2206.03204#S2)

```math
S_n(u)=2\sum_{i<j}\sqrt{u_i^2+u_j^2}=\sum_{i\ne j}\sqrt{u_i^2+u_j^2}.
```

## Gaussian second moment

Extend the displayed facet sum to every x in ℝⁿ by the same formula and call it H(x). For a vector G of independent standard normals, R = ‖G‖ and U = G/R are independent, U has the required uniform law, and E R² = n. Homogeneity gives E H(G)² = n E Sₙ². Each pair radius is bounded by R, which gives integrability of the entire finite sum.

Fix one ordered pair (i,j) and write Yᵢⱼ = √(Gᵢ²+Gⱼ²). The table gives every possible second ordered pair. Put a = E[√(X²+Y²)√(X²+Z²)].

| Coordinates shared | Number of second pairs | Expected product |
|---|---:|---:|
| Two | 2 | 2 |
| One | 4(n−2) | a |
| Zero | (n−2)(n−3) | π/2 |

The coincident and reversed pair both give Gᵢ²+Gⱼ². In the last row the two Rayleigh radii are independent. Each has mean ∫₀∞ r² exp(−r²/2) dr = √(π/2). There are n(n−1) choices of the first ordered pair. Multiplying, dividing by n and comparing with Finch gives ζₙ = 4a. In n = 3 the disjoint row vanishes. In n = 4 the formula gives 12 + 6ζ₄ + 3π = 64.13613026108778989492796785.

The first moment independently checks the edge and sphere normalizations. The ordered sum has Gaussian mean n(n−1)√(π/2). Dividing by E R = √2 Γ((n+1)/2)/Γ(n/2) gives n(n−1)√π Γ(n/2)/(2Γ((n+1)/2)), precisely Finch’s §2 mean. [Finch, first and second moments](https://arxiv.org/html/1204.3468v3#S2)

The source’s octant factors can be checked separately. For one overlapping product its spherical expectation in dimension d is a/d. Its contribution on one orthant is a/(d 2ᵈ), by sign symmetry with respect to normalized sphere measure. This is ζ/(4d 2ᵈ), giving the denominators 96, 256 and 640 for d = 3, 4 and 5, respectively. [Finch, §§4 and 8](https://arxiv.org/html/1204.3468v3#S8)

## Hypergeometric and gamma evaluations

Use n = 3, U = (sin φ cos θ, sin φ sin θ, cos φ), and choose the pair radii with common first coordinate. Their product on the unit sphere is sin φ times √(1−sin²φ sin²θ). Multiplying by the surface element sin φ, the eight octants, 1/(4π), E R² = 3 and the coefficient 4 gives the following integral.

```math
4a=\frac{24}{\pi}\int_0^{\pi/2}\!\!\int_0^{\pi/2}
 \sin^2\phi\sqrt{1-\sin^2\phi\sin^2\theta}\,d\theta\,d\phi.
```

The coefficients of the square-root expansion are (−½)ₖ/k!, whose absolute values are summable at 1. Uniform absolute convergence justifies integration term by term including the endpoints. The θ integral is (π/2)(½)ₖ/(1)ₖ and the φ integral is (π/4)(3/2)ₖ/(2)ₖ. Their prefactor after multiplication is 3π. This recovers the parameters and both denominator factors in Finch’s value.

One more simplification gives an independent check in terms of Γ(¼). Define the coefficients below, with A₀ = 1. Then Tₖ is the kth term of the target ₃F₂. Direct algebra gives the telescoping identity. The correction tends to zero because Aₖ is asymptotic to (πk)⁻³ᐟ².

```math
A_k=\left(\frac{(1/2)_k}{k!}\right)^3,\quad
B_k=-\frac{2k+1}{2k-1}A_k,\quad T_k=\frac{B_k}{k+1},\quad
D_k=-\frac{8k^2A_k}{3(2k-1)},\qquad T_k-B_k-A_k/3=D_{k+1}-D_k.
```

Clausen’s square with parameters (¼,¼) and (−¼,¾), followed by Gauss’s evaluation at 1, gives ΣAₖ = π/Γ(¾)⁴ and ΣBₖ = 16π/Γ(¼)⁴. Euler reflection then gives the gamma expression at the top. The tabulated reduction of this same ₃F₂ to elliptic integrals gives another classical route, so the special-function reduction carries no priority claim here. [Clausen’s identity](https://dlmf.nist.gov/16.12.E2) · [Gauss’s summation](https://dlmf.nist.gov/15.4.E20) · [Euler reflection](https://dlmf.nist.gov/5.5.E3) · [Wolfram Functions 07.27.03.0165](https://functions.wolfram.com/HypergeometricFunctions/Hypergeometric3F2/03/08/04/02/03/06/0004/)

## What the literature establishes

**Directly published.** Vickers and Brown give the projected-perimeter formula for a three-dimensional cuboid, specializing to the n = 3 facet sum above. Finch directly publishes ζ₃, his n = 4 integral, and the comparisons with n = 5,6. I found no primary source explicitly stating and proving the equality of these named surface-area coefficients for every n. This is the outcome of a bounded search through 30 November 2026. It does not establish priority. [Vickers and Brown, cuboid subsection](https://doi.org/10.1098/rspa.2000.0667) · [Finch’s earlier planar projections paper](https://arxiv.org/abs/1203.2464) · [Finch, addendum](https://arxiv.org/html/1204.3468v3#S8)

**Known deterministic geometry.** The modern zonotope identity is Vₖ(Z) = Σ |vᵢ₁∧⋯∧vᵢₖ|. In the shadow’s ambient dimension d = n−1, surface area equals 2Vₙ₋₂. It gives the complementary Gram minors immediately. Earlier work develops the dissection and determinant formulas for zonotopes and their parallelotopes. [Shephard, 1974](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/combinatorial-properties-of-associated-zonotopes/88E46CB6B1BBD1D74068AC8ED8BC6EC4) · [Gover and Krikorian, 2010](https://www.sciencedirect.com/science/article/pii/S0024379510000443) · [Gover, facets and metrical invariants](https://arxiv.org/html/1401.4749) · [Joós and Lángi, Corollary 1](https://arxiv.org/html/2206.03204#S2)

One route was already available before 2012. Cauchy’s projection formula inside u⊥ makes Sₙ equal to 2/c times the mean (n−2)-volume of the projection onto {u,v}⊥, where v is uniform on the sphere in u⊥ and c is the mean absolute coordinate there. McMullen’s complementary-projection identity for the unit cube turns that volume into the area of the planar projection onto span(u,v). The planar zonotope determinant formula gives Σᵢ<ⱼ |uᵢvⱼ−uⱼvᵢ|. Each term averages to c√(uᵢ²+uⱼ²). Finch himself cites McMullen and Chakerian–Filliman on projection volumes. I verified the earlier 1986 citation bibliographically and could not inspect its full text. [McMullen, 1984](https://doi.org/10.1112/blms/16.3.278) · [Chakerian and Filliman, volume 21, pp. 103–110](https://real-j.mtak.hu/5463/) · [Finch, references](https://arxiv.org/html/1204.3468v3#bib)

**Known random-width theorem.** Form a convex body Dₙ by taking the Minkowski sum of the closed unit disks in the coordinate two-planes. Its support function is Σᵢ<ⱼ√(uᵢ²+uⱼ²). Central symmetry gives directional width 2h, exactly Sₙ(u). Equation (21) of Kabluchko–Litvak–Zaporozhets, Theorem 3.1, therefore applies literally to Dₙ. At moment order two its gamma factor is 1/n. The three overlap counts above finish the specialization. Their Example 3.3 instead computes the ordinary cube width Σᵢ|Uᵢ|, a different observable. Their references [10–12] are three other Finch papers. They credit Paouris–Pivovarov, Proposition 4.1, with a more general projection-moment theorem. [Kabluchko, Litvak and Zaporozhets, Theorem 3.1 and Example 3.3](https://arxiv.org/html/1511.08479v3#S3.SS1) · [Paouris and Pivovarov, 2013](https://doi.org/10.1007/s00454-013-9492-2)

**Citing and newer work.** Finch’s 2017 paper cites the 2012 preprint as reference [9] in a discussion of Catalan’s constant. Paouris–Pivovarov–Zinn and Prochno–Thäle–Tuchel study limit theorems for fixed-dimensional random projections. Pandis studies extrema of projection volume. Abas studies random widths of orthotopes and related three-dimensional zonotopes. None of these inspected results states Finch’s all-dimensional corank-one surface-area identity. Searches included the title, arXiv identifier, numerical constant, cuboid perimeter, projection intrinsic volumes, and directional width. [Finch 2017, p. 4](https://arxiv.org/pdf/1712.08481#page=4) · [Paouris, Pivovarov and Zinn](https://arxiv.org/abs/1210.7012) · [Prochno, Thäle and Tuchel](https://arxiv.org/abs/2412.16054) · [Pandis 2026](https://arxiv.org/abs/2601.18436) · [Abas 2026](https://arxiv.org/pdf/2608.06348#page=2)

The support-function identification and specialization answer the open sentence in Finch’s paper. The general geometric and probabilistic methods are classical. The explicit synthesis and the machine-checked sphere moment are the concrete contributions of this audit. A claim of first discovery would require stronger evidence.

## What Lean verified

`CubeShadow.orderedPairs` and `CubeShadow.fixedEdgeSum` are the two identities in the supplied result. I rebuilt them independently. The new `CubeAudit.product_second` proves the finite-product integral for any iid real probability law with finite second moment. `gaussian_second` and `gaussian_rayleigh` evaluate the one- and two-coordinate standard-normal moments from mathlib’s actual Gaussian density and gamma integrals. `facetGram` proves the complementary Gram determinant directly for the projected coordinate-axis vectors.

`sphereLaw_probability`, `sphere_second` and `sphereZeta_independent` use normalized cone surface measure on the actual Euclidean unit sphere, constructed from mathlib’s `volume.toSphere`. In Euclidean space this is uniform surface probability. The latter two theorems assume only n ≥ 3. Their integrand is the explicit pair sum squared. The proof verifies the iid Gaussian product density, separates homogeneous functions in Euclidean polar coordinates, uses E‖G‖² = n, and counts all overlaps. There is no hypothesized Gaussian polar independence or Rayleigh value in those statements.

The formal name `shadow` denotes the explicit pair sum. The identification with Euclidean-normalized Hausdorff measure on the relative frontier of a projected cube remains a written proof. The remaining formal steps include the facet decomposition, lower-dimensional intersections having measure zero, and the induced Euclidean measure of a parallelepiped being the square root of its Gram determinant. Mathlib’s raw Hausdorff measure uses diameter powers. With that definition the Euclidean normalization in dimension k is κₖ/2ᵏ, where κₖ is the unit k-ball volume. The finite coefficient identity `contiguousPartial` is checked. The infinite binomial integration, its summation and the gamma evaluation are proved above in ordinary mathematics. [Pinned mathlib Hausdorff definition](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/MeasureTheory/Measure/Hausdorff.lean) · [Complete portable Lean file](https://github.com/muhammadsqlan/math-with-ai/blob/main/results/780/audit/lean-source-note.md)

## Reproduction

The Lean 4.19.0 run exited 0 on one CPU pinned at nice level 19. All ten printed theorem axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`. The 792-line source has 37,148 UTF-8 bytes and SHA-256 `e5b50a054c17f43863dbff393604b904663a17de90442f521ee86dc5e6aaea4d`. The source page includes the exact imports, derivations, axiom checks and command to run in a project with the pinned mathlib revision. [Copy the Lean source](https://github.com/muhammadsqlan/math-with-ai/blob/main/results/780/audit/lean-source-note.md)

The following independent numerical check uses Python 3.12.14 and mpmath 1.3.0 at 35 decimal digits. The paper uses elliptic modulus it. The mpmath functions take parameter m = −t². The second calculation is Finch’s n = 4 elliptic integral with its original normalization. [Finch, §4](https://arxiv.org/html/1204.3468v3#S4)

```python
from mpmath import mp
mp.dps = 35
p = mp.pi
half = mp.mpf(1)/2
def integrand(t):
    m = -t*t
    e, k = mp.ellipe(m), mp.ellipk(m)
    s = t*t
    return t*((8*s*s+8*s-1)*e*e
              -2*(4*s*s+3*s-1)*e*k+(2*s*s+s-1)*k*k)/(2*s+1)**5
z3 = 3*p*mp.hyper([-half, half, 3*half], [1, 2], 1)
z4 = 1024/(3*p*p)*mp.quad(integrand,[0,1,mp.inf])
zs = 24/p*mp.quad(lambda t: mp.sin(t)**2*mp.ellipe(mp.sin(t)**2), [0,p/2])
for name,value in [('hypergeometric',z3),('Finch elliptic integral',z4),('sphere integral',zs),('gamma form',mp.gamma(mp.mpf(1)/4)**4/(4*p*p)+48*p*p/mp.gamma(mp.mpf(1)/4)**4),('n=4 second moment',12+6*z3+3*p)]:
    print(name, mp.nstr(value,28))

```

```text
hypergeometric 7.118558716719735029923339617
Finch elliptic integral 7.118558716719735029923339617
sphere integral 7.118558716719735029923339617
gamma form 7.118558716719735029923339617
n=4 second moment 64.13613026108778989492796785
```
