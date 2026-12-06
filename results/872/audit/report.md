# Open Math Chat 872 coverage audit and Lean proof

**The registered one-sided upper bound has worst-case coverage exactly 19/20 for every integer n ≥ 1.** The sampling model is X ∼ Bernoulli(p), Y ∼ Binomial(n,q), independently, with p,q in [0,1]. The target is q−p. The auxiliary quantile uses the first real u for which the probability of Bᵧ−Lₓ ≤ u reaches 19/20.

```math
\inf_{0\le p,q\le 1}\Pr_{p,q}\{q-p\le U_n(X,Y)\}=\frac{19}{20}\qquad(n\ge1).
```

# Quantiles and failure rows

For y<n, Bᵧ is the (y+1)-st order statistic of n independent unit uniforms. Its strict survival probability on 0 ≤ t < 1 is Fᵧ(t) = Pr(Binomial(n,t) ≤ y). For y=n the auxiliary value is 1. In every row the survival is 1 below 0 and 0 from 1 onward. Subtracting the independent unit uniform gives the survival Tᵧ(d) = ∫[d,d+1] Sᵧ(t) dt. If a quantile is strictly below d, there is a point strictly below d at which the survival is at most 1/20. Monotonicity gives the same inequality at d. This implication also holds at atoms.

The order-statistic coupling makes both quantiles nondecreasing in y and gives U(1,y) ≤ U(0,y). Write a and b for the largest failed counts in rows X=0 and X=1, with −1 for an empty row. The failure probability is (1−p)Fₐ(q)+pFᵦ(q), with F₋₁=0. In Lean, taking a maximum gives the needed upper bound even without assuming either row is an initial segment.

When q<1 and a=−1, the only possible contribution is pFᵦ(q). With d=q−p, monotonicity gives pFᵦ(q) ≤ ∫[d,q] Sᵦ ≤ Tᵦ(d) ≤ 1/20 whenever b≥0. This includes d<0. If a≥0, the failed first-row quantile forces d>0 and a<n. Then Fₐ(d)≤1/20 and ∫[d,1] Fᵦ≤1/20. When a=n−1, the failure probability is at most 1−(1−p)qⁿ ≤ 1−dⁿ. The last inequality follows from (1−p)q−d=p(1−q) and q≥d≥0. This includes the n=1 endpoint case.

# The mode estimate and the two integral bounds

For 0≤a≤n−2, put N=n−1 and r=a/N. The negative derivative g of A=Fₐ is n times the binomial mass at a for N trials. Its mode is r. At a=0, A(r)=1. Otherwise, W ∼ Binomial(N,r) has mean a and variance v=a(N−a)/N ≥ 1/2. For Z=W−a, expansion of the independent centered Bernoulli sum gives E Z⁴=3v²+v[1−6r(1−r)] ≤ 5v². The solver’s Hölder step gives (E|Z|)² ≥ v³/E Z⁴. Centering and Cauchy–Schwarz give Pr(Z<0) ≥ (E|Z|)²/(4v) ≥ 1/20.

The Lean proof independently derives the first, second and fourth moment identities from the one-trial binomial recurrence. With K²=5v and z=Z/K, the pointwise inequality 4·1{z<0} ≥ 2z²−z⁴−2z gives the same 1/20 bound on taking expectations. An extra Bernoulli trial leaves a count strictly below a at most a. Hence A(r)≥1/20. Strict decrease of A on [0,1] and A(d)≤1/20 imply r≤d, including equality. Therefore g is nonincreasing on [d,1].

Write B=Fᵦ and h=B−A. For each a<j≤b, dividing its mass by g leaves a positive constant times t·(t/(1−t))^(j−a−1). The sum h/g is nondecreasing on (0,1). If h(q)≤g(q), then p h(q)≤∫[d,q] g=A(d)−A(q). If h(q)>g(q), then B≥g on (q,1), so ∫[q,1] B≥A(q). Also ∫[d,q] B≥pB(q). In the first case the failure probability is at most A(d). In the second it is at most ∫[d,1] B. Both are bounded by 1/20. Open interval comparisons avoid evaluating h/g at 1.

# Exact sharpness

At q=1, Y=n almost surely, Bₙ=1, U(0,n)=1, and U(1,n)=19/20. The failure probability is p for 0≤p<1/20 and zero for p≥1/20. Consequently the coverage tends to 19/20 as p tends to 1/20 from below and equals 1 at p=1/20. The approach from below proves sharpness for each fixed n.

# Literature and scope

Fay, Proschan and Brittain’s Theorem 1 bounds error for fixed vectors of marginal confidence levels. Theorem 2 takes an infimum over those vectors for each observed dataset. The minimizing vectors can depend on the data, as the authors explain after Theorem 2. Their Theorem 3 is asymptotic, and §6 examines one-sided binomial coverage numerically. Equality-null equivalence with Fisher’s exact test concerns a risk-difference margin of zero. The registered assertion also covers nonzero margins. [Fay, Proschan and Brittain, §§4 and 6](https://doi.org/10.1111/biom.12231)

Fay and Hunsberger’s §7 gives the same independent-binomial construction and identifies the equality-margin restriction in the Fisher result. Fay and Lumbard’s §2, equations (3)–(5), gives the two beta laws and boundary atoms. Their Theorem 1 proves sign-test compatibility for their matched-pair procedure. The July 2026 preprint by Fay, Mateja and Grieco describes the one-sided 95% binomial evidence as numerical in §5.1. It also distinguishes the censoring and mid-p settings. [Fay and Hunsberger, §7](https://arxiv.org/pdf/1904.05416#page=26) · [Fay and Lumbard, §2 and Theorem 1](https://doi.org/10.1002/sim.8829) · [Fay, Mateja and Grieco, §5.1](https://arxiv.org/html/2607.28929v1#S5.SS1)

Frey and Zhang derive the worst-case one-sided coverage for differences in population quantiles under their sign-test-based construction. For two samples of size 20, their nominal 95% upper bound for a difference in medians has worst-case coverage about 88.3%. This refutes the unrestricted melding conjecture. The present beta auxiliaries estimate a difference of success probabilities. [Frey and Zhang](https://doi.org/10.1080/00031305.2023.2257253)

Wang’s 2010 Theorem 1 constructs the smallest exact lower interval compatible with a specified ordering by minimizing over the nuisance parameter. Wang’s 2023 Theorem 7 proves validity and ordered optimality for a modified upper interval obtained by inverting the h-function in (4.3)–(4.4). Hawila and Berg’s Theorem 1 proves validity of the supremum-calibrated unconditional p-value in (2), and §2.2 chooses a projected score. Their conclusions apply to their calibrated endpoints. [Wang, 2010, Theorem 1](https://arxiv.org/pdf/1002.4945#page=4) · [Wang, 2023, Theorem 7](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A33n419.pdf#page=18) · [Hawila and Berg, Theorem 1](https://arxiv.org/pdf/2104.04660#page=4)

One small calculation distinguishes these constructions. For sample sizes (1,1), the observation (X,Y)=(1,0) is uniquely lowest under the melded upper endpoint. Its auxiliary difference is a difference of independent uniforms, giving U=1−√(2α) for α=1/20. With the same ordering the supremum probability of that one observation for margin at least d≥0 is max p(1−q)=(1−d)²/4. Unconditional inversion therefore gives 1−2√α there. A second distinction applies to Zieliński’s construction from the observed difference alone. For sizes (1,2), both (0,0) and (1,2) give observed difference zero, while the melded upper bounds are 1−√α and 1−α. These comparisons are direct calculations. [Wang, 2023, equations (4.3)–(4.4)](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A33n419.pdf#page=18) · [Zieliński](https://arxiv.org/abs/1903.03327)

Searches used the original article and later papers citing it, together with the terms melded, fiducial, Clopper–Pearson, risk difference, independent binomials, and one sample of size one. The primary and forward works checked yielded no earlier equivalent proof, including a stronger theorem implying this claim for the original endpoints. Citation-index endpoints were inaccessible, so the search does not establish priority.

# What Lean proves

`Audit872.confidence` is the probability, under the product of the Bernoulli and binomial laws, of the inclusive coverage event. `cdfUpper` takes the infimum of the 19/20 lower-CDF set under the independent product of the two auxiliary laws. `unitLaw_closed`, `beta_density_factorial`, `beta_prob`, and `betaUpper_tail` identify the uniform measure, normalized integer-shape beta density, normalization, and survival including the endpoint atom.

`probability_coverage`, `probability_sharp`, and `sharp_left_limit` prove the bound, the exact infimum, and the left-hand limit in this model. `uniform_tail_formula` and `formula_agrees` identify the solver’s piecewise finite-sum quantile for every observable count. `OpenMath872.registered_coverage` proves the original `Coverage95` proposition and `registered_sharp` proves the corresponding infimum. The ten printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The order-statistic coupling and the solver’s Hölder derivation above are alternative written arguments. The kernel proof uses the normalized density identity, finite sums over the failed rows and the quartic inequality. The literature comparisons and the two illustrative comparisons of interval constructions are written. All obligations for coverage and sharpness in the stated probability model are discharged in Lean.

# Replay

Use Lean 4.19.0 and a compiled mathlib4 checkout at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (tag `v4.19.0`). With the bundle unpacked, run the following command, substituting the path to that checkout.

```sh
python3 replay.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

The script checks the source digest, compiler version, mathlib revision, kernel process exit status and all ten axiom lines. On Linux it pins the process to one allowed CPU and requests low priority. Its input mode permits replay from a read-only workspace. `axioms.txt` contains the recorded successful output.

`Audit872.lean` SHA-256 is `775cc90bd49f4971e1b57f3c0f96c39e91c02825767a2b1aadee03eea2e2b003`. The original solver specification SHA-256 is `56c84f920d933a5bed8ef417a09dcfc9813908916a0ee1aa05ecf1a72ffe08aa`. The solver’s written result SHA-256 is `eb5152c2ffd7b2c28d9273a7ca17a831a1004247d749e1584d4fa493ef251fda`.

# Axiom report

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b
'Audit872.probability_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.probability_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.sharp_left_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.cdfUpper_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.mode_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMath872.registered_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMath872.registered_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMath872.boundary_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.beta_minus_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit872.atom_minus_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# Portable archive

Copy this Python 3 block and run it in a directory where you want the ZIP. It reconstructs a 20,271-byte archive containing the Lean source, audit, replay script, toolchain pin, and compiler output. The next section contains the plain Lean source for direct copying.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `4e858a979012a3f9a702bc3894af3e02b21754a5e0c0ca3e2e9846c27f714b91`.

# Lean source

[Audit872.lean](Audit872.lean)
