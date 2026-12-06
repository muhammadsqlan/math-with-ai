# Open Math 898 parity index proof and priority audit

**Open Math #898 is true and has a published antecedent.** For every nonempty binary word f, a uniform bound on the difference between the numbers of even and odd length-d words avoiding f forces f to be a positive power of an unbordered word. Matthew B. Squire proved this classification in 1996 for every even alphabet size, including two. His proof also gives exponential imbalance along a subsequence outside the classified family. The Lean source below independently proves the binary converse, the exponential conclusion and a counterexample to the printed three-run cutoff. [Squire, equation (9) and Theorems 3.1–3.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r17/pdf#page=6) · [Ilić, Klavžar and Rho, Conjecture 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf#page=8)

# Exact earlier result

Squire counts length-n strings avoiding one fixed contiguous factor. With alphabet {0,1}, his parity difference is exactly the number with an even count of 1s minus the number with an odd count. His trivial autocorrelation means that the forbidden word has no nonempty proper prefix equal to a suffix. His minimal base is the prefix of length equal to the least positive period. Thus the two favorable cases in Theorem 3.2 are precisely the first power and the higher powers of an unbordered word. Every other pattern has absolute imbalance greater than one infinitely often. [Squire, §§1–3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r17/pdf#page=7)

Squire’s proof preceding Theorem 3.2 locates a pole of modulus greater than one in his variable. His Theorem 3.1 yields an exponential lower bound infinitely often. In the usual variable z, let D be the denominator defined below. With x = 1/z, Squire’s denominator is εxᵐD(1/x), normalized to have constant coefficient one. His signed overlap weights count the common part of the copies. Multiplying by the whole-word sign ε converts those weights to the signs of the complementary tails. The 1996 paper therefore covers the stronger bounded-defect conclusion and its exponential form, as well as the bound-one conjecture stated in 2012. [Squire, equation (9) and §3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r17/pdf#page=6)

The submitted 2012 version calls the same assertion Conjecture 4.1. The final article calls it Conjecture 5 and proves the favorable implication as Theorem 2. Searches through 30 November 2026 covered later citing work and indexed arXiv, HAL, Zenodo, OSF and public research repositories under parity index, parity difference, Gray codes for factor avoidance, bifix-free words and trivial autocorrelation. Bernini et al. cite Squire and study Gray orders allowing up to three changed positions. Chee’s preprint revised 24 November 2026 determines extremal sizes of non-overlapping codes over large alphabets. Squire’s primary text settles the attribution directly. [Submitted conjecture](https://users.fmf.uni-lj.si/klavzar/preprints/BalancedFibo-submit.pdf#page=9) · [Final Theorem 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf#page=4) · [Bernini et al.](https://arxiv.org/html/1404.0823v2) · [Chee, November 2026](https://arxiv.org/abs/2611.28776)

# Independent proof

Let m be the positive length of f. Give a word w the sign σ(w) = (−1) raised to its number of ones. A shift j between 0 and m is a period when letters j positions apart agree wherever the comparison is defined. Both endpoints are periods. Let sⱼ be the final j letters of f and let ε = σ(f). Define D by summing σ(sⱼ)zʲ over all periods. Define C = D − εzᵐ. Then D has constant coefficient 1 and leading coefficient ε. Its nonzero coefficients identify the periods exactly.

Write A for the signed series of f-avoiding words, with a₀ = 1. Write B for the signed series of words whose first occurrence of f ends at the final letter. Appending either bit to each avoiding word gives all nonempty words of A or B once. The two extensions cancel, so A + B = 1.

For an avoiding word w, append f. The first occurrence in wf ends strictly after w and at or before the end of wf. If j letters remain after that endpoint, then 0 ≤ j < m. The remaining letters are sⱼ, and the two occurrences agree on their overlap, so j is a period. Conversely, append sⱼ to a first-hit word h for any such j. The result ends in f. Removing that final f deletes m − j positive letters of h and leaves a proper prefix of h, which avoids f. The two maps are inverse, and the length and sign of the whole word agree on both sides. This proves the following identities. The bivariate formula in the 2012 paper also specializes to the last identity by weighting a 1 by −z and a 0 by z. [Ilić, Klavžar and Rho, §5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf#page=10)

```math
\epsilon z^m A=BC,\qquad D A=C,\qquad D(1-A)=\epsilon z^m.
```

If the coefficients of A are bounded, its series converges absolutely throughout the open unit disk. A zero α of D has α ≠ 0 and C(α) = −εαᵐ ≠ 0, so it cannot lie inside the disk. The product of all root moduli equals one because the constant and leading coefficients both have modulus one. All roots therefore have modulus one. Conjugation preserves root multiplicity for a real polynomial, and on the unit circle conjugation sends each root to its inverse. Comparing leading coefficients now gives the reciprocal identity and hence reflection of the period set.

```math
z^mD(1/z)=\epsilon D(z),\qquad j\in P\ \Longleftrightarrow\ m-j\in P.
```

Let p be the least positive period. Every multiple of p through m is a period by iteration. Write m = kp + r with 0 ≤ r < p. Reflecting kp shows that r is a period, and minimality gives r = 0. The letters consequently repeat in blocks of length p. If that block u had a border of length b strictly between 0 and p, the whole word would have that border, hence period m − b. Reflection would give period b, contradicting minimality. Thus f = uᵏ with k positive and u unbordered.

For a word outside this class, the same argument forces a zero of D inside the unit disk. Since there is no cancellation with C, the radius of convergence of A is less than one. Equivalently, some real ρ > 1 satisfies |aₙ| > ρⁿ for infinitely many n. The Lean proof establishes this quantified form directly using convergent geometric majorants.

# Published reverse implication

For f = uᵏ with u unbordered of length p, take any border of f of length b. If r = b mod p is positive, the last r letters of the common prefix and suffix give a border of u of length r. Thus b is a multiple of p. Conversely every multiple of p through m is a period. Setting t = σ(u)zᵖ gives the following expression for A. The positive and negative terms in its geometric expansion occupy distinct residue classes in the exponent of t for every k ≥ 1. Therefore each coefficient has absolute value at most one. This gives an independent written check of 2012 Theorem 2. [Ilić, Klavžar and Rho, Theorem 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf#page=4)

```math
A(z)=\frac{1+t+\cdots+t^{k-1}}{1+t+\cdots+t^k}=\frac{1-t^k}{1-t^{k+1}}.
```

# The three-run cutoff

Theorem 4 considers f = 0ʳ1ˢ0ᵗ with all three runs nonempty. Its explicit eventual lower bound has a counterexample. Set (r,s,t) = (1,2,1). The paper’s auxiliary integer is 2 and its cutoff is 14. For f = 0110, D = 1 + z³ + z⁴ and C = 1 + z³. At dimension 16 the signed index vanishes. Equation (3) of the paper would instead add the absolute indices at 12 and 13, which are both one. The signed recurrence adds opposite signs at those dimensions. Each three-run word begins and ends with 0 and has a single run of 1s. It has a one-letter border, and a higher power with these endpoints would have at least two runs of 1s. The general classification therefore gives exponentially large values on a subsequence for every such word. The explicit eventual cutoff is a different assertion. [Ilić, Klavžar and Rho, Theorem 4 and equation (3)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf#page=7)

| Dimension | Even avoiders of 0110 | Odd avoiders of 0110 | Even minus odd |
|---:|---:|---:|---:|
| 11 | 588 | 590 | −2 |
| 12 | 1,099 | 1,100 | −1 |
| 13 | 2,053 | 2,052 | 1 |
| 16 | 13,352 | 13,352 | 0 |

# Formal verification and replay

Lean 4.19.0 checked the exact bound-one proposition and the stronger theorem with arbitrary natural bound K. The binary words are exhaustive and duplicate-free. The infix test checks the forbidden word at every possible start. The code proves that its signed sum equals the even count minus the odd count. Its conclusion uses repeated concatenation and excludes every positive proper prefix–suffix match. Bounding by an arbitrary finite real constant is equivalent to bounding by its ceiling.

The coefficient identity holds for every dimension, including zero, without a convergence assumption. The Lean construction prepends bits to test for the first occurrence at the left end. The lemma `prefix_suffix_sign` equates its prefix weights with the suffix weights above at every period. The complex factorization retains every root with multiplicity.

All six declarations printed at the end of the source depend only on `propext`, `Classical.choice` and `Quot.sound`. The registered theorem, the bounded converse, the exponential subsequence and the zero at dimension 16 have no external mathematical hypotheses beyond their displayed statements. The favorable implication above has a written proof. The individual even and odd totals in the table were checked by direct Python enumeration. A separate calculation enumerated every pattern of lengths 1 through 6 through dimension 12 and matched all 1,638 signed coefficients to the overlap recurrence.

Use mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and Lean `4.19.0`, compiler commit `6caaee842e94`. The check used one permitted CPU, core 8, at niceness +15, an address-space limit of 7 GiB, a CPU-time limit of 65 seconds and a wall-time limit of 85 seconds. Preflight reported 8.8 GiB available out of 9.7 GiB. The standalone source checked in 16.0 seconds with peak resident memory of 2,560,180 KiB. The independent enumeration ran with a 512 MiB address-space cap and a 25-second wall limit.

From a built checkout of the pinned mathlib, select one permitted CPU with `taskset -pc $$`. On the audited host the following invocation reproduces the resource limits.

```bash
taskset -c 8 nice -n 15 timeout 85s prlimit --as=7516192768 --cpu=65 -- \
  lake env lean -j1 -s8192 -DElab.async=false /path/to/Parity898.lean
```

# Portable verification archive

The Python block recreates an owner-readable ZIP file with the Lean source, the written audit, the enumeration program, the compiler transcript and the toolchain pin. Its SHA-256 is `7ce7ec8ca23e1e74098deb692abc17962ac9f6a432e549852ba9a970cc9de5b7`.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `7ce7ec8ca23e1e74098deb692abc17962ac9f6a432e549852ba9a970cc9de5b7`.

# Lean source

Copy this block to `Parity898.lean`. The 30,388-byte UTF-8 source, including its final newline, has SHA-256 `f766f102e04e55f4c8876cfe048e98814485858a7e349ec3682a9f37ca23a2aa`.

[Parity898.lean](Parity898.lean)
