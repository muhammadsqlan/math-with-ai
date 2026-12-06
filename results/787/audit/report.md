# Extremal good slopes modulo twice an odd prime

For every odd prime q, exactly 2^q · q²(q−1) labeled permutations of ℤ/(2q) have q−1 good slopes. The full classification follows by specializing two results in Bhunia’s preprint. Lean also checks an independent proof of the classification and count. This settles the twice-prime family in Question 11.1. [Bhunia’s question](https://arxiv.org/html/2611.01465v1#S11)

# Classification

In Bhunia’s Definition 2.1, m is a good slope of f when x ↦ f(x)+mx is bijective. Extremality means attaining Euler’s totient, which equals q−1 here. Under the Chinese remainder isomorphism, write the input as (s,t) in 𝔽₂ × 𝔽q. Each extremal f has a unique representation with a nonzero field element a, two field constants c₀ and c₁, and an arbitrary function h from 𝔽q to 𝔽₂. [Definition 2.1](https://arxiv.org/html/2611.01465v1#S2)

```math
e=s+h(t),\qquad f(s,t)=(e,at+c_e),\qquad D_{2q}(f)=\{(0,b):b\ne-a\},\qquad \#\{f\ \mathrm{extremal}\}=2^q q^2(q-1).
```

# Written audit and prior results

Bhunia’s Theorem 3.1(iii) makes the extremal slope set a translate of the unit group. Its translating unit has coordinates (1,a), so every (0,b) with b ≠ −a is good. For f=(f₁,f₂), apply Lemma 8.2 to the map g=(f₁,f₂−at) with m=2 and fixed α=0. Every nonzero β works, since β−a ≠ −a. The lemma gives a bijection (s,t) ↦ (f₁(s,t),t) and a function c with f₂(s,t)−at=c(f₁(s,t)). Each permutation of 𝔽₂ is a translation, yielding f₁(s,t)=s+h(t). The source thus already supplies the structural implication. [Theorem 3.1](https://arxiv.org/html/2611.01465v1#S3) · [Lemma 8.2](https://arxiv.org/html/2611.01465v1#S8)

The converse also gives the exact slopes. For b ≠ −a the shifted output (e,y) determines t=(y−cₑ)/(a+b) and then s=e−h(t). For b=−a, all inputs of a given output parity have the same shifted image. An odd slope is impossible by the parity sum. The missing even slope determines a, and the first output at (0,t) recovers h(t). Setting t=0 recovers both c values. The independent choices give (q−1) · 2^q · q² labeled permutations. Proposition 6.8 uses a=1, h(t) equal to the indicator of t=1, c₀=0 and c₁=1. [Corollary 3.2](https://arxiv.org/html/2611.01465v1#S3) · [Proposition 6.8](https://arxiv.org/html/2611.01465v1#S6)

The independent proof works inside each output-parity class. Project its q points to the plane with coordinates (input t, output y). Their y coordinates are distinct. Any pair with different t excludes an even slope, and at extremality all such pairs exclude the same slope d. A third point with different t compares a pair with equal t, since at most two inputs lie above a fixed t and q≥3. Thus y+dt is constant on the whole class. Injectivity gives one input per t in each class, and a=−d is nonzero. In finite geometry this is also a special case of the Rédei–Megyesi direction theorem, which forces a set of q points with at most two determined directions to be a line. [Somlai, Theorem 1.1](https://arxiv.org/html/2212.12823#S1)

Integer polynomial maps respect both CRT coordinates. In this family that forces h to be constant and c₀=c₁, leaving exactly 2q(q−1) affine permutations. The full count allows arbitrary h and either choice of offsets. Earlier polynomial and orthomorphism results concern different restrictions. Li’s Section 3 decomposes permutation polynomials modulo coprime prime powers, while Stones and Wanless count canonical compound orthomorphisms for the prescribed slope −1. [Li, Section 3](https://arxiv.org/html/math/0509523v6#S3) · [Stones and Wanless](https://researchportalplus.anu.edu.au/en/publications/compound-orthomorphisms-of-the-cyclic-group/)

# Machine verification

`GoodSlopes787.odd_prime_theorem` takes an odd prime as its only mathematical hypothesis. For actual permutations of `ZMod (2*r)`, it proves the universal totient bound, the equivalence with unique CRT parameters, the exact predicate for every slope, and the cardinality of the extrema. `GoodSlopes787.complete` also proves the exact specification from the original report. The proof uses the original report’s field lemma, inverse construction, and parameter count. The new steps prove necessity, sufficiency, uniqueness, and transfer across the ring isomorphism.

An independent finite check tried every permutation fixing zero modulo 6 and 10 and compared the resulting extremal sets with the generated normal forms. Translation of the output freely gives all 2q labeled permutations in each orbit. The two sets agreed in both cases, yielding 144 and 3,200 labeled permutations.

```text
q=3, normalized permutations tested=120, max=2, normalized winners=24, labeled winners=144, classified set equality=True
q=5, normalized permutations tested=362880, max=4, normalized winners=320, labeled winners=3200, classified set equality=True
```

# Lean replay log

Run the following command from a mathlib project at the revision in the log, with the source copied as UTF-8 text. The reference digest includes the final line feed.

```sh
lake env lean -j1 -DwarningAsError=true GoodSlopes787.lean
```

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b
CPU affinity [7] niceness 15
GoodSlopes787.lean 18940 UTF-8 bytes; SHA-256 d728b8069e72d0e17fe52c30914e273098f7869dc6f288264ecddc8c76440244
lean -j1 -DwarningAsError=true --stdin
'GoodSlopes787.odd_prime_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodSlopes787.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodSlopes787.extremal_iff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodSlopes787.params_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoodSlopes787.source_count' depends on axioms: [propext, Classical.choice, Quot.sound]
exit status 0
```

# Portable Lean source

[GoodSlopes787.lean](GoodSlopes787.lean)
