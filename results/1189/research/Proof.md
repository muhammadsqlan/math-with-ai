# Proof behind the film

## The statement

For each dimension d, take any spanning subgraph G of the binary cube, allowing isolated vertices. Suppose G contains no four-cycle. Write ρ for its number of edges divided by d·2^(d−1). For axes i,j and a setting z of the other D = d−2 bits, let hᴱᵢⱼ(z) equal one if the two even corners are joined through an odd corner using two retained edges of their square. Set it to zero otherwise. Use hᴼ for the same measurement with odd endpoints. No square can contribute two routes to the same measurement.

For a function h on D bits, its normalized Walsh coefficient at S is the uniform average of h(z) times (−1) raised to the sum of its bits in S. Its level is |S|. Weight means the square of the coefficient. Average weight over direction pairs uniformly throughout.

If d grows and ρ ≥ 1/2 + ε eventually for some fixed ε > 0, there are constants δ ∈ (0,1/2) and c > 0, independent of d, such that for each parity and every sufficiently large d the mean weight on δD ≤ |S| ≤ (1−δ)D is at least c. The two constants may be chosen to work for both parities.

## Counting the routes

Let m = dρ, let v be the degree variance on the odd side, and let μᵢⱼ be the mean of hᴱᵢⱼ. Each odd vertex of degree r gives C(r,2) routes. For each pair there are 2^(d−2) parallel squares, while there are 2^(d−1) odd vertices. Dividing and averaging gives

mean over pairs of μᵢⱼ = [m(m−1) + v] / C(d,2).

In the film's Q₃, the three odd-centered routes all go through 001. Odd degrees are 3, 0, 0, 0. Exactly three of six square positions score one. For the marked face of the film's Q₄, the list in address order 00, 01, 10, 11 is 1, 0, 0, 0. Flipping both exterior bits changes two of four entries. This one-half probability concerns the marked direction pair.

## The two-bit experiment

Choose a direction pair, an exterior address, and a pair of distinct exterior coordinates, each uniformly. Flip the two chosen address bits. Write Δ for the probability that the score changes. For a pattern watching ℓ of D bits, the sign changes with probability 2ℓ(D−ℓ)/[D(D−1)]. Squaring the difference gives a factor four. Orthogonality of distinct sign patterns therefore gives

Δ = 8 Eᵢⱼ Σₛ |S|(D−|S|) / [D(D−1)] · ĥᵢⱼ(S)².

## Scarcity of nearly full direction pairs

Use one parity throughout. Write pᵢ for the fraction retained in direction i. For a nonempty set B of directions, the fraction of even vertices retaining all B edges is at most 1/|B|. Such vertices have disjoint sets of odd neighbors in B, because a shared odd neighbor would complete a square in two directions of B.

If an even vertex lacks direction i, and B omits i, it either retains every edge in B or at least one of the ij scores with j in B must be zero. Thus

1 − pᵢ ≤ 1/|B| + Σⱼ∈B (1−μᵢⱼ).

In a k-cube join nearly full pairs, those with μᵢⱼ > 63/64. Eight partners for i force 1−pᵢ < 1/8 + 8/64 = 1/4. There can be at most one such direction, because every ij square has at most three retained edges and hence 2pᵢ + 2pⱼ ≤ 3. The graph of nearly full pairs has at most 4k edges by summing degrees and dividing by two.

Define b(u) to be the distance from u to {0,1/2,1}. For u ≤ 63/64, one has u ≤ 1/2 + 31b(u). For 1/2 ≤ u ≤ 3/4 use b(u) = u−1/2, and for 3/4 ≤ u ≤ 63/64 use b(u) = 1−u. Each nearly full pair can exceed 1/2 by at most 1/2. On a k-cube this yields

mean μ ≤ 1/2 + 4/(k−1) + 31 mean b(μ).

## Restrict and round

Choose a random k-face, 4 ≤ k ≤ d, keeping the designated global parity. Given its marked pair, the sample J of free exterior coordinates has size s = k−2. Freeze the other exterior bits uniformly. Group the restricted score table into its two equal exterior-parity classes. On each class, round to the majority bit. The rounded table has mean 0, 1/2 or 1.

If a class has fraction u of entries equal to one, the disagreement probability is min(u,1−u) ≤ 2u(1−u). The mean of the two within-class variances equals the restricted Fourier weight R outside the empty and full-parity characters. Thus the distance of the restricted mean to {0,1/2,1} is at most 2R.

A global coefficient at S contributes to the expected R exactly when J meets both S and its complement. Averaging the frozen bits kills the cross terms in the squared restricted coefficients. If J is mixed and contains a watched bits, then a(s−a) ≥ s−1. The expected number of watched–unwatched pairs in J is s(s−1)|S|(D−|S|)/[D(D−1)]. Divide by s−1 to bound the probability of a mixed sample. The two-bit identity gives E R ≤ sΔ/8, so E b(μ on the face) ≤ sΔ/4.

A random marked square of a random k-face is a uniform marked square of the d-cube. Therefore

[m(m−1)+v] / C(d,2) ≤ 1/2 + 4/(k−1) + (31/4)(k−2)Δ.

## Take the limits

If Δ → 0 on one parity, fix k while taking the upper limit as d grows. Then let k grow. The left side is at least 2ρ² − O(1/d), so limsup ρ ≤ 1/2.

If ρ ≥ 1/2 + ε eventually, its limiting lower score is at least 2(1/2+ε)² > 1/2. Choose one fixed k making 4/(k−1) less than half that positive gap. The finite inequality gives a uniformly positive lower bound on Δ. The normalized multiplier in the Fourier identity tends uniformly to zero at either spectral end. Total squared weight averages at most one, since the tables are Boolean. Removing sufficiently narrow end intervals leaves positive weight on intermediate levels. Swapping parities gives both statements. For ρ = 0.55 as a hypothetical lower density, k = 101 gives corrections 0.04 and 767.25Δ against a required score of at least 0.605 in the limit.

## At the threshold and mathematical credits

Keeping edges whose lower endpoint has even Hamming weight retains one half of the edges for every d ≥ 2. Each square keeps two adjacent edges. The parity of the exterior bits determines which diagonal has a route. Flipping any two exterior bits preserves the score, so Δ = 0 on both sides for d ≥ 4.

Paul Erdős posed the unrestricted limiting question. Zheli Zhou, Haitong Ma, Ruofeng Yang, Tianzhi Ren, Kuan Yang and Shuai Li proved the asymptotic density is strictly below 0.59088405. Lujia Wang gave fully frustrated constructions with at least (d + √d − O(d^(−1/2)))2^(d−2) edges. These finite-dimensional gains tend to zero as a fraction above one half. The partial result explained here is a necessary condition for a fixed positive asymptotic gain.

- [Paul Erdős, cube question in the Cambridge University Press excerpt, PDF page 3](https://assets.cambridge.org/97805216/07667/excerpt/9780521607667_excerpt.pdf#page=3)
- [Zhou et al., The Extremal Number ex(Q₇,C₄) and Further Bounds for C₄-Free Hypercube Subgraphs](https://arxiv.org/html/2611.27284v2)
- [Lujia Wang, The frustration index of fully frustrated hypercubes](https://arxiv.org/html/2611.14906v1)

This private film presents the AI-assisted derivation in research conversation #1189. It leaves the unrestricted question open. Historical priority of the spectral condition remains unestablished.
