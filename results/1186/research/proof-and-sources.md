# How many Collatz paths can a short rule count?

## The precise claim

Fix integers k ≥ 1 and D ≥ 1. Assign a finite real weight f(y) ≥ 0 according to the last k base-three digits of y, equivalently its residue modulo 3^k. Extend f by zero on multiples of three. Require at least one live residue to have positive weight. A live node is an odd positive integer coprime to three.

At each sufficiently large live root y, let a rule select paths backwards through odd Collatz entries. A selected path has between 1 and D edges. Exponents on the edges can be arbitrarily large. The choice may depend on the actual integer and the observed path. The selected words are prefix-free, meaning that none extends another selected word. Let x_w be the endpoint of word w.

The proposed certificate at exponent s requires the same fixed f to satisfy

    f(y) ≤ sum over selected w of (y/x_w)^s f(x_w).

The exponent s = 1 gives the height scaling for a linear count. A budget X measured relative to a child x offers X/x units, compared to X/y units at the parent. This produces the ratio y/x. No such certificate exists at s = 1. Each fixed pair (k,D) also has an interval just below one on which no such certificate exists. The explicit rational interval shown in the film is for k = 1 and D = 2 only.

## The inverse tree and the sample cut

The ordinary forward trajectory is 13, 40, 20, 10, 5, 16, 8, 4, 2, 1. An odd x followed by the next odd y satisfies 3x+1 = 2^a y, with a ≥ 1. Thus B_a(y)=(2^a y−1)/3 gives all odd predecessors when the numerator is divisible by three. The parity of a is fixed by y modulo three. Three consecutive exponents of the admissible parity cycle through 2^a y equal to 1, 4 and 7 modulo nine in some order. Exactly one gives a terminal multiple of three. A multiple of three has no odd predecessors.

For first visits to 1, discard the root self-loop. Starting at a proposed endpoint, the deterministic forward map determines every odd entry, the exponent on every edge and the first hitting time. Two different first-hit words therefore cannot name the same endpoint, even at different depths. A residue table groups endpoints for weighting. It does not identify their integer paths. Terminal leaves may be counted once as physical starting integers and have zero continuing weight.

From 5 the selected words (5) and (3,2) end at 53 and 17. Explicitly, 5 → 13 → 17 uses (8×5−1)/3 = 13 and (4×13−1)/3 = 17. With trial weight one on live endpoints the two contributions total 5/53 + 5/17 = 350/901. This illustrates the scoring rule. The proof allows all prefix-free alternatives.

## Replace an adaptive cut by one-step inequalities

Write d for the word length and A_i = a_1+…+a_i for the successive exponent sums. Composition of the exact affine maps gives

    x_w = (2^A_d / 3^d) (y − δ_w),
    δ_w = sum from i=1 to d of 3^(i−1) 2^(−A_i).

Because A_i ≥ i, the offset satisfies 0 ≤ δ_w ≤ (3/2)^D−1, independent of every exponent. For fixed D and large y the ratio y/x_w therefore equals (3^d/2^A_d) times 1/(1−δ_w/y). This last factor tends to one uniformly over the words. For s > 0 all the absolute homogeneous sums are bounded by ||f||∞ times the sum, for d=1 to D, of (3^s/(2^s−1))^d. This follows by summing over all exponent words, even inadmissible ones. The bounded correction remains harmless for root-dependent choices and infinite cuts of bounded depth.

Define the one-step operator on ternary residue functions by

    (L_s g)(y) = sum, over a≥1 with 2^a y ≡ 1 (mod 3),
                 of (3/2^a)^s g((2^a y−1)/3).

A function on residues modulo 3^j becomes a function on residues modulo 3^(j+1) after applying L_s. Division by three in the child label loses one ternary digit. Define V_0=f and V_(j+1)=max(f,L_s V_j), taking the maximum separately at each row. The alternatives are stopping immediately or adding the best continuation from every child. Every prefix-free homogeneous cut of positive depth at most D is bounded by L_s V_(D−1). Missing branches can only lower its value. All these functions vanish on multiples of three.

There are arbitrarily large odd representatives of every live row modulo 3^(k+D). Apply the original inequality to these representatives and use the uniform offset bound. This gives f ≤ L_s V_(D−1) on all rows. The sequence V_j increases, so H = V_(D−1) satisfies

    0 ≤ f ≤ H ≤ V_D = max(f, L_s H) = L_s H.

The table H depends on at most K = k+D−1 ternary digits and is nonzero. This proves the reduction even if the stopping choices had access to the full root. Counting more candidate paths in the upper bound only makes the contradiction stronger.

The same availability of representative rows holds inside the inverse component of 1. The direct odd predecessors (4^t−1)/3 cover every residue modulo 3^m as t varies. Indeed v_3(4^(3^j)−1)=j+1 by induction after factoring U^3−1=(U−1)(U²+U+1) at U≡1 modulo three. Thus 4 generates the 3^m residues equal to 1 modulo three in modulus 3^(m+1). Taking t in the same period repeatedly gives arbitrarily large representatives of each live row.

## Why the linear case forces equality

Set L = L_1. Compare averages of H and LH over all residues. H averages the same over the 3^(K+1) parent rows as over the 3^K child residues because its entries repeat three times. Fix an exponent a and a child class u modulo 3^K. Exactly one parent row satisfies

    y ≡ (3u+1) × (2^a)^(-1)  modulo 3^(K+1).

Two is invertible modulo an odd modulus. Thus this exponent contributes 1/3 times its edge coefficient 3/2^a times the average of H. Summing over all a gives the multiplier 1/2+1/4+1/8+…=1. Since every entry of LH−H is nonnegative and their average is zero, LH = H row by row.

## Peel off a digit

Subtract (1/2)LH(2y) from LH(y). The shifted tail cancels term by term, including inadmissible terms treated as zero. Choose a row with 2y = 3z+1 in the residue arithmetic. The surviving first term is (3/2)H(z). The equality LH=H yields

    H(z) = (2/3) H((3z+1)/2) − (1/3) H(3z+1).

In this identity, division by two means multiplication by its modular inverse. All residue labels are allowed, including even representatives and multiples of three. If z and z′ agree modulo 3^(K−1), both arguments on the right agree modulo 3^K. Therefore H(z)=H(z′). This removes one ternary digit from the table. The identity continues to hold for the resulting function, so induction removes them all. A constant function that vanishes at zero is identically zero, contradicting H ≥ f and f nonzero.

In the diagram with K=2, 5 and 8 are respectively 12 and 22 in base three. Appending 1 gives 121 and 221, representing 16 and 25. Both equal 7 modulo 9. Their modular halves both equal 8 since twice 8 equals 7 modulo 9.

For the strict ceiling at fixed (k,D), normalize the nonnegative live entries of H to have sum one. This is a compact finite-dimensional simplex. The finitely many rows of L_s are continuous in s near one by uniform convergence of the geometric tails there. A sequence of feasible normalized tables with s tending to one would have a convergent subsequence giving a feasible table at one. The contradiction above therefore also gives a gap whose size may depend on k and D.

## Exact rational witness in the one-digit, two-step case

Here K=2. The columns are the live classes 1,2,4,5,7,8 modulo 9. The 18 live rows are in increasing order modulo 27. The order of 2 modulo 27 is 18, so for each row y and column x there is a unique a in 1,…,18 satisfying 2^a y ≡ 3x+1 (mod 27). All subsequent exponents in that entry differ by 18. Set

    M(t)[y,x] = 3 t^a/(1−t^18),
    J[y,x] = 1 if y ≡ x (mod 9), and 0 otherwise.

At t=1/2, the row inequalities are (M−J)H ≥ 0. Multiply them in order by

    38, 36, 36, 32, 36, 24, 38, 48, 39,
    32, 42, 36, 38, 30, 30, 32, 54, 0.

Adding gives the column vector (−6,−6,−6,−6,−6,−6) of combined coefficients. Its dot product with a nonzero nonnegative H is negative. The supposed inequalities require this dot product to be nonnegative. This is the contradiction shown in the animation.

At t=51/100 the same multipliers make every column strictly smaller than −67/50. For log₂(100/51) ≤ s ≤ 1, one has 3^s ≤ 3 and 2^(−s) ≤ 51/100. So M(51/100) bounds every true transfer coefficient from above. This excludes the whole closed interval, with lower endpoint approximately 0.9714308478, for k=1,D=2. The calculation works with exact fractions and includes the entire infinite exponent tail. Run certificate_check.py to replay it and the worked example.

## Relation to earlier counting results

Krasikov and Lagarias built on the earlier tree-search and difference-inequality programs. Their Theorem 6.1 gives at least X^0.84 starts reaching any fixed positive target coprime to three for sufficiently large X depending on the target. Section 6 also studies averages of the rows of their specific linear programs. Their residue inequalities and their lower bound do not assert this no-go theorem for arbitrary adaptive prefix-free odd-path choices with endpoint weights. [Krasikov and Lagarias, Acta Arithmetica 109 (2003), 237–258](https://arxiv.org/pdf/math/0205002)

Borgatta transfers a feasible Krasikov–Lagarias row vector to many short paths on a height-crossing cut for nonperiodic roots congruent to two modulo three. Such paths have a logarithmic time bound as the height grows. The result in this lesson fixes the maximum number of odd steps in each local certificate at all heights. [Borgatta, A logarithmic clock for Krasikov–Lagarias inverse-tree cuts (2026)](https://rstation.ai/problems/collatz/papers/220)

Mazur proves that the physical predecessor set of each fixed positive target coprime to three has positive lower natural density. The positive constant and threshold may depend on the target. That theorem is compatible with a limitation on uniform local certificates. [Mazur, Positive Lower Density of Collatz Predecessors (2026)](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html)

An average-only condition, growing memory, unbounded local depth and weights that use additional arithmetic information all lie outside this argument. The Collatz conjecture asks whether every positive start reaches one. The local obstruction provides neither universal convergence nor a counterexample.
