# Notes for the animated proof

For a prime p ≡ 5 (mod 6) write k = (p − 2)/3. Then k is odd. The length under discussion is p − k = 2k + 2. A partial transversal consists of cells with distinct rows, columns and symbols in the addition table of the field with p elements.

## A worked board

Use rows and columns labelled 0 through 4 modulo 5. The four selected triples (row, column, symbol) are (0,3,3), (1,0,1), (2,2,4), (4,1,0). The missing sets are A = {3}, B = {4} and C = {2}. Since 3 + 4 ≡ 2 modulo 5, the cell labelled row 3, column 4 accepts the fifth mark. The rows and columns in the diagrams are always labelled from zero.

## Two tests for a stuck selection

A missing symbol in A+B yields a free cell. A stuck selection thus requires (A+B) ∩ C empty. The sum of all residues vanishes in the field. Add the selected symbol equations and subtract the used totals from the full totals to get ΣA + ΣB = ΣC. With D = −C, there is no zero in A+B+D, yet ΣA + ΣB + ΣD = 0 in the field. Each of the three sets has k elements. These are necessary conditions for a stuck board. Ruling them out suffices for the result.

## Finding the common progressions when k ≥ 23

For nonzero frequency s set F_X(s) = Σ_{x∈X} exp(2πisx/p), and let N_X(s) be the maximum number of elements of sX inside an interval of (p+1)/2 residues. Freiman’s semicircle lemma gives |F_X(s)| ≤ 2N_X(s) − k. Order the three values N_X(s) as u ≤ v ≤ w. If w+2v ≤ 2k+5 at every nonzero frequency, then x+y+z ≤ k+10 there, with x,y,z the moduli of the three Fourier coefficients.

The Fourier expansion of the number of zero triples gives k³ ≤ Σ_{s≠0} xyz. Parseval gives Σ_{s≠0} x² = k(p−k), and likewise for y and z. AM–GM gives 9xyz ≤ (x+y+z)(x²+y²+z²). Combining these inequalities gives 3k² ≤ (k+10)(2k+2), so k²−22k−20 ≤ 0. But that expression equals (k−23)²+24(k−23)+3 and is positive for k ≥ 23. At some nonzero frequency w+2v ≥ 2k+6.

Choose the sets X,Y attaining w,v. The two chosen portions lie in same-step progressions inside semicircles, with widths totaling at most p−1. Their pair sums rectify into the integers. Put r=|X+Y|−2k. Cauchy–Davenport gives r≥−1, and avoidance of the third set gives r≤2. In Grynkiewicz, Proposition 3.2, the remaining tests are p≥4r+9, |X+Y|≤3(p+1)/4, and w+2v−4≥|X+Y|. All hold. The proposition covers X, Y and the negative complement of their sumset by progressions of a common difference. For X and Y the bound on length is k+r+1 ≤ k+3. For the negative complement it is p−|X+Y|+r+1 = k+3. The third set lies inside the last progression.

## The endpoint obstruction

For k≥9, rescale that common step to 1 and lift the three sets to u_i + X_i, with X_i ⊂ [0,L_i] containing both endpoints. Each contains k integers and has at most three holes. Let L=Σu_i, U=L+ΣL_i. Each integer six inward from either end of [0,L_1+L_2] has at least seven representations in the full first two intervals. Deleting at most six points across the two sets does not destroy all of them. The resulting middle interval has length at least 2k−13 ≥ 5. Gaps between consecutive points in the third set are at most four. Hence the lifted triple sumset contains [L+6,U−6]. This interval avoids multiples of p. Moving one lift by a multiple of p gives L≥−5 and U≤p+5.

Let S be the sum of all labels of the three lifted sets and T=k(k−1)/2. If L≥1 then S ≥ 3T+k = M. Otherwise L=−t, with m=t+1≤6. Since each X_i contains zero, every pair avoids the integer sum t. Write q_i for the number of holes in [0,t] in strip i. Reflecting one strip in t/2 inside the window gives q_i+q_j≥m. Thus Q=Σq_i≥3m/2. In strip i each of its q_i holes precedes k−m+q_i later points, giving excess over T at least q_i(k−m+q_i). By Σq_i²≥Q²/3, the combined excess is at least 3km/2−3m²/4 ≥ km since 2k≥3m. The lifts contribute kL=−k(m−1), and S≥3T+k follows again. Reflect the lifts, adding p to one whole strip. The new left endpoint sum is p−U≥−5. The same bound applies to the new total kp−S. Thus M≤S≤kp−M, strictly between ((k−1)/2)p and ((k+1)/2)p. The endpoints are consecutive multiples because k is odd. Balance required S divisible by p, a contradiction.

## The cases below 71

The nine primes are 5, 11, 17, 23, 29, 41, 47, 53 and 59. Evans, Mammoliti and Wanless had established the first four. For the five additional primes, two exact enumerations tested the unused-set conditions. A 2-atom bound from Grynkiewicz’s Theorem 2.8(2) gives an atom of size two or three. Normalize two of its points to 0 and 1. The union of A with A+1 then has at most k+5 elements, so A has at most five cyclic runs. Enumerate run and gap lengths and test necessary conditions in the five-run case. Theorem 2.13(1) propagates sufficiently short row sets to the established progression obstruction. The remaining branches enumerate distinct columns or symbols and test every admissible omission with the required total. The two implementations used different row representatives and coordinate orders. Both excluded all five primes. A checker also replayed the four published cases.

The result addresses this specific length. The broader spectrum remains open. Independent mathematical and finite replay is distinct from end-to-end Lean formalization. The six checked supporting lemmas cover the missing-label moment, a sorted-label hole bound, endpoint cost, exclusion of a multiple, the concentration estimate given Fourier energy and absence, and the list of small primes. See references.txt for the primary sources.
