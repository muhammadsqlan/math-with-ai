# A stronger upper bound for peaceable queens

For every positive odd integer n, any placement of m queens of each of two colors on an n × n toroidal board with no line shared by opposite colors satisfies

    100000 m ≤ 11357 n².

This limits each army to 11.357% of the board. The optimum on general odd boards and the sharp asymptotic density along odd side lengths remain open. Clinch, Drescher, Huynh and Saffidine proved the earlier bound m ≤ n²/8 for every odd n. [Theorem 1.4](https://arxiv.org/html/2406.06974v3#S1.Thmtheorem1.4)

## 1. Tag the lines

Take coordinates modulo n. A square (x,y) has four line labels x, y, x+y, x−y. Tag every line used by a dark queen dark and every line used by a light queen light. The peaceable rule makes this consistent. Give the remaining lines arbitrary tags.

Pick a uniform square. The score S counts its dark tags, with a possible value from 0 to 4. Its odd-score indicator is H, equal to 1 when S is odd and 0 otherwise. Let δ be the fraction of odd squares, and write p₁,p₂,p₃,p₄ for the fractions of dark lines in the four families. Define a=m/n², μ as the mean score, u=|μ−2|, and v as the sum of pᵢ(1−pᵢ). A dark queen requires S=4, and a light queen requires S=0.

Each pair of distinct line labels at a uniform square is uniformly distributed over all ordered label pairs. In fact, knowing two labels determines the square uniquely. For the two diagonal labels, add or subtract them to obtain twice a coordinate, then divide by two modulo n. This division works for every odd n. The other inverses use only a sum or a difference. Independence of each pair of tags gives μ=Σpᵢ and Var(S)=v, by expanding the square of the centered sum.

## 2. Cancel six parities

Pick x,y,t independently and uniformly modulo n. Starting at (x,y), add each of the following offsets. The table gives the coefficients of t in each line label, after removing the common label at (x,y).

| Cell | Offset | Column | Row | Sum | Difference |
|---|---|---:|---:|---:|---:|
| A | (0,0) | 0 | 0 | 0 | 0 |
| B | (4t,0) | 4 | 0 | 4 | 4 |
| C | (t,t) | 1 | 1 | 2 | 0 |
| D | (3t,t) | 3 | 1 | 4 | 2 |
| E | (t,−t) | 1 | −1 | 0 | 2 |
| F | (3t,−t) | 3 | −1 | 2 | 4 |

Every row, sum-diagonal and difference-diagonal tag in this list occurs in pairs. The inner column tags also occur twice. The sum of all six scores therefore has the same parity as the sum of the two outer column tags. This multiplicity argument includes t=0 and any other coincidences. If the outer tags differ, at least one of the horizontal pairs AB, CD, EF has different score parities.

## 3. Count those three mismatches

Write p for the fraction of dark columns. The outer columns x and x+4t are independent uniform labels because 4 is invertible modulo odd n. Opposite outer tags occur with probability 2p(1−p).

For a mismatch at AB that also has different outer tags, one of A and B must be odd. Fix the coordinates of A. If A is odd, the opposite-tag probability at the other column equals p or 1−p, hence at most max(p,1−p). Averaging costs at most δ max(p,1−p). The same argument works with B fixed, since t is still uniform conditional on B. Together these two endpoint charges cost at most 2δ max(p,1−p).

For CD, fix its row r=y+t. The pair (x,t) is still uniform, and the map to the two columns (x+t,x+3t) is invertible since their difference is 2t. Write q(r) for the odd fraction of that row. The conditional mismatch probability is exactly 2q(r)(1−q(r)). Across rows the mean of q is δ. The mean of q² is at least δ² because the mean of (q−δ)² is nonnegative. Thus the average cost for CD is at most 2δ(1−δ). The lower pair EF has the same bound, with r=y−t.

An outer-tag difference implies at least one of the three mismatches. Add the three upper bounds, then divide by two.

    p(1−p) ≤ δ max(p,1−p) + 2δ(1−δ).                         (1)

The argument applies to each line family. Interchanging coordinates exchanges columns and rows. Changing coordinates to X=x+y and Y=x−y exchanges the original diagonal labels with the new coordinate labels. In these coordinates X+Y=2x and X−Y=2y, which only permutes the old line labels because n is odd. Thus (1) holds for all four pᵢ with the same δ.

Add (1) four times. The sum of the four maxima is 2+Σ|pᵢ−½|. By Cauchy–Schwarz, that final sum is at most 2√(1−v), since Σ(pᵢ−½)²=1−v. Hence

    v ≤ (10+2√(1−v))δ − 8δ².

Expanding the nonnegative square (√(1−v)−8δ)² gives
2δ√(1−v) ≤ (1−v)/8+8δ². Substitute this into the preceding bound to cancel the δ² terms.

    80δ ≥ 9v−1.                                                 (2)

## 4. Pay for both armies from the same score distribution

Let bⱼ be the fraction of squares with score j. The mean of (S−2)² is v+u² by expanding around μ. Reading off the five squared weights gives

    v+u² = 4(b₀+b₄)+δ.

Both end fractions are at least a, so v+u²−8a ≥ δ. Also u=|2(b₄−b₀)+(b₃−b₁)| ≤ 2|b₄−b₀|+δ. The end fractions sum to twice their minimum plus their absolute difference. Thus v+u²−8a ≥ 4|b₄−b₀|+δ ≥ u. We have obtained two bounds on 8a at once.

    8a ≤ v+u²−max(δ,u).                                        (3)

Because u=|Σ(pᵢ−½)|, Cauchy–Schwarz gives u² ≤ 4(1−v). Looking only at the contributions of the two end scores to Var(S) gives another useful estimate. Each end has mass at least a, and their distances to μ are 2+u and 2−u in some order.

    v ≤ 1−u²/4,             a(8+2u²) ≤ v.                       (4)

## 5. Check every possible u with rational arithmetic

Let K=11357/100000 be the target share. Since S lies between 0 and 4, the imbalance lies between 0 and 2.

- For 0 ≤ u ≤ 1/10, use (2) in the δ half of (3) to get 8a ≤ (71v+1)/80+u². Applying (4) gives 8a ≤ 9/10+(249/320)u². At u=1/10 the right-hand side is at most 8K. Squaring preserves the order of these nonnegative values of u.
- For 1/10 ≤ u ≤ 1/2, the u half of (3) and (4) give 8a ≤ 1−u+3u²/4. This expression decreases on the stated interval. Subtracting its value at 1/10 gives (u−1/10)(−1+3(u+1/10)/4) ≤ 0. Its value at 1/10 is at most 8K.
- For 1/2 ≤ u ≤ 2, (4) gives a ≤ (1−u²/4)/(8+2u²). The numerator is nonnegative and decreases, while the positive denominator increases. At u=1/2 the quotient is at most K.

Consequently a ≤ 11357/100000 in every case.

## The two examples in the film

On the seven-by-seven board, the dark line labels are columns {2,5}, rows {2,3}, sums {4,6}, and differences {0,2}. All other labels are light. The squares (2,2) and (4,5) accommodate a dark and a light queen. At the base (1,3) with t=1, the six scores in table order are 2,3,2,1,4,3. Three are odd, and the outer tags are light and dark. The histogram of scores 0,1,2,3,4 is 11,25,9,3,1. In row 1 the odd squares have columns 1 and 2. There are 2·2·5=20 ordered draws with a parity mismatch out of 49 possible draws. Equation (2) with v=40/49 forces at least 311/80 odd squares, hence at least four. The actual count is 28.

A 21 × 21 board has 441 squares. The earlier upper bound permits at most 55 whole queens per color. The reviewed bound gives 441·11357/100000=50.08437, hence at most 50 per color. Whether 50 can be achieved on this board is a separate question from this example's upper-bound calculation.

## Verification and scope of the literature check

The private review entry for result 1499 in Publication-shortlist.md reports an independent, end-to-end Lean 4.19 verification in the literal odd toroidal board model using standard axioms. The reported coefficient is exactly 11357/100000. The local file Arithmetic.lean replays the final real-algebra step shown here. The board reduction and conditioning argument are given above. The companion exact-arithmetic script checks the pictured examples and the endpoint comparisons.

Clinch, Drescher, Huynh and Saffidine prove the 1/8 bound and describe line families in their odd-board upper-bound argument. Their quadratic program uses overlap counts between line families. The six-square parity calculation here uses relations between translated squares. [Theorem 1.4 and §4.1](https://arxiv.org/html/2406.06974v3#S1.Thmtheorem1.4)

Jan Philipp Harries's general formula covers even tori. The finite odd-board computations in the associated work and sequence give individual values. Jason Davies's November 2026 preprint addresses finite ordinary boards and gives even-torus checks. None of these statements supplies the universal odd-board bound proved above. [Harries's paper](https://github.com/jphme/math-problems/blob/main/peaceable-queens-even-torus/peace_even_torus.pdf) · [A279405](https://oeis.org/A279405) · [Davies's preprint record](https://aixiv.online/abs/2611.02283)
