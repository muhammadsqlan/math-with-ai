Mathematical notes • Sun’s scalar binomial sums
The exponent m is fixed throughout the film. A(n) denotes the row total A_m(n), B(n) its largest unpowered count, and S(n)=A(n)/B(n)^m. A growth factor is a new positive total divided by the previous total. Strict log-convexity means that each growth factor exceeds the one before it.

Zhi-Wei Sun, A family of polynomials and related congruences and series, Conjecture 1.1(i), second assertion. Frontiers in Combinatorics and Number Theory 2 (2026), 1–22.
https://arxiv.org/html/2505.02767v4#S1

Qiping Zhou’s answer of 24 July 2026 and Sun’s scalar follow-up of 25 July, MathOverflow question 479301. Zhou found a negative coefficient of q² at m=5, n=7. Sun asked about ordinary totals (q=1) for m≥5.
https://mathoverflow.net/questions/479301/on-the-polynomials-sum-k-0n-binomnkkm-qk/513542#513542

Askar Dzhumadil’daev and Damir Yeliussizov, Power Sums of Binomial Coefficients, Journal of Integer Sequences 16 (2013), Article 13.1.4. Their Theorem 6 factors polynomials in the upper limit with the lower binomial index fixed. For n≥1 the sum in this film is their f_{n,m}(n+2).
https://cs.uwaterloo.ca/journals/JIS/VOL16/Yeliussizov/dzhuma6.pdf

The written proof reproduced in reviewed-result.md establishes the strict scalar inequality for all positive row indices and all integer powers m≥2. Its Lean specification and several auxiliary checks were accepted. The full mathematical argument is a written proof. The equal-power coefficientwise questions at m=2 and 3 remain unresolved in the sources reviewed for the film.

Worked values for m=2
Row 0: 1² = 1
Row 1: 1² + 2² = 5
Row 2: 1² + 3² + 6² = 46
Row 3: 1² + 4² + 10² + 20² = 517
The first two growth factors are 5 and 46/5 = 9.2.

The strip-counting diagram evaluates the bound without calculus. The sum of j(j-1)/4^j over all lengths j counts strips weighted by (1/4)^j, with two colors in distinct positions. Order the colors in 2 ways. The two marked squares weigh 1/16 together. The three independently varying gaps each have total weight 4/3. Multiplying gives 8/27.

The direct first-row check in the film is equivalent to the boundary case in the written proof. For m≥2, (3/2)^m ≥ 9/4 > 2 and 6^m > 4^m. Thus 1+3^m+6^m > (1+2^m)^2.
