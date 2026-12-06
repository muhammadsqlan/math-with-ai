# Proof audit for problem 266

30 November 2026. The registered gap-two assertion is correct for all positive a and b with both endpoints coprime to a. The same proof works for gaps one and three. At a=35 the step from 19 to 22 illustrates why intermediate coprimality cannot be required. Both 20 and 21 have a common factor with 35.

## Argument

For a>=2 the difference of the Gaussian numerators is the sum of q^w R(a-2,w) over b<w<=b+d. The shifted summand has center aw/2. Write F=[a]H with integer polynomial H. Its coefficients satisfy h_j-h_(j-a)=f_j-f_(j-1), with zero padding. Put L=a(b+1)/2 and U=a(b+d)/2. When k<=L, stepping left by a ends at zero through nonnegative first differences. When k>L, k+a>U provided U-L<=a. Stepping right now ends at zero through nonpositive differences. The spreads for d=1,2,3 are 0, a/2 and a. Equality at d=3 works because k>L is strict. The central coefficients at a half-integer center agree by reflection. At a=1 the difference vanishes. For a general gap of four or more the spread test no longer supplies this bound.

## Kernel checks

GapTwoCatalan266Full.lean contains the original recurrence and gap-two proposition. The old reduction is compatible with mathlib after removing two tactics that follow goals already closed by rewriting. Its original 4.36.0 Init-only file was independently rechecked. The complete file uses Lean 4.19.0 and installed mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Source SHA-256 = 03bbd3236f668bfc6e5c7ada3b8656c90e6e89c1b232e4d48be10376eea4d41d.

- endpoints proves bounded integral quotient profiles from the two Pascal identities. For a fixed numerator g, the steps s for which (1-X^s)g=(1-X^a)p with finite integer p are closed under positive subtraction. Steps a and r work, so gcd(a,r)=1 gives step one.
- gaussian proves both zero-padded slope inequalities for the original rect at every integer degree. Binary words of length m+w with m ones and fixed area have cardinality rect m w j by the same Pascal recurrence. Weighted adjacent swaps give adjoint raising and lowering maps. Their commutator acts by mw-2j at level j, giving injectivity below the center. Reflection supplies the second inequality.
- gapTwoUnconditional has exactly the original gapTwoStatement type. shortGaps covers all natural d<=3 and requires only endpoint coprimality.
- catalan_exact verifies exact monic division of the Gaussian polynomial by the geometric sum. catalan_shortGaps constructs D in N[X] whose coefficient map into Z[X] is the difference of the two canonical quotients. It handles every degree, including the constant term.
- chain, primePower and twoOddPrimes give the stated unrestricted-gap consequences. The last two apply to a=p^e and a=p^e q^f with p,q odd primes, respectively. The second form permits zero exponents. All results appear in namespace RationalCatalan266. The full unrestricted conjecture for arbitrary a has wider scope.

## Primary literature

Armstrong's Conjecture 1.1 ranges over every b<c with both endpoints coprime to a. Sections 7-9 establish every gap at a<=20 via Johnson statistics and finite tests of the stronger germ conditions. Section 5 records the classical endpoint divisibility. The article appeared on 28 April 2026. [Published article](https://doi.org/10.1007/s00026-026-00819-9) and [preprint history](https://arxiv.org/abs/2403.06318).

Reiner, Stanton and White, Proposition 10.1(iii) and Corollary 10.4, handle a symmetric unimodal numerator and individual coprime quotients. Gap one also follows by their proposition after removing q^(b+1), which is coprime to [a]. At gaps two and three the shifted summands have different centers. Reiner and Stanton's earlier two-cell inequalities insert a shift to center the difference. [Cyclic sieving, section 10](https://www-users.cse.umn.edu/~reiner/Papers/cycsieve.pdf) and [Specialized Schur differences](https://doi.org/10.1023/A:1008623312887).

Gatzweiler and Krattenthaler, Theorem 8, characterize polynomiality and positivity for an individual rational q-Catalan expression. In Phan's subsequent 27 October 2026 preprint, Conjecture 8.21 and Theorem 9.16 compare adjacent degrees k-1,k at fixed x,N. Armstrong instead compares two widths at the same degree. I found no prior source establishing the uniform gap-two or gap-three assertions in the primary texts checked. Priority remains unverified. [Gatzweiler and Krattenthaler](https://pmc.ncbi.nlm.nih.gov/articles/PMC12711936/) and [Phan, sections 8.8 and 9.5](https://hexagonmath.org/pdf/2610.00579v1).

## Reproduction

Use the above mathlib checkout with its matching Lean toolchain and compiled dependencies. In that project, lake env lean -j1 /path/to/GapTwoCatalan266Full.lean checks the file. The recorded local run used the installed binary directly with LEAN_PATH containing mathlib and its dependency olean directories. The shared resource guard returned launch_safe=true before the checker ran. The worker was pinned to CPU 8 at niceness 19. See check.log for memory limits, timing and the kernel's axiom reports.
