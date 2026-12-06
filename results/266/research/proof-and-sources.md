# The coefficients that stay — rational q-Catalan polynomials

For integers a,b ≥ 1 and d in {2,3} with gcd(a,b)=gcd(a,b+d)=1, every coefficient of C(a,b+d)−C(a,b) is nonnegative. There is no size bound on a. The same argument includes d=1. At a=1 all the polynomials equal one.

C(a,w) = R(a−1,w)/[a], where R(m,w) = [m+w choose m]_q counts partitions by area inside an m by w rectangle. The q-integer [a] is 1+q+...+q^(a−1). The first parameter, degree and indeterminate q are held fixed as the width varies.

C(3,2) = 1+q². C(3,4) = 1+q²+q³+q⁴+q⁶. C(3,5) = 1+q²+q³+q⁴+q⁵+q⁶+q⁸. For the gap from 2 to 5 the numerator difference F is the sum of the interval indicators [3,6], [4,8] and [5,10], read on integer degrees. The quotient difference H has ones at 3,4,5,6 and 8 and zero elsewhere.

For a≥2 the newly admitted shapes have a full row of length w. After deleting that row, there is an arbitrary remainder in an (a−2)-by-w box. Thus F = Σ_{w=b+1}^{b+d} q^w R(a−2,w) = [a]H. Coprimality at each endpoint gives exact polynomial division. Each shifted summand has symmetric unimodal coefficients with center aw/2. Let L=a(b+1)/2 and U=a(b+d)/2. Extend coefficient profiles by zero. Then f_j−f_(j−1)≥0 for j≤L and f_j−f_(j−1)≤0 for j>U. Adjacent sliding windows give h_j−h_(j−a)=f_j−f_(j−1). For k≤L walk left in steps of a to zero. For k>U−a walk right to zero, using the slope starting at k+a. Both comparisons give h_k≥0. For d=2 the center spread U−L=a/2. For d=3 it is a, and the left rule includes equality. At d≥4 the spread exceeds a. This criterion alone leaves a region undecided, and gives no counterexample to Armstrong's broader conjecture.

Primary sources and earlier work

Drew Armstrong, Lattice Points and Rational q-Catalan Numbers, Conjecture 1.1 and sections 5, 7–9. Armstrong proves all gaps for a≤20. The worked small polynomials also appear in his discussion of Johnson statistics. https://doi.org/10.1007/s00026-026-00819-9 | https://arxiv.org/abs/2403.06318

Victor Reiner, Dennis Stanton and Dennis White, The Cyclic Sieving Phenomenon, Proposition 10.1(iii) and Corollary 10.4. Their division criterion applies to a symmetric unimodal numerator. https://doi.org/10.1016/j.jcta.2004.04.009

Kathleen O’Hara, Unimodality of Gaussian coefficients: A constructive proof, Journal of Combinatorial Theory A 53 (1990), 29–52. The standard unimodality theorem supplies the shape of each rectangle chart. https://doi.org/10.1016/0097-3165(90)90018-R

The film explains the private portfolio result 266 from November 30, 2026. It makes no worldwide priority claim. The literature reviewed for the film did not yield an earlier proof of the uniform gap-two and gap-three comparisons. Included research and audit notes record the full proof and the scope of the portfolio's formal verification.
