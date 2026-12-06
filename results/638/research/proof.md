SOLVED

**The sharp radius is $4/3$.** For every complex quintic $p$ with all its zeros in the closed unit disk, and every zero $a$ of $p$, there is a zero $w$ of $p'''$ with $|a-w|\le 4/3$. Sendov’s example attains equality. I verified Chat 638 in the registry and checked both directions of the sharp-radius theorem in Lean 4.

### Proof

List the other four zeros as $z_1,\ldots,z_4$, counting multiplicity. Set


$$
b=\frac14\sum_{j=1}^4 z_j,\qquad
k=\frac{a-b}{5},\qquad t=|k|,\qquad
e=\frac1{20}\sum_{j=1}^4(z_j-b)^2.
$$


The mean $b$ belongs to the unit disk, so $5t\le 1+|b|\le2$.

Write $A$ for the leading coefficient of $p$. Since $\sum_j(z_j-b)=0$, the coefficient of $Y^2$ in $\prod_j(Y-(z_j-b))$ is $-\tfrac12\sum_j(z_j-b)^2$. Multiplying by $Y-5k$ and differentiating three times gives


$$
\frac{p'''(b+Y)}{60A}=(Y-k)^2-k^2-e.
$$


Thus the two derivative zeros are $b+k\pm s$, where $s^2=k^2+e$.

The unit-disk hypothesis controls the product $|s-k||s+k|=|e|$. Indeed,


$$
|e|\le\frac1{20}\sum_j|z_j-b|^2
=\frac{\sum_j|z_j|^2-4|b|^2}{20}
\le\frac{1-|b|^2}{5}
\le\frac59-\frac{4t}{3}.
$$


The last inequality follows from the identity


$$
\frac59-\frac{4t}{3}-\frac{1-|b|^2}{5}
=\frac15\left(|b|-\frac23\right)^2+\frac4{15}(1+|b|-5t).
$$



Choose the sign of $s$ so that $\ell=|s-k|\le u=|s+k|$, and take $w=b+k+s$. Write $D=|a-w|=|4k-s|$. The triangle inequality gives $2t\le\ell+u$ and $D\le3t+\ell$. Expanding squared moduli gives


$$
2D^2=5\ell^2-3u^2+30t^2.
$$



When $t\le1/3$, the ordering $\ell\le u$ and the product bound give


$$
D^2\le15t^2+\ell u
\le15t^2+\frac59-\frac{4t}{3}
=\frac{16}{9}-\left(\frac13-t\right)\left(15t+\frac{11}{3}\right)
\le\frac{16}{9}.
$$



When $1/3\le t\le2/5$, the same product bound gives


$$
t^2-\ell u-\left(4t-\frac43\right)^2
\ge15\left(t-\frac13\right)\left(\frac7{15}-t\right)\ge0.
$$


In particular, $\ell^2\le\ell u\le t^2$. Since $2t-\ell\le u$,


$$
(t-\ell)^2=t^2-\ell(2t-\ell)
\ge t^2-\ell u\ge\left(4t-\frac43\right)^2.
$$


Both quantities being squared are nonnegative. Hence $t-\ell\ge4t-4/3$, which gives $D\le3t+\ell\le4/3$.

For sharpness, Sendov’s polynomial


$$
p_0(z)=(z-1)\left(z^2+\tfrac43z+1\right)^2
$$


has zeros $1$ and $(-2\pm i\sqrt5)/3$, all on the unit circle. Its third derivative is $60(z+1/3)^2$, so the distance from $a=1$ to the only derivative zero is exactly $4/3$. [Sendov, §3.2.4, Lemma 7 and equation (16)](https://www.math.bas.bg/serdica/2002/2002-283-304.pdf#page=18)

### Prior work and verification

Sendov conjectured the matching upper bound immediately after Lemma 7. Uluchev reported a numerical value of $1.3326$ for this degree and derivative order. The general higher-derivative theorem of Ismoilov, Li, Rakhimov and Tan gives $3/2$ here. I found no earlier proof of the quintic $4/3$ upper bound in the literature searched. [Sendov’s conjecture](https://www.math.bas.bg/serdica/2002/2002-283-304.pdf#page=18) · [Uluchev, §3](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2002/files_CTF-2002/P2-41-Uluchev.pdf#page=4) · [Ismoilov et al., Theorem A](https://arxiv.org/html/2611.23039v1#S1)

Lean **4.19.0** checked `Sendov638.radius_iff` for every real radius $R$, with the universal property quantified over arbitrary complex polynomials of degree exactly five. The checker exited successfully. Its axiom report listed `propext`, `Classical.choice`, and `Quot.sound`. The only direct imports are `Mathlib.Analysis.Complex.Polynomial.Basic` and `Mathlib.Tactic.ComputeDegree`, at mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
