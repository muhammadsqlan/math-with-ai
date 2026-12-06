# Exact worst-case coverage for samples of sizes (1, n)

For every $n\ge 1$, the registered melded upper bound has **exact worst-case coverage $19/20$**:


$$
\inf_{p,q\in[0,1]}\Pr_{p,q}\!\left(q-p\le U_n(X,Y)\right)=\frac{19}{20}.
$$


The analytic proof below includes the mode estimate used in the film. The final section records the original Lean statement of the coverage inequality.

## Proof

Write $\alpha=1/20$ and $d=q-p$. The observations are independent, with $X\sim\mathrm{Bernoulli}(p)$ and $Y\sim\mathrm{Binomial}(n,q)$. For $y<n$, take $B_y\sim\mathrm{Beta}(y+1,n-y)$, and set $B_n=1$. The bounds $U_n(0,y)$ and $U_n(1,y)$ are the $19/20$-quantiles of $B_y$ and $B_y-V$, respectively, where $V$ is independently uniform on $[0,1]$.

First consider $q=1$. Then $Y=n$, and the two possible bounds are $1$ and $19/20$. The noncoverage probability is $p$ when $p<\alpha$, and zero otherwise. This proves the bound on this edge and establishes sharpness by taking $p\uparrow\alpha$.

For $q<1$, define the binomial lower tails


$$
F_y(t)=\sum_{j=0}^{y}\binom nj t^j(1-t)^{n-j},\qquad F_{-1}(t)=0.
$$


Write $S_y(t)=\Pr(B_y>t)$. For $0\le t<1$, we have $S_y(t)=F_y(t)$. Indeed, for $y<n$, realize $B_y$ as the $(y+1)$-st order statistic of $n$ independent uniforms. It exceeds $t$ exactly when at most $y$ of them are at most $t$. The auxiliary tail for $X=1$ is therefore


$$
T_y(d)=\Pr(B_y-V>d)=\int_0^1 S_y(d+s)\,ds.
$$



The order-statistic coupling makes both bounds nondecreasing in $y$, and $U_n(1,y)\le U_n(0,y)$. Thus the counts causing strict noncoverage are initial segments with last indices $a$ for $X=0$ and $b$ for $X=1$, where $a\le b$ and $-1$ denotes an empty segment. The noncoverage probability is


$$
R=(1-p)F_a(q)+pF_b(q).
$$


A quantile strictly below $d$ implies that its auxiliary tail at $d$ is at most $\alpha$. Consequently $S_a(d)\le\alpha$ when $a\ge0$, and $T_b(d)\le\alpha$ when $b\ge0$.

If $b=-1$, then $R=0$. If $a=-1$ and $b\ge0$, monotonicity of $S_b$ gives


$$
R=pF_b(q)\le\int_0^p S_b(d+s)\,ds\le T_b(d)\le\alpha,
$$


since $d+p=q<1$. This includes every $d\le0$, because $U_n(0,y)\ge0$.

It remains to consider $0<d\le q<1$ and $0\le a\le n-1$. We now have


$$
F_a(d)\le\alpha,\qquad \int_d^1 F_b(t)\,dt=T_b(d)\le\alpha. \tag{1}
$$


If $a=n-1$, then


$$
R\le 1-(1-p)q^n\le 1-d^n=F_a(d)\le\alpha.
$$


Here $(1-p)q-d=p(1-q)\ge0$ and $q^{n-1}\ge d^{n-1}$.

Suppose $0\le a\le n-2$. Put $A=F_a$, $B=F_b$, and $h=B-A$. Differentiation gives


$$
g(t)=-A'(t)=n\binom{n-1}{a}t^a(1-t)^{n-1-a}.
$$


We first show that **$g$ is nonincreasing on $[d,1]$**. Its mode is $r=a/(n-1)$, so it suffices to show $A(r)\ge\alpha$. Indeed, $A$ is strictly decreasing and $A(d)\le\alpha$.

For $a=0$, $A(r)=1$. Otherwise let $N=n-1$, $W\sim\mathrm{Binomial}(N,r)$, $Z=W-a$, and $v=\mathbb E Z^2=a(N-a)/N\ge1/2$. Expanding the fourth moment of the sum of centered independent Bernoulli variables gives


$$
\mathbb E Z^4=3v^2+v\bigl(1-6r(1-r)\bigr)\le5v^2.
$$


Hölder’s inequality gives $(\mathbb E|Z|)^2\ge v^3/\mathbb E Z^4$. Since $\mathbb E Z=0$, its negative part satisfies $\mathbb E Z_-=\mathbb E|Z|/2$. Cauchy–Schwarz now yields


$$
\Pr(W<a)\ge\frac{(\mathbb E Z_-)^2}{v}
\ge\frac{v^2}{4\mathbb E Z^4}\ge\frac1{20}.
$$


Adding one Bernoulli trial to $W<a$ leaves the total at most $a$. Hence $A(r)\ge1/20$, proving the required monotonicity.

Finally, **$h/g$ is nondecreasing on $(0,1)$**. For each $a+1\le j\le b$, the $j$-th term of $h$, divided by $g$, is a positive constant times


$$
t\left(\frac{t}{1-t}\right)^{j-a-1}.
$$


This gives two cases.

- If $h(q)\le g(q)$, then $g(t)\ge g(q)$ for $d\le t\le q$. Thus
  

$$
R=A(q)+p\,h(q)\le A(q)+\int_d^q g(t)\,dt=A(d)\le\alpha.
$$


- If $h(q)>g(q)$, then $h(t)\ge g(t)$ for $q\le t<1$. Therefore $\int_q^1 B(t)\,dt\ge\int_q^1g(t)\,dt=A(q)$. Also $\int_d^q B(t)\,dt\ge pB(q)$, because $B$ is nonincreasing. Adding gives
  

$$
R=A(q)+p\,h(q)\le A(q)+pB(q)\le\int_d^1B(t)\,dt\le\alpha
$$


  by (1).

This proves the claim for all $n,p,q$.

## Closest prior work

Fay, Proschan and Brittain proposed the coverage conjecture and studied the independent-binomial case numerically. A July 2026 follow-up still describes numerical evidence for one-sided 95% binomial coverage. Frey and Zhang’s counterexample concerns differences of population quantiles. I found no earlier proof for the registered sample sizes $(1,n)$. [Fay, Proschan and Brittain, §§4 and 6](https://doi.org/10.1111/biom.12231) · [Fay, Mateja and Grieco, §5.1](https://arxiv.org/html/2607.28929v1#S5.SS1) · [Frey and Zhang](https://doi.org/10.1080/00031305.2023.2257253)

## Lean 4 specification

Lean 4.19.0 typechecked the following definitions and proposition with the three listed mathlib imports. The proof above is analytic. In the specification, `H n y t` equals $\int_t^\infty S_y(s)\,ds$. On $[0,1]$, this follows by differentiating its finite sum and using its value zero at $1$. Thus `H n y t - H n y (t+1)` gives exactly the uniform-subtraction tail, including the endpoint case $y=n$.

```lean
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace OpenMath872
noncomputable section

def w (n j : ℕ) (t : ℝ) : ℝ :=
  (n.choose j : ℝ) * t ^ j * (1-t) ^ (n-j)
def F (n y : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (y+1), w n j t
def S (n y : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 1 else if 1 ≤ t then 0 else F n y t
def H (n y : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then (y+1 : ℝ)/(n+1 : ℝ)-t else if 1 ≤ t then 0 else
    (∑ j ∈ Finset.range (y+1), F (n+1) j t)/(n+1 : ℝ)
def U (n y : ℕ) (x : Bool) : ℝ :=
  sInf {t : ℝ | (if x then H n y t - H n y (t+1) else S n y t) ≤ 1/20}
def Coverage95 : Prop := ∀ (n : ℕ) (p q : ℝ), 0 < n →
  p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
    (∑ y ∈ Finset.range (n+1), w n y q *
      ((if U n y false < q-p then 1-p else 0) +
       (if U n y true < q-p then p else 0))) ≤ 1/20

end
end OpenMath872
#check OpenMath872.Coverage95
```
