SOLVED

For every integer $m\ge 2$, the sequence


$$
A_m(n)=\sum_{k=0}^{n}\binom{n+k}{k}^{m}
$$


is **strictly log-convex**. Thus $A_m(n)^2<A_m(n-1)A_m(n+1)$ for every $n\ge1$. This proves Sun’s scalar conjecture for every registered exponent $m\ge5$. [Sun’s conjecture under Zhou’s answer](https://mathoverflow.net/questions/479301/on-the-polynomials-sum-k-0n-binomnkkm-qk/513542#513542)

### Proof

Fix $m\ge2$. Write $B_n=\binom{2n}{n}$ and $S_n=A_m(n)/B_n^m$. Index the summands by their distance $j=n-k$ from the largest term. Then


$$
S_n=\sum_{j=0}^{n}b_{n,j}^{\,m},\qquad
b_{n,j}=\frac{\binom{2n-j}{n}}{B_n}
       =\prod_{i=0}^{j-1}\frac{n-i}{2n-i}.
$$


Take $b_{n,0}=1$ and $b_{n,j}=0$ for $j>n$. Each product factor is at most $1/2$, so $b_{n,j}\le 2^{-j}$.

For $n\ge2$ and $0\le i<n$, the increase in one factor is


$$
\frac{n-i}{2n-i}-\frac{n-1-i}{2n-2-i}
=\frac{i}{(2n-i)(2n-2-i)}
\le \frac{i}{n^2-1}.
$$


This comparison includes $j=n$, since the last factor in the product for $b_{n-1,n}$ is zero. Replacing the $j$ factors one at a time and bounding each of the other $j-1$ factors by $1/2$ gives


$$
0\le b_{n,j}-b_{n-1,j}
\le \frac{2^{-(j-1)}}{n^2-1}\sum_{i=0}^{j-1}i
=\frac{2^{-j}j(j-1)}{n^2-1}.
$$


The difference also vanishes at $j=0$. Using $x^m-y^m\le m x^{m-1}(x-y)$ for $0\le y\le x$, we obtain


$$
0\le S_n-S_{n-1}
\le \frac{m}{n^2-1}\sum_{j=0}^{n}j(j-1)2^{-mj}
\le \frac{8m}{27(n^2-1)}. \tag{1}
$$


The last constant follows from $2^{-m}\le1/4$ and $\sum_{j\ge0}j(j-1)x^j=2x^2/(1-x)^3$ at $x=1/4$.

The central binomial coefficients satisfy


$$
R_n:=\frac{B_{n-1}B_{n+1}}{B_n^2}
=1+\frac{1}{(n+1)(2n-1)}.
$$


For $n\ge2$, we have $S_{n-1}\ge1$ and
$\frac8{27}<\frac13\le\frac{n-1}{2n-1}$. Hence (1) and the binomial theorem give


$$
\frac{S_n}{S_{n-1}}
\le 1+\frac{8m}{27(n^2-1)}
<1+\frac{m}{(n+1)(2n-1)}
\le R_n^m.
$$


At $n=1$, the same strict comparison holds because


$$
\frac{S_1}{S_0}=1+2^{-m}<1+\frac m2\le (3/2)^m=R_1^m.
$$


Finally, (1) gives $S_{n+1}\ge S_n$ for every $n\ge1$. Therefore


$$
\frac{A_m(n-1)A_m(n+1)}{A_m(n)^2}
= R_n^m\,\frac{S_{n+1}/S_n}{S_n/S_{n-1}}>1.
$$


This proves the theorem.

### Prior work

Sun’s published Conjecture 1.1(i) asks for coefficientwise log-convexity. Zhou found a negative coefficient at $m=5,n=7$, after which Sun explicitly posed the scalar question at $q=1$. I also checked the power sums $f_{k,m}(N)$ of Dzhumadil’daev and Yeliussizov. In their notation, $A_m(n)=f_{n,m}(n+2)$ for $n\ge1$. Their Theorem 6 gives polynomial factorizations with $k$ fixed. I found no earlier proof of the inequality along this diagonal. [Sun, Conjecture 1.1(i)](https://arxiv.org/html/2505.02767v4#S1) · [Zhou’s counterexample and Sun’s follow-up](https://mathoverflow.net/questions/479301/on-the-polynomials-sum-k-0n-binomnkkm-qk/513542#513542) · [Dzhumadil’daev and Yeliussizov, Theorem 6](https://cs.uwaterloo.ca/journals/JIS/VOL16/Yeliussizov/dzhuma6.pdf)

### Lean 4 specification and verification

```lean
import Init

namespace Sun453

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def A (m n : Nat) : Nat :=
  ((List.range (n + 1)).map (fun k => (choose (n + k) k) ^ m)).sum

def Registered : Prop :=
  ∀ m n : Nat, 5 ≤ m → 1 ≤ n →
    A m n ^ 2 ≤ A m (n - 1) * A m (n + 1)

def Strengthened : Prop :=
  ∀ m n : Nat, 2 ≤ m → 1 ≤ n →
    A m n ^ 2 < A m (n - 1) * A m (n + 1)

theorem registered_of_strengthened (h : Strengthened) : Registered := by
  intro m n hm hn
  exact Nat.le_of_lt (h m n (Nat.le_trans (by decide : 2 ≤ 5) hm) hn)

end Sun453
```

Lean 4.36.0 accepted this specification using only `Init`. It also checked an integer recurrence identity for the $8/27$ estimate and the denominator comparison in the proof. **The full theorem has a written proof above and remains unformalized in Lean.** An independent exact-integer computation checked all 1,520 strict inequalities for $2\le m\le20$, $1\le n\le80$, and all 1,501 instances of (1) in that range.

I verified the numbered registry entry for chat 453. The results directory remained mounted read-only, so this reply is the portable report for `results/453.md`.
