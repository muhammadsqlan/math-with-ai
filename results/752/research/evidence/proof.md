SOLVED

For every fixed $0<a<2^{-10}$, both registered limits exist as finite real numbers and satisfy


$$
0<L_1(a)<L_3(a),\qquad
L_3(a)-L_1(a)\ \ge\ \frac19\log\!\left(\frac{2^{-10}}a\right)>0.
$$


Lean 4 verified the existence and strict ordering of the limits for the recursively defined sequence.

### Proof

Let $Z_1(a)=a$, let $Z_n(a)=\sum_{k=1}^{n-1}Z_k(a)^2Z_{n-k}(a)^2$ for $n\ge2$, and write $E_n(a)=-\log Z_n(a)/n^2$. Every $Z_n(a)$ is positive by induction. Put $t=\log(1/(2a))$.

For each power of two $s\ge1$, define $q_s(n)=3sn-2s^2$. The estimate that controls the recurrence at **fixed** $a$ is


$$
Z_n(a)\le 2^{-n}\exp\!\bigl(-tq_s(n)\bigr)
\qquad(n\ge1,\ s=1,2,4,\ldots).
\tag{1}
$$



We prove (1) by induction on $n$, simultaneously for all $s$. At $n=1$, the identity $1-q_s(1)=(s-1)(2s-1)\ge0$ gives the bound since $a=2^{-1}e^{-t}$.

For $n\ge2$, write $n=k+\ell$ with $k,\ell\ge1$. If $s\ge2$, take $u=s/2$. Then


$$
2\bigl(q_u(k)+q_u(\ell)\bigr)=q_s(n).
$$


If $s=1$, take $u=1$. The left side is then $6n-8\ge3n-2=q_1(n)$. In either case the induction hypothesis bounds $Z_k^2Z_\ell^2$ by $2^{-2n}e^{-tq_s(n)}$. There are $n-1\le2^n$ summands. This proves (1).

On the first subsequence, take $n=s=2^m$, so $q_s(n)=n^2$. On the second, take $n=3\cdot2^m$ and $s=2^{m+1}$, so $q_s(n)=10n^2/9$. Taking logarithms in (1) gives


$$
E_{2^m}(a)\ge t,\qquad E_{3\cdot2^m}(a)\ge \frac{10}{9}t .
$$



The central summand gives $Z_{2n}(a)\ge Z_n(a)^4$, hence $E_{2n}(a)\le E_n(a)$. Each subsequence therefore decreases to a finite real limit. In particular,


$$
t\le L_1(a)\le E_1(a)=\log(1/a),
\qquad L_3(a)\ge \frac{10}{9}t.
$$


Subtracting proves the displayed gap bound. Since $a<2^{-10}$, both $t$ and the gap bound are strictly positive. $\square$

### Prior work

Luck’s equations (47)–(56) identify the same affine expressions $q_s$ as the pieces of the lowest-degree profile of $Z_n$. Section 6.2 reports numerical iteration at fixed coupling. Estimate (1) controls the whole sum uniformly in $n$, which makes the strict separation rigorous for the stated interval of fixed couplings. I found no earlier proof of this two-subsequence statement in searches under Luck’s recurrence, its weak-coupling prediction, and the associated integer sequences. [Luck, §§6.1–6.2](https://arxiv.org/html/2403.00432v1#S6) · [Chang and Tsai, exact solution of the related minimum recurrence](https://doi.org/10.1016/S0020-0190(00)00076-4)

### Lean verification and handoff

`Luck752.registered` defines $Z$ by well-founded recursion and proves the following statement. The checker exited successfully and reported only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
theorem registered (a : ℝ) (ha : 0 < a) (hsmall : a < (1/2 : ℝ)^10) :
    ∃ L₁ L₃ : ℝ, Tendsto (fun m : ℕ => E (Z a) (2^m)) atTop (𝓝 L₁) ∧
      Tendsto (fun m : ℕ => E (Z a) (3*2^m)) atTop (𝓝 L₃) ∧
      0 < L₁ ∧ L₁ < L₃
```
