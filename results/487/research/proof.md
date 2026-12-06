# Proof and certificate

**Log-concavity fails for three generators in three variables.** Take the degree-41 monomials


$$
A=x^{25}y^8z^8,\qquad B=x^{31}y^5z^5,\qquad C=x^{12}y^{12}z^{17}.
$$


Let $h_d$ count the distinct degree-$d$ monomials dividing at least one of them. Then


$$
(h_{29},h_{30},h_{31})=(172,159,147),\qquad
159^2=25281<25284=172\cdot147.
$$


Lean 4.36.0 kernel-checked the three counts and the negation of the registered statement.

### Proof

For $d\in\{29,30,31\}$, the degree-$d$ divisors of $A$ or $B$ are exactly


$$
x^{d-u-v}y^uz^v,\qquad 0\le u,v\le8.
$$


Indeed, if $u+v\ge6$, the $x$-exponent is at most $31-6=25$, so the monomial divides $A$. If $u+v\le5$, then $u,v\le5$ and the monomial divides $B$. Conversely, both generators have $y$- and $z$-exponents at most eight. This gives **81 distinct divisors** in each degree.

A divisor common to $C$ and either of the first two generators has degree at most $12+8+8=28$. Thus the divisors of $C$ contribute separately. Removing $41-d$ units from its three exponents gives $\binom{41-d+2}{2}$ possibilities, since $41-d\le12$ and every exponent of $C$ is at least 12. These contributions are $91,78,66$, giving the asserted counts.

### The exact type threshold

The construction also gives **$t_0(3)=3$** in Zanello’s Question 9(3). For any integer $m\ge3$, take generators with exponent vectors


$$
(8m+1,3m-1,3m-1),\quad
(10m+1,2m-1,2m-1),\quad
(4m,4m,6m-1).
$$


Their common degree is $e=14m-1$. For $d=10m-1,10m,10m+1$, the first two generators again cover a square of exponent pairs, now $0\le u,v<3m$. Pairs with $u+v\ge2m$ give divisors of the first generator, and the others give divisors of the second. A divisor shared with the third generator has degree at most $4m+2(3m-1)=10m-2$. Hence


$$
h_d=9m^2+\binom{e-d+2}{2},
\qquad
h_{10m}^{\,2}-h_{10m-1}h_{10m+1}=m(2-m)<0.
$$



For any prescribed type $t\ge3$, choose $m$ with $9m^2\ge t-1$. Among the $9m^2$ degree-$e$ monomials $x^{e-u-v}y^uz^v$ with $0\le u,v<3m$, select $t-1$ distinct monomials including the first two generators. Adjoin the third generator. All $t$ are maximal because they are distinct and have equal degree. Every added divisor in the three relevant degrees is already in the square, so the same strict inequality holds. Types one and two always satisfy log-concavity in codimension three, giving the matching lower bound. [Zanello, Proposition 7 and Question 9(3)](https://arxiv.org/pdf/2210.09447#page=9) · [AlphaProof Nexus, Appendix B.4, type-two theorem](https://arxiv.org/html/2605.22763v2)

Boyle proved unimodality for type three. Zanello’s Lemma 3 gives the triangular-number-plus-constant calculation, and his Theorem 8 gives type-four counterexamples. The AlphaProof Nexus companion source gives a separate construction for every type at least five. [Boyle’s theorem](https://digitalcommons.sacredheart.edu/math_fac/48/) · [Zanello’s construction](https://arxiv.org/pdf/2210.09447#page=10) · [Companion proof, `exists_dip_sequence_r3`](https://raw.githubusercontent.com/google-deepmind/alphaproof-nexus-results/main/APNOutputs/AICollaborator/AlgebraicGeometry/hilbert_functions_7.lean)

### Portable Lean certificate

The certificate covers the degree-41 witness and the full registered refutation. The parameterized family and padding argument are proved above. The checker exited successfully and reported that `Chat487.refutation` depends on no axioms. Its only import is `Init`.

```lean
import Init

namespace Chat487

abbrev Mon := Nat × Nat × Nat

def deg (m : Mon) : Nat := m.1 + m.2.1 + m.2.2

def divides (u m : Mon) : Bool :=
  decide (u.1 ≤ m.1 ∧ u.2.1 ≤ m.2.1 ∧ u.2.2 ≤ m.2.2)

def H (a b c : Mon) (d : Nat) : Nat :=
  ((List.range (d + 1)).map fun y =>
    (List.range (d - y + 1)).countP fun z =>
      let u : Mon := (d - y - z, y, z)
      divides u a || divides u b || divides u c).sum

def Admissible (a b c : Mon) (e d : Nat) : Prop :=
  0 < e ∧ deg a = e ∧ deg b = e ∧ deg c = e ∧
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  0 < a.1 + b.1 + c.1 ∧
  0 < a.2.1 + b.2.1 + c.2.1 ∧
  0 < a.2.2 + b.2.2 + c.2.2 ∧ 0 < d ∧ d < e

def A : Mon := (25, 8, 8)
def B : Mon := (31, 5, 5)
def C : Mon := (12, 12, 17)

theorem valid : Admissible A B C 41 30 := by
  unfold Admissible
  decide

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem count29 : H A B C 29 = 172 := by decide
theorem count30 : H A B C 30 = 159 := by decide
theorem count31 : H A B C 31 = 147 := by decide

theorem gap : H A B C 30 ^ 2 < H A B C 29 * H A B C 31 := by
  rw [count29, count30, count31]
  decide

theorem refutation :
    ¬ (∀ (a b c : Mon) (e d : Nat), Admissible a b c e d →
        H a b c (d - 1) * H a b c (d + 1) ≤ H a b c d ^ 2) := by
  intro claim
  have h := claim A B C 41 30 valid
  rw [show (30 : Nat) - 1 = 29 by rfl, show (30 : Nat) + 1 = 31 by rfl,
      count29, count30, count31] at h
  exact (by decide : ¬ ((172 : Nat) * 147 ≤ 159 ^ 2)) h

#print axioms refutation
end Chat487
```
