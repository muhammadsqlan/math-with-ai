SOLVED

**Grau Ribas’s Conjecture 1 fails for a homogeneous binary Markov chain. The shortest strict failure has two trials remaining.** Take $n=3$, condition on $I_1=1$, and set


$$
a=P(1\mid 0)=\tfrac12,\qquad b=P(1\mid 1)=\tfrac14.
$$


The next two success probabilities are $1/4$ and $7/16$, so the conjecture prescribes passing. **Keeping wins with probability $9/16$, while passing wins with probability $7/16$.** The decision occurs with probability $1/2$ under the registered initial law. [Grau Ribas, Section 5, Conjecture 1](https://arxiv.org/html/1812.05381v3#S5)

### Proof and complete error region

With **one trial remaining** after a success, keeping wins with probability $b$ and passing wins with probability $1-b$. The rule passes exactly when $b<1/2$, so its action is always optimal, including at equality.

With **two trials remaining**, the future success probabilities conditional on the current success are $b$ and


$$
m=(1-b)a+b^2.
$$


Suppose the current player keeps. If the next observation is 0, that player must retain the turn and wins with probability $a$. If the next observation is 1, the player can choose the better of $b$ and $1-b$ for the final trial. Hence the current player’s keep value is


$$
K=(1-b)a+b\max\{b,1-b\}.
$$


Passing gives the opponent that same continuation value, so the current player’s pass value is $1-K$. Substitution gives the counterexample above and proves minimality.

For every $0<a,b<1$, the conjectured action at this shortest horizon is **strictly inferior if and only if**


$$
\boxed{\quad (1-b)a+b^2<\tfrac12
\quad\text{and}\quad
\bigl[b\ge\tfrac12\ \text{or}\ (1-b)(a+b)>\tfrac12\bigr].\quad}
$$



- If $b<1/2$, then $K=(1-b)(a+b)$ and $K-m=b(1-2b)>0$. When $m\ge1/2$, the rule keeps and is optimal. When $m<1/2$, it passes and errs strictly exactly when $K>1/2$.
- If $b\ge1/2$, the rule keeps and $K=m$. Passing is strictly better exactly when $m<1/2$. This includes the boundary $b=1/2$, where strict failure occurs exactly for $a<1/2$.

Grau Ribas proves the independent-trials rule in Theorem 2 and proposes the conditional-marginal extension in Conjecture 1. Hsiau and Yang solve the related problem in which a single observer chooses when to stop on the last Markov success. I found no prior counterexample or classification for the two-player rule in the literature searched. [Grau Ribas](https://doi.org/10.1007/s13235-019-00342-y) · [Hsiau and Yang](https://doi.org/10.1239/jap/1025131425)

### Lean verification and storage

Lean **4.36.0** checked the one-trial theorem, the full two-trial error criterion, and the rational counterexample from the recurrences below. The only import is `Std`. The proof above identifies the recurrence with optimal play in the stated game. The results directory remained mounted read-only, so I could not save `results/507.md`. This reply is the portable report.

<details>
<summary>Checked Lean 4 source</summary>

```lean
import Std

namespace Chat507
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLT R]

def mix (p x y : R) : R := (1-p)*x + p*y
def best (v : R) : R := if v < 1-v then 1-v else v

-- Index t means there are t+1 future trials. The two entries are
-- keep values after a current 0 and after a current 1, respectively.
def keep (a b : R) : Nat → R × R
  | 0 => (a,b)
  | t+1 =>
    let v := keep a b t
    (mix a v.1 (best v.2), mix b v.1 (best v.2))

-- Conditional success probability at lag t+1 after a current 1.
def marginal (a b : R) : Nat → R
  | 0 => b
  | t+1 => mix (marginal a b t) a b

def allLow (a b : R) : Nat → Prop
  | 0 => 2*b < 1
  | t+1 => allLow a b t ∧ 2*marginal a b (t+1) < 1

def strictError (a b : R) (t : Nat) : Prop :=
  let v := (keep a b t).2
  (allLow a b t ∧ 1-v < v) ∨ (¬allLow a b t ∧ v < 1-v)

theorem one_good (a b : R) : ¬strictError a b 0 := by
  simp [strictError, allLow, keep] <;> grind

theorem two_exact (a b : R) (hb : 0 < b) :
    strictError a b 1 ↔
      2*((1-b)*a+b*b) < 1 ∧
      (1 ≤ 2*b ∨ 1 < 2*((1-b)*(a+b))) := by
  by_cases h : b < 1-b
  · have hh : b*b < b*(1-b) := OrderedRing.mul_lt_mul_of_pos_left h hb
    simp [strictError, allLow, marginal, keep, mix, best, h] <;> grind
  · simp [strictError, allLow, marginal, keep, mix, best, h] <;> grind

theorem witness :
    let a : Rat := 1/2
    let b : Rat := 1/4
    marginal a b 0 = 1/4 ∧ marginal a b 1 = 7/16 ∧
    (keep a b 1).2 = 9/16 ∧ 1-(keep a b 1).2 = 7/16 := by
  have h : (1/4 : Rat) < 1-1/4 := by grind
  simp [marginal, keep, best, mix, h] <;> grind

theorem strict_failure : strictError (1/2 : Rat) (1/4) 1 := by
  apply (two_exact _ _ (by grind)).mpr
  grind

#print axioms one_good
#print axioms two_exact
#print axioms witness
#print axioms strict_failure

end Chat507
```

</details>
