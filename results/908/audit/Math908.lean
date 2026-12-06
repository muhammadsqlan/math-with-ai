/-
Open Math 908 — independent verification
30 November 2026. The Lean 4.19 source begins after this comment.


Result


For every fixed positive multiplicity m, the optimal expected score V(m,n) for yes/no guessing on a uniform word with m copies of each of n labels converges as n grows. Put N=mn. In the comparison game W(m,b), b labels independently place m ordered uniform marks each into b slots. A query earns one point if its label occupies that slot. Both optima maximize over adaptive policies. Conditioning on all private random coins shows that a deterministic policy attains each optimum.


With L_m = sup_{b≥1} W(m,b) and C_m = (4m³+3m²) exp(2m), the audited bounds are


    0 ≤ L_m − W(m,b) ≤ C_m/b,
    −C_m/n − C_m/(mn) ≤ V(m,n) − L_m ≤ C_m/(mn).


For m=2 one can take C=29 exp(4). The registered two-copy value satisfies 2.99105007 ≤ L_2 ≤ 2(e−1). Its effective rational series, and that for every fixed positive m, is


    L_m = 1 + Σ_{k≥0} (W(m,2^(k+1)) − W(m,2^k)).


The terms are nonnegative. Stopping at W(m,2^K) leaves error at most C_m/2^K. This computes the limit to arbitrary prescribed accuracy. Replacing exp(2m) by the rational upper bound 9^m allows the truncation index to be selected with integer arithmetic. The coarse upper bound makes the series expensive as a numerical procedure. The gap from Luo's disclosed-schedule optimum converges to m(e−1)−L_m. Its strict positivity for a given m>1 is a separate question.


Why thinning preserves the relevant coefficients


Fix the complete hypothetical set I of successful turns. At turn t feed the policy I strictly before t, producing a fixed guess g_t(I). The actual transcript equals I exactly when all the prescribed equalities hold on I and fail on its complement. Inclusion–exclusion yields a term for every I⊆J, with coefficient |I|(−1)^(|J|−|I|). Freezing the path matters even on J outside I. Only the equalities on J are imposed there.


Let q=|J| and d_i count occurrences of label i among those q fixed guesses. Distinguish the copies in a shuffled deck. Every word has (m!)^n lifts. The q positions contain a uniform ordered injection of physical cards, so the deck probability is P=Π_i(m)_(d_i)/(N)_q, where (a)_q is the falling factorial. If some d_i>m both conjunctions are impossible.


For b≤N choose a uniform b-subset R independently of all marks. Feed a miss off R and query in increasing rank order on R. One may first give every virtual label an independent mark array. On the selected turns a fresh virtual label is assigned the next unused physical label. Conditional on any realized path, a never-used label has its original independent array. This implements the same law using at most b physical labels, including when n>b. Unselected guesses consume no labels. Alternatively, for fixed I and R the labels requested on R are a deterministic finite list, which avoids any independence claim conditional on the actual successes.


A conjunction survives only for J⊆R. If q≤b, the fraction of such selections is choose(N−q,b−q)/choose(N,b)=(b)_q/(N)_q. For q>b it is zero. For each label let H(d) be the probability that its m marks hit all d distinct prescribed slots. The exact probability in the thinned word is (b)_q/(N)_q times Π_i H(d_i). For feasible q,d this is ρP, where


    ρ = ((b)_q/b^q) Π_i [ b^(d_i) H(d_i)/(m)_(d_i) ].


This computation uses the distinct ranks of the required turns given R. All mark arrays are independent across labels. For d=0 the bracket is 1. For d≥1, H(d) is also b^(−m) Σ_{j=0}^d (−1)^j choose(d,j)(b−j)^m. The injection union bound gives H(d)≤(m)_d/b^d. Requiring exactly one assigned mark in each of the d slots and the other m−d marks to avoid those slots gives the disjoint lower count (m)_d b^(−d)(1−d/b)^(m−d). Use 0^0=1. Bernoulli's inequality bounds the single-label ratio loss by d(m−d)/b. Summing product losses gives 0≤1−ρ≤[q(q−1)/2+mq]/b. For q>b this upper bound is at least one. At m=2 the bracket is 1−1/(2b) for d=1 and 1 for d=2. Thus the sharper loss is ≤q²/(2b).


Since P≤m^q/(N)_q, summing over J of size q cancels the falling denominator up to 1/q!. The absolute weights for a fixed nonempty J sum to q 2^(q−1). The uniform total expected-score error is therefore at most


    [1/b] Σ_{q≥1} [q(2m)^q/(2q!)] [q(q−1)/2 + mq].


For λ=2m the exponential moments of q² and q³−q² are (λ²+λ)e^λ and (λ³+2λ²)e^λ. Substitution gives the stated C_m. At m=2 the sharpened expression is Σ q³4^q/(4q!) =29e^4. The general expression specializes to 44e^4 and stays valid.


Reverse comparison and the limit


For b=N all turns are selected. The pointwise policy comparison applies to policies using the n deck labels. Given d≤n dividing N, embed d labels among those n. Divide the N slots into d consecutive equal blocks and repeat a coarse guess for its whole block. Send the OR of the answers to the coarse policy. The image of the fine successful slots under the block map is exactly the set of coarse successes. Each coordinate independently chooses a uniform block. Consequently W(m,d)−C_m/N ≤ V(m,n). The forward simulation gives V(m,n) ≤ W(m,b)+C_m/b, also when b>n.


Fix b,d and take n through large multiples of d. The two inequalities give W(m,d) ≤ W(m,b)+C_m/b. Taking b=1 bounds the supremum. Taking the supremum over d yields the slot bounds above. Then d=n in the reverse inequality and b=mn in the forward inequality give both bounds on V. Grouping pairs in the slot experiment gives W(m,2b)≥W(m,b), and W(m,1)=1 for m>0.


Rational computation and checks


For one label with s earlier queries and c positive answers, put r=b−s. Exactly
    D(r,c)=Σ_{j=0}^c (−1)^j choose(c,j)(r+c−j)^m
ordered placements are compatible. The c positive slots must all be occupied and the r unqueried slots are unrestricted. On a reachable state before the current turn D(r,c)>0 and r≥1. The next query hits with probability D(r−1,c+1)/D(r,c). The product posterior holds conditional on a fixed transcript. Finite Bellman maximization over labels thus computes W(m,b) with rationals for all m. At m=2 the success probabilities at c=0,1,2 reduce to (2r−1)/r², 2/(2r+1), 0. Enumeration of all full mark arrays with a separate optimal decision-tree calculation reproduced W(2,1)=1, W(2,2)=25/16, W(2,3)=1376/729, W(2,4)=136305/65536, W(3,2)=113/64 and W(3,3)=44254/19683.


The numerical lower certificate uses a fresh label until the first hit. If that hit comes on query j of this label, exactly c=2(b−j)+1 ordered placements permit it. A second hit at any one particular subsequent slot has two compatible placements. With i=t−j slots left, compare restarting for H_i with waiting until a second hit for (2/c)Σ_{u<i}(1+H_u). Previously elapsed slots remain among the possible first-mark locations for a fresh label and are accounted for by the full denominator b². The zero-payoff no-hit branch is automatic. At scale M=10^8, set a_0=0 and P_i=Σ_{u<i}(M+a_u). For t=1,…,b set


    a_t=floor((Σ_{i=0}^{t−1} [(2(b−t+i)+1)M + max((2(b−t+i)+1)a_i,2P_i)]) / b²).


All coefficients are nonnegative, so a_t/M≤H_t by induction. Independent integer replay gave a_4096=299105007. The lower endpoint uses a feasible policy. For m=1 Luo records the classical exact value Σ_{k=1}^n 1/k!, hence L_1=e−1.


As a separate test, direct shuffled-word enumeration and legal lazy-renaming simulations agreed exactly with the signed expansion for six adaptive examples. For (m,n,b)=(2,3,2) the deck mean was 161/90 and the simulator mean 119/80. This case uses more virtual labels than physical labels. For (3,2,2) they were 7/2 and 211/120. The one-label occupancy formula and both bounds passed direct enumeration of all 100 triples 1≤m,b≤5 and 0≤d≤b.


Priority screen


Luo's arXiv submission history listed only v1, 14 September 2026. The author's Zenodo deposit was also marked v1, 15 September. Theorem 1.2 gives V(m,n) ≤ m Σ_{k=1}^n 1/k!, and Appendix A already contains finite-history inclusion–exclusion counts. Section 5.1 asks for convergence and the fixed-m value, emphasizing two copies.
https://arxiv.org/abs/2609.25062
https://arxiv.org/html/2609.25062v1#S5.SS1
https://arxiv.org/html/2609.25062v1#A1
https://zenodo.org/records/22762230


Diaconis and Graham's single-copy optimum is classical. Chung, Diaconis, Graham and Mallows and the Diaconis–Graham–Holmes survey develop restricted-permutation/permanent methods. Finite counting of frozen guesses has substantial prior art. Diaconis, Graham, He and Spiro prove boundedness for fixed multiplicity and a large-m estimate. Nie proves the explicit upper bound m+500√m when n≥1200√m. Together with convergence this gives m(e−1)−L_m>0 whenever m>(500/(e−2))². It does not decide strictness at m=2.
https://statistics.stanford.edu/technical-reports/analysis-sequential-experiments-feedback-subjects
https://statistics.stanford.edu/technical-reports/permanents-complements-direct-sum-identity-matrices
https://statistics.stanford.edu/technical-reports/statistical-problems-involving-permutations-restricted-positions
https://arxiv.org/abs/2010.05059
https://arxiv.org/abs/2212.08113


Diaconis, Graham and Spiro's v2 of July 2021 and published 2022 article give a strategy lower bound. The proof of Theorem 2 gives liminf V(2,n)≥2.9143. Clifton, Deb, Huang, Spiro and Yoo compute a limit for each m for an increasing-label policy. At m=2 it is e(cos 1+sin 1)−1. Their limit is a different optimization target.
https://arxiv.org/abs/2012.04019
https://doi.org/10.1080/00029890.2022.2069986
https://arxiv.org/html/2110.10315v1#S1.SS1


October's arXiv:2610.17479 reveals the discarded card on every turn. November's arXiv:2611.04339 studies an initially ordered, riffle-shuffled deck with no feedback. Neither supplies these fixed-m partial-feedback optima. Targeted searches of arXiv, Zenodo, the trureturing research index, the Demonstrandum results catalog and indexed Hexagon records surfaced no previous equivalent for m≥2. The Hexagon query API and an exhaustive citation graph could not be verified. Negative search results cannot establish priority.
https://arxiv.org/abs/2610.17479
https://arxiv.org/abs/2611.04339
https://www.trureturing.org/research
https://github.com/demonstrandum-research/artifacts/blob/main/RESULTS.md
https://hexagonmath.org/search


Formal status and replay


The source defines a policy as a function of the previous correctness bits at the current time. Word is the finite type of words having exactly the prescribed multiplicities. Marks is the full finite array of labeled uniform marks. V and W are exact rational maxima of uniform averages for these spaces.


Lean proves the following unconditional statements.


• totalIE gives the signed score identity for each policy and every finite population of worlds. The extra set K is J minus I.
• deck_probability gives the exact joint deck probability for every I,J and deterministic policy. The proof double-counts injections of J into the positions of an actual word and extends each such injection to a permutation of positions.
• selected_supersets counts selections R containing J. thin_support and thin_count prove the support restriction and the independent label factors for fixed R. occupied_count gives the exact single-label occupancy sum over subsets of prescribed slots. absolute_weights counts the sum of the absolute multiplicities over paths I for fixed J.
• group_transcript, group_score_le and grouped_marks give the adaptive blockwise OR and fine score domination. equal_block_fibers gives the multiplicity of each coarse coordinate array under an equal-fiber map. one_slot proves W(m,1)=1 for every m>0.


There are explicit hypotheses in the analytic theorems. Transfers.upper and Transfers.lower are precisely the two finite game-value comparisons proved in writing above. Given these inputs, Lean proves the supremum description, slot and deck error bounds, and convergence of the two actual sequences. The HasSum theorem additionally takes W(m,b)≤W(m,2b) from the written block argument. It proves the series for the actual values with these hypotheses.


The remaining written steps are the legality and distribution of lazy online renaming, identifying distinct ranks in the conditional product, the occupancy union and disjoint lower bounds, multiplication of these bounds, summing the signed absolute error over all q and evaluating its exponential moments. Embedding the d coarse labels into the n-label alphabet, instantiating equal consecutive blocks, averaging the proved pathwise comparison, and taking finite maxima complete the reverse comparison and dyadic monotonicity. The posterior Bellman and restricted-policy recurrences, their connection to the two-copy numerical certificate, and the external upper bound also remain written inputs.


Replay used Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Save the plain-text export as Guess908.txt. Google Docs adds a UTF-8 byte-order mark. In the mathlib checkout the following commands produce the UTF-8 Lean source and check it.


python3 -c 'from pathlib import Path as P; P("Guess908.lean").write_text(P("Guess908.txt").read_text(encoding="utf-8-sig"), encoding="utf-8")'
lake env lean Guess908.lean


The #print axioms commands report only propext, Classical.choice and Quot.sound. The #eval at the end evaluates the actual two-slot, two-copy optimum to 25/16.


Independent integer replay of the lower endpoint, Python 3


def two_copy_lower(b, scale):
    scores = [0]
    prefixes = [0]
    for t in range(1, b + 1):
        prefixes.append(prefixes[-1] + scale + scores[-1])
        total = 0
        for i in range(t):
            c = 2 * (b - t + i) + 1
            total += c * scale + max(c * scores[i], 2 * prefixes[i])
        scores.append(total // (b * b))
    return scores[b]


assert two_copy_lower(4096, 10**8) == 299105007
-/


import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace Guess908
open Finset
variable {N a : ℕ}


abbrev Policy (N a : ℕ) := (t : Fin N) → (Fin t.val → Bool) → Fin a
abbrev Oracle (N a : ℕ) := Fin N → Fin a → Bool
def prior (t : Fin N) (j : Fin t.val) : Fin N := ⟨j.val, lt_trans j.isLt t.isLt⟩


def bit (P : Policy N a) (o : Oracle N a) (t : Fin N) : Bool :=
  o t (P t (fun j => bit P o (prior t j)))
termination_by t.val
decreasing_by exact j.isLt


def transcript (P : Policy N a) (o : Oracle N a) : Finset (Fin N) :=
  univ.filter fun t => bit P o t = true


def frozen (P : Policy N a) (I : Finset (Fin N)) (t : Fin N) : Fin a :=
  P t (fun j => decide (prior t j ∈ I))


theorem bit_on_path (P : Policy N a) (o : Oracle N a) (I : Finset (Fin N))
    (h : ∀ t, o t (frozen P I t) = decide (t ∈ I)) (t : Fin N) :
    bit P o t = decide (t ∈ I) := by
  rw [bit]
  calc
    _ = o t (frozen P I t) := congrArg (fun hist => o t (P t hist))
      (funext fun j => bit_on_path P o I h (prior t j))
    _ = _ := h t
termination_by t.val
decreasing_by exact j.isLt


theorem path_iff (P : Policy N a) (o : Oracle N a) (I : Finset (Fin N)) :
    transcript P o = I ↔ ∀ t, o t (frozen P I t) = decide (t ∈ I) := by
  constructor
  · rintro rfl t
    have hf : frozen P (transcript P o) t = P t (fun j => bit P o (prior t j)) := by
      unfold frozen
      congr 1
      funext j
      simp [transcript]
    rw [hf, ← bit.eq_1 P o t]
    simp [transcript]
  · intro h
    ext t
    simp [transcript, bit_on_path P o I h t]


abbrev Word (m n : ℕ) := {w : Fin (m*n) → Fin n //
  ∀ i, (univ.filter (fun t => w t = i)).card = m}
abbrev Marks (m b : ℕ) := Fin b → Fin m → Fin b
def cardOracle {m n} (w : Word m n) : Oracle (m*n) n :=
  fun t i => decide (w.val t = i)
def markOracle {m b} (w : Marks m b) : Oracle b b :=
  fun t i => decide (∃ k, w i k = t)


def optimum {Ω : Type} [Fintype Ω] (obs : Ω → Oracle N a) : ℚ :=
  ((univ : Finset (Policy N a)).sup (fun P => ∑ w, (transcript P (obs w)).card) : ℕ) /
    (Fintype.card Ω : ℚ)
def V (m n : ℕ) : ℚ := optimum (@cardOracle m n)
def W (m b : ℕ) : ℚ := optimum (@markOracle m b)


def fixedHits (P : Policy N a) (o : Oracle N a) (I : Finset (Fin N)) :
    Finset (Fin N) := univ.filter fun t => o t (frozen P I t) = true


theorem replay (P : Policy N a) (o : Oracle N a) (I : Finset (Fin N)) :
    transcript P o = I ↔ fixedHits P o I = I := by
  rw [path_iff]
  constructor
  · intro h
    ext t
    simp [fixedHits, h t]
  · intro h t
    have ht := Finset.ext_iff.mp h t
    simp only [fixedHits, mem_filter, mem_univ, true_and] at ht
    by_cases e : t ∈ I <;> simp [e] at ht ⊢ <;> exact ht


theorem signedIndicator {α : Type} [Fintype α] [DecidableEq α] (I H : Finset α) :
    (if H = I then 1 else 0 : ℤ) =
      ∑ K ∈ (univ \ I).powerset,
        if I ∪ K ⊆ H then (-1 : ℤ)^K.card else 0 := by
  by_cases h : I ⊆ H
  · have hf : ((univ \ I).powerset.filter (fun K => K ⊆ H)) = (H \ I).powerset := by
      ext K
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hs,hh⟩ j hj
        exact mem_sdiff.mpr ⟨hh hj, (mem_sdiff.mp (hs hj)).2⟩
      · intro hs
        exact ⟨fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hs hj)).2⟩,
               fun j hj => (mem_sdiff.mp (hs hj)).1⟩
    simp only [union_subset_iff, h, true_and]
    rw [← sum_filter, hf, sum_powerset_neg_one_pow_card]
    have he : H \ I = ∅ ↔ H = I :=
      ⟨fun hh => le_antisymm (sdiff_eq_empty_iff_subset.mp hh) h,
       fun hh => by simp [hh]⟩
    simp [he]
  · have ne : H ≠ I := fun e => h (e ▸ Subset.rfl)
    simp [ne, union_subset_iff, h]


theorem eventIE (P : Policy N a) (o : Oracle N a) (I : Finset (Fin N)) :
    (if transcript P o = I then 1 else 0 : ℤ) =
      ∑ K ∈ (univ \ I).powerset,
        if I ∪ K ⊆ fixedHits P o I then (-1 : ℤ)^K.card else 0 := by
  simp only [replay P o I]
  exact signedIndicator I (fixedHits P o I)


theorem scoreIE (P : Policy N a) (o : Oracle N a) :
    ((transcript P o).card : ℤ) =
      ∑ I : Finset (Fin N), ∑ K ∈ (univ \ I).powerset,
        (I.card : ℤ) * (if I ∪ K ⊆ fixedHits P o I then (-1 : ℤ)^K.card else 0) := by
  calc
    _ = ∑ I : Finset (Fin N), (I.card : ℤ) * (if transcript P o = I then 1 else 0) := by
      simp [mul_ite]
    _ = _ := by simp_rw [eventIE, Finset.mul_sum]


theorem totalIE {Ω : Type} [Fintype Ω] (P : Policy N a) (obs : Ω → Oracle N a) :
    (∑ w, ((transcript P (obs w)).card : ℤ)) =
      ∑ I : Finset (Fin N), ∑ K ∈ (univ \ I).powerset,
        (I.card : ℤ) * (-1 : ℤ)^K.card *
        ((univ.filter (fun w => I ∪ K ⊆ fixedHits P (obs w) I)).card : ℤ) := by
  simp_rw [scoreIE]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_comm]
  apply sum_congr rfl
  intro K _
  rw [← sum_boole (fun w => I ∪ K ⊆ fixedHits P (obs w) I) univ, Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  split <;> simp_all


def groupOracle {d : ℕ} (B : Fin N → Fin d) (o : Oracle N a) : Oracle d a :=
  fun j i => decide (∃ t, B t = j ∧ o t i = true)


def groupPolicy {d : ℕ} (B : Fin N → Fin d) (P : Policy d a) : Policy N a :=
  fun t hist => P (B t) fun j => decide
    (∃ s : Fin t.val, B (prior t s) = prior (B t) j ∧ hist s = true)


theorem frozen_group {d : ℕ} (B : Fin N → Fin d) (hm : Monotone B)
    (P : Policy d a) (S : Finset (Fin N)) (t : Fin N) :
    frozen (groupPolicy B P) S t = frozen P (S.image B) (B t) := by
  apply congrArg (P (B t))
  funext j
  apply decide_eq_decide.mpr
  simp only [decide_eq_true_eq, mem_image]
  constructor
  · rintro ⟨s, hs, hi⟩
    exact ⟨prior t s, hi, hs⟩
  · rintro ⟨s, hi, hs⟩
    have hst : s < t := by
      apply lt_of_not_ge
      intro h
      have hn := hm h
      rw [hs] at hn
      exact (not_le_of_gt (show prior (B t) j < B t from j.isLt)) hn
    exact ⟨⟨s.val, hst⟩, hs, hi⟩


theorem group_transcript {d : ℕ} (B : Fin N → Fin d) (hm : Monotone B)
    (P : Policy d a) (o : Oracle N a) :
    transcript P (groupOracle B o) = (transcript (groupPolicy B P) o).image B := by
  let S := transcript (groupPolicy B P) o
  have hx := (path_iff (groupPolicy B P) o S).mp rfl
  apply (path_iff P (groupOracle B o) (S.image B)).mpr
  intro j
  apply decide_eq_decide.mpr
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, yes⟩
    refine ⟨t, ?_, ht⟩
    have h := hx t
    rw [frozen_group B hm, ht, yes] at h
    simpa using h.symm
  · rintro ⟨t, yes, ht⟩
    refine ⟨t, ht, ?_⟩
    have h := hx t
    rw [frozen_group B hm, ht] at h
    simpa [yes] using h


theorem group_score_le {d : ℕ} (B : Fin N → Fin d) (hm : Monotone B)
    (P : Policy d a) (o : Oracle N a) :
    (transcript P (groupOracle B o)).card ≤ (transcript (groupPolicy B P) o).card := by
  rw [group_transcript B hm]
  exact card_image_le


def placed {m n b : ℕ} (w : Fin n → Fin m → Fin b) : Oracle b n :=
  fun t i => decide (∃ k, w i k = t)
theorem grouped_marks {m n d : ℕ} (B : Fin N → Fin d) (w : Fin n → Fin m → Fin N) :
    groupOracle B (placed w) = placed (fun i k => B (w i k)) := by
  funext j i
  apply decide_eq_decide.mpr
  simp only [placed, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, k, hk⟩
    exact ⟨k, hk ▸ ht⟩
  · rintro ⟨k, hk⟩
    exact ⟨w i k, hk, k, rfl⟩


theorem count_separate {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (p : ι → β → Prop) [∀ i, DecidablePred (p i)] :
    Fintype.card {w : ι → β // ∀ i, p i (w i)} =
      ∏ i, Fintype.card {v : β // p i v} := by
  let e : {w : ι → β // ∀ i, p i (w i)} ≃ ((i : ι) → {v : β // p i v}) :=
    { toFun := fun w i => ⟨w.val i, w.property i⟩
      invFun := fun w => ⟨fun i => (w i).val, fun i => (w i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]


theorem equal_block_fibers {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq β] (B : α → β) (k : ℕ) (hk : ∀ j, Fintype.card {t // B t = j} = k)
    (y : ι → β) :
    Fintype.card {w : ι → α // ∀ i, B (w i) = y i} = k^(Fintype.card ι) := by
  rw [count_separate (fun i t => B t = y i)]
  simp [hk]


def thin {m b : ℕ} (R : Finset (Fin N)) (rank : (t : Fin N) → t ∈ R → Fin b)
    (w : Fin a → Fin m → Fin b) : Oracle N a :=
  fun t i => if ht : t ∈ R then decide (∃ k, w i k = rank t ht) else false


theorem thin_support {m b : ℕ} (R I : Finset (Fin N))
    (rank : (t : Fin N) → t ∈ R → Fin b) (P : Policy N a) (w : Fin a → Fin m → Fin b) :
    fixedHits P (thin R rank w) I ⊆ R := by
  intro t ht
  by_contra h
  simp [fixedHits, thin, h] at ht


theorem thin_condition {m b : ℕ} (R I J : Finset (Fin N)) (hJ : J ⊆ R)
    (rank : (t : Fin N) → t ∈ R → Fin b) (P : Policy N a) (w : Fin a → Fin m → Fin b) :
    J ⊆ fixedHits P (thin R rank w) I ↔ ∀ i t (ht : t ∈ J), frozen P I t = i →
        ∃ k, w i k = rank t (hJ ht) := by
  constructor
  · intro h i t ht hi
    have hh := h ht
    simpa [fixedHits, thin, hJ ht, hi] using hh
  · intro h t ht
    simpa [fixedHits, thin, hJ ht] using h (frozen P I t) t ht rfl


theorem thin_count {m b : ℕ} (R I J : Finset (Fin N)) (hJ : J ⊆ R)
    (rank : (t : Fin N) → t ∈ R → Fin b) (P : Policy N a) :
    Fintype.card {w : Fin a → Fin m → Fin b // J ⊆ fixedHits P (thin R rank w) I} =
      ∏ i : Fin a, Fintype.card {v : Fin m → Fin b // ∀ t (ht : t ∈ J),
        frozen P I t = i → ∃ k, v k = rank t (hJ ht)} := by
  let p := fun (i : Fin a) (v : Fin m → Fin b) =>
    ∀ t (ht : t ∈ J), frozen P I t = i → ∃ k, v k = rank t (hJ ht)
  let e : {w : Fin a → Fin m → Fin b // J ⊆ fixedHits P (thin R rank w) I} ≃
      ((i : Fin a) → {v : Fin m → Fin b // p i v}) :=
    { toFun := fun w i => ⟨w.val i, ((thin_condition R I J hJ rank P w.val).mp w.property) i⟩
      invFun := fun f => ⟨fun i => (f i).val,
        (thin_condition R I J hJ rank P _).mpr (fun i => (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]


theorem one_slot (m : ℕ) (hm : 0 < m) : W m 1 = 1 := by
  have allhit (P : Policy 1 1) (w : Marks m 1) :
      transcript P (markOracle w) = univ := by
    ext t
    simp only [transcript, mem_filter, mem_univ, true_and, iff_true]
    rw [bit]
    apply decide_eq_true
    exact ⟨⟨0,hm⟩, Subsingleton.elim _ _⟩
  simp [W, optimum, allhit]


theorem selected_supersets (J : Finset (Fin N)) (b : ℕ) (hq : J.card ≤ b) :
    (((univ : Finset (Fin N)).powersetCard b).filter (fun R => J ⊆ R)).card =
      (N - J.card).choose (b - J.card) := by
  calc
    _ = ((univ \ J).powersetCard (b - J.card)).card := by
      apply card_bij' (fun R _ => R \ J) (fun T _ => T ∪ J)
      · intro R hR
        obtain ⟨hs, hj⟩ : R.card = b ∧ J ⊆ R := by simpa [mem_powersetCard] using hR
        exact mem_powersetCard.mpr ⟨fun t ht =>
          mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ht).2⟩, by rw [card_sdiff hj, hs]⟩
      · intro T hT
        obtain ⟨ht, hs⟩ := mem_powersetCard.mp hT
        have hd : Disjoint T J := disjoint_left.mpr fun _ h hj => (mem_sdiff.mp (ht h)).2 hj
        have hu : (T ∪ J).card = b := by rw [card_union_of_disjoint hd, hs, Nat.sub_add_cancel hq]
        simp [mem_powersetCard, hu]
      · intro R hR
        exact sdiff_union_of_subset (mem_filter.mp hR).2
      · intro T hT
        obtain ⟨ht, _⟩ := mem_powersetCard.mp hT
        ext v
        by_cases h : v ∈ J
        · have hn : v ∉ T := fun hh => (mem_sdiff.mp (ht hh)).2 h
          simp [h, hn]
        · simp [h]
    _ = _ := by rw [card_powersetCard, card_sdiff (subset_univ _), card_univ, Fintype.card_fin]


theorem absolute_weights {α : Type} [DecidableEq α] (J : Finset α) :
    2 * (∑ I ∈ J.powerset, I.card) = J.card * 2^J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hs : (∑ I ∈ J.powerset, (insert a I).card) =
        (∑ I ∈ J.powerset, I.card) + 2^J.card := by
      calc
        _ = ∑ I ∈ J.powerset, (I.card + 1) := by
          apply sum_congr rfl
          intro I hI
          exact card_insert_of_not_mem (fun ht => ha ((mem_powerset.mp hI) ht))
        _ = _ := by simp [sum_add_distrib]
    rw [sum_powerset_insert ha, card_insert_of_not_mem ha, hs, pow_succ]
    nlinarith only [ih]


theorem fiber_embeddings {ι β γ : Type} [Fintype ι] [Fintype β] [Fintype γ]
    [DecidableEq ι] [DecidableEq β] [DecidableEq γ] (g : ι → γ) (w : β → γ) :
    Fintype.card {e : ι ↪ β // ∀ j, w (e j) = g j} =
      ∏ i : γ, (Fintype.card {t // w t = i}).descFactorial (Fintype.card {j // g j = i}) := by
  let A := (i : γ) → ({j // g j = i} ↪ {t // w t = i})
  let join (f : A) (j : ι) := (f (g j) ⟨j,rfl⟩).val
  have at_label (f : A) {i : γ} {j : ι} (hj : g j = i) :
      join f j = (f i ⟨j,hj⟩).val := by subst i; rfl
  have lab (f : A) (j : ι) : w (join f j) = g j := (f (g j) ⟨j,rfl⟩).property
  have inj (f : A) : Function.Injective (join f) := by
    intro x y h
    have hh : g x = g y := (lab f x).symm.trans ((congrArg w h).trans (lab f y))
    exact congrArg Subtype.val ((f (g y)).injective (Subtype.ext ((at_label f hh).symm.trans h)))
  let e : {e : ι ↪ β // ∀ j, w (e j) = g j} ≃ A :=
    { toFun := fun u i => {
        toFun := fun j => ⟨u.val j.val,(u.property j.val).trans j.property⟩
        inj' := fun j k h => Subtype.ext (u.val.injective (congrArg Subtype.val h)) }
      invFun := fun f => ⟨⟨join f, inj f⟩, lab f⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext i
        apply Function.Embedding.ext
        intro j
        exact Subtype.ext (at_label f j.property) }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_embedding_eq]


theorem word_injections {m n : ℕ} (w : Word m n) (J : Finset (Fin (m*n)))
    (g : J → Fin n) :
    Fintype.card {e : J ↪ Fin (m*n) // ∀ j, w.val (e j) = g j} =
      ∏ i : Fin n, m.descFactorial (Fintype.card {j // g j = i}) := by
  have hw (i : Fin n) : Fintype.card {t // w.val t = i} = m :=
    (Fintype.card_subtype _).trans (w.property i)
  simpa only [hw] using fiber_embeddings g w.val


theorem extend_positions {k : ℕ} (J : Finset (Fin k)) (e : J ↪ Fin k) :
    ∃ σ : Equiv.Perm (Fin k), ∀ j : J, σ j.val = e j := by
  let f (t : Fin k) := if ht : t ∈ J then e ⟨t,ht⟩ else t
  have hi : Set.InjOn f (↑J) := by
    intro x hx y hy h
    change x ∈ J at hx
    change y ∈ J at hy
    unfold f at h
    rw [dif_pos hx, dif_pos hy] at h
    have hxy : e ⟨x,hx⟩ = e ⟨y,hy⟩ := h
    exact congrArg Subtype.val (e.injective hxy)
  obtain ⟨τ,hτ⟩ := exists_equiv_extend_of_card_eq
    (t := (univ : Finset (Fin k))) (by simp) (s := J) (f := f) (subset_univ _) hi
  let U : (univ : Finset (Fin k)) ≃ Fin k :=
    ⟨Subtype.val, fun t => ⟨t, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨τ.trans U, fun j => ?_⟩
  simpa [U, f, j.property] using hτ j.val j.property


def permWord {m n : ℕ} (σ : Equiv.Perm (Fin (m*n))) (w : Word m n) : Word m n :=
  ⟨fun t => w.val (σ t), by
    intro i
    have he := Fintype.card_congr
      (σ.subtypeEquiv (p := fun t => w.val (σ t) = i)
        (q := fun t => w.val t = i) (fun _ => Iff.rfl))
    simp only [Fintype.card_subtype] at he
    exact he.trans (w.property i)⟩


def word_perm_equiv {m n : ℕ} (σ : Equiv.Perm (Fin (m*n))) : Word m n ≃ Word m n :=
  { toFun := permWord σ
    invFun := permWord σ.symm
    left_inv := by intro w; apply Subtype.ext; funext t; simp [permWord]
    right_inv := by intro w; apply Subtype.ext; funext t; simp [permWord] }


theorem identical_emb_counts {m n : ℕ} (J : Finset (Fin (m*n))) (g : J → Fin n)
    (e : J ↪ Fin (m*n)) :
    Fintype.card {w : Word m n // ∀ j, w.val (e j) = g j} =
    Fintype.card {w : Word m n // ∀ j : J, w.val j.val = g j} := by
  obtain ⟨σ,hs⟩ := extend_positions J e
  apply Fintype.card_congr ((word_perm_equiv σ).subtypeEquiv _)
  intro w
  change (∀ j, w.val (e j) = g j) ↔ ∀ j : J, w.val (σ j.val) = g j
  simp only [hs]


theorem deck_coefficient {m n : ℕ} (P : Policy (m*n) n) (I J : Finset (Fin (m*n))) :
    ((univ.filter fun w : Word m n => J ⊆ fixedHits P (cardOracle w) I).card) *
       (m*n).descFactorial J.card =
    Fintype.card (Word m n) * ∏ i : Fin n,
       m.descFactorial (Fintype.card {j : J // frozen P I j.val = i}) := by
  let g := fun j : J => frozen P I j.val
  have fixed (w : Word m n) : J ⊆ fixedHits P (cardOracle w) I ↔
      ∀ j : J, w.val j.val = g j := by
    constructor
    · intro h j
      simpa [g, fixedHits, cardOracle] using h j.property
    · intro h t ht
      simpa [g, fixedHits, cardOracle] using h ⟨t,ht⟩
  have col (e : J ↪ Fin (m*n)) :
      (∑ w : Word m n, if ∀ j, w.val (e j) = g j then 1 else 0 : ℕ) =
        (univ.filter fun w : Word m n => J ⊆ fixedHits P (cardOracle w) I).card := by
    rw [sum_boole]
    have ht := identical_emb_counts J g e
    simp only [Fintype.card_subtype] at ht
    simpa only [Nat.cast_id, fixed] using ht
  have row (w : Word m n) :
      (∑ e : J ↪ Fin (m*n), if ∀ j, w.val (e j) = g j then 1 else 0 : ℕ) =
      ∏ i : Fin n, m.descFactorial (Fintype.card {j // g j = i}) := by
    rw [sum_boole]
    simpa only [Fintype.card_subtype, Nat.cast_id] using word_injections w J g
  calc
    _ = ∑ e : J ↪ Fin (m*n), ∑ w : Word m n,
        if ∀ j, w.val (e j) = g j then 1 else 0 := by
      simp_rw [col]
      simp [Fintype.card_embedding_eq, mul_comm]
    _ = ∑ w : Word m n, ∑ e : J ↪ Fin (m*n),
        if ∀ j, w.val (e j) = g j then 1 else 0 := sum_comm
    _ = _ := by simp_rw [row]; simp [g]


def canonical_word (m n : ℕ) : Word m n :=
  ⟨fun t => (finProdFinEquiv.symm t : Fin m × Fin n).2, by
    intro i
    let e : {t : Fin (m*n) // (finProdFinEquiv.symm t : Fin m × Fin n).2 = i} ≃ Fin m :=
      { toFun := fun t => (finProdFinEquiv.symm t.val : Fin m × Fin n).1
        invFun := fun k => ⟨finProdFinEquiv (k,i), by simp⟩
        left_inv := by
          intro t
          apply Subtype.ext
          have hp : ((finProdFinEquiv.symm t.val : Fin m × Fin n).1, i) =
              (finProdFinEquiv.symm t.val : Fin m × Fin n) := Prod.ext rfl t.property.symm
          exact (congrArg (fun z : Fin m × Fin n => finProdFinEquiv z) hp).trans
            (finProdFinEquiv.apply_symm_apply t.val)
        right_inv := by intro k; simp }
    simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_congr e⟩


theorem deck_probability {m n : ℕ} (P : Policy (m*n) n) (I J : Finset (Fin (m*n))) :
    ((univ.filter fun w : Word m n => J ⊆ fixedHits P (cardOracle w) I).card : ℚ) /
       (Fintype.card (Word m n) : ℚ) =
    ((∏ i : Fin n, m.descFactorial (Fintype.card {j : J // frozen P I j.val = i}) : ℕ) : ℚ)
       / ((m*n).descFactorial J.card : ℚ) := by
  letI : Nonempty (Word m n) := ⟨canonical_word m n⟩
  letI : Nonempty (J ↪ Fin (m*n)) := ⟨⟨Subtype.val, Subtype.val_injective⟩⟩
  have hx : (m*n).descFactorial J.card ≠ 0 := by
    simpa only [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] using
      (Fintype.card_ne_zero : Fintype.card (J ↪ Fin (m*n)) ≠ 0)
  apply (div_eq_div_iff _ _).mpr
  · exact_mod_cast (deck_coefficient P I J).trans (Nat.mul_comm _ _)
  · exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word m n) ≠ 0)
  · exact_mod_cast hx


theorem avoid_count (m b : ℕ) (D : Finset (Fin b)) :
    Fintype.card {w : Fin m → Fin b // ∀ k, w k ∉ D} = (b-D.card)^m := by
  let e : {w : Fin m → Fin b // ∀ k, w k ∉ D} ≃ (Fin m → (Dᶜ : Finset (Fin b))) :=
    { toFun := fun w k => ⟨w.val k, mem_compl.mpr (w.property k)⟩
      invFun := fun f => ⟨fun k => (f k).val, fun k => mem_compl.mp (f k).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [card_compl]


theorem occupied_count (m b : ℕ) (S : Finset (Fin b)) :
    (Fintype.card {w : Fin m → Fin b // S ⊆ univ.image w} : ℤ) =
      ∑ D ∈ S.powerset, (-1 : ℤ)^D.card * ((b - D.card : ℕ) : ℤ)^m := by
  have pt (w : Fin m → Fin b) :
      (if S ⊆ univ.image w then 1 else 0 : ℤ) =
        ∑ D ∈ S.powerset, if ∀ k, w k ∉ D then (-1 : ℤ)^D.card else 0 := by
    have hf : S.powerset.filter (fun D => ∀ k, w k ∉ D) = (S \ univ.image w).powerset := by
      ext D
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hd,ha⟩ j hj
        apply mem_sdiff.mpr
        refine ⟨hd hj, ?_⟩
        rintro h
        obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ha k (hk ▸ hj)
      · intro h
        exact ⟨fun j hj => (mem_sdiff.mp (h hj)).1,
          fun k hk => (mem_sdiff.mp (h hk)).2 (mem_image.mpr ⟨k,mem_univ _,rfl⟩)⟩
    rw [← sum_filter, hf, sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset]
  calc
    _ = ∑ w : Fin m → Fin b, if S ⊆ univ.image w then (1 : ℤ) else 0 := by
      rw [sum_boole, Fintype.card_subtype]
    _ = ∑ w : Fin m → Fin b, ∑ D ∈ S.powerset,
        if ∀ k, w k ∉ D then (-1 : ℤ)^D.card else 0 := by simp_rw [pt]
    _ = ∑ D ∈ S.powerset, ∑ w : Fin m → Fin b,
        if ∀ k, w k ∉ D then (-1 : ℤ)^D.card else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro D _
      rw [← Nat.cast_pow, ← avoid_count m b D, Fintype.card_subtype,
          ← sum_boole (fun w : Fin m → Fin b => ∀ k, w k ∉ D) univ, mul_sum]
      apply sum_congr rfl
      intro w _
      split <;> simp_all


open Filter Topology


/-- The two finite comparison inequalities used in the written proof. -/
structure Transfers (m : ℕ) (C : ℝ) : Prop where
  upper : ∀ n b : ℕ, 0 < n → 0 < b → b ≤ m*n →
    (V m n : ℝ) ≤ (W m b : ℝ) + C / b
  lower : ∀ n d : ℕ, 0 < d → d ≤ n → d ∣ m*n →
    (W m d : ℝ) ≤ (V m n : ℝ) + C / ((m : ℝ)*n)


/-- All slot lengths are controlled by comparison along large admissible decks. -/
theorem slot_comparison {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C)
    {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (W m d : ℝ) ≤ (W m b : ℝ) + C/b := by
  by_contra! bad
  let δ := (W m d : ℝ) - ((W m b : ℝ) + C/b)
  have hδ : 0 < δ := sub_pos.mpr bad
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  let n := d * (k+b+1)
  have hbase : k+b+1 ≤ n := Nat.le_mul_of_pos_left _ hd
  have hdn : d ≤ n := Nat.le_mul_of_pos_right _ (by omega)
  have hnN : n ≤ m*n := Nat.le_mul_of_pos_left _ hm
  have hkn : (k : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast (show k ≤ m*n by omega)
  have hn : 0 < n := by omega
  have hden : 0 < (m : ℝ) * n := by positivity
  have herr : C / ((m : ℝ) * n) < δ := (div_lt_iff₀ hden).mpr <| calc
    C < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    _ ≤ ((m : ℝ)*n)*δ := mul_le_mul_of_nonneg_right hkn hδ.le
    _ = _ := mul_comm _ _
  have hh := h.upper n b hn hb (by omega)
  have hdvd : d ∣ n := ⟨_, rfl⟩
  have hl := h.lower n d hd hdn (dvd_trans hdvd (dvd_mul_left n m))
  dsimp only [δ] at herr
  linarith


noncomputable def limitValue (m : ℕ) : ℝ :=
  sSup (Set.range (fun k : ℕ => (W m (k+1) : ℝ)))


theorem slot_bounds {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C)
    {b : ℕ} (hb : 0 < b) :
    (W m b : ℝ) ≤ limitValue m ∧ limitValue m ≤ (W m b : ℝ) + C/b := by
  have hu : ∀ k : ℕ, (W m (k+1) : ℝ) ≤ (W m b : ℝ) + C/b :=
    fun k => slot_comparison hm h hb (Nat.succ_pos k)
  have ub : (W m b : ℝ) + C/b ∈
      upperBounds (Set.range (fun k : ℕ => (W m (k+1) : ℝ))) := by
    rintro _ ⟨k,rfl⟩
    exact hu k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  exact ⟨le_csSup ⟨_,ub⟩ ⟨j,rfl⟩, csSup_le (Set.range_nonempty _) ub⟩


theorem deck_bounds {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C)
    {n : ℕ} (hn : 0 < n) :
    limitValue m - (C+C/m)/n ≤ (V m n : ℝ) ∧
      (V m n : ℝ) ≤ limitValue m + (C/m)/n := by
  have hnN : n ≤ m*n := Nat.le_mul_of_pos_left _ hm
  have hN := Nat.mul_pos hm hn
  have ha := (slot_bounds hm h hn).2
  have hb := h.lower n n hn le_rfl (dvd_mul_left n m)
  have hc := h.upper n (m*n) hn hN le_rfl
  have hd := (slot_bounds hm h hN).1
  push_cast at hc
  rw [← div_div] at hb hc
  rw [add_div]
  constructor <;> linarith


theorem deck_tendsto_of_transfers {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C) :
    Tendsto (fun n : ℕ => (V m n : ℝ)) atTop (𝓝 (limitValue m)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => limitValue m - (C+C/m)/n)
    (h := fun n : ℕ => limitValue m + (C/m)/n)
  · simpa using (tendsto_const_nhds (x := limitValue m)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (C+C/m))
  · simpa using (tendsto_const_nhds (x := limitValue m)).add
      (tendsto_const_div_atTop_nhds_zero_nat (C/m))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (deck_bounds hm h hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (deck_bounds hm h hn).2


theorem slot_tendsto_of_transfers {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C) :
    Tendsto (fun b : ℕ => (W m b : ℝ)) atTop (𝓝 (limitValue m)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun b : ℕ => limitValue m - C/b) (h := fun _ : ℕ => limitValue m)
  · simpa using (tendsto_const_nhds (x := limitValue m)).sub
      (tendsto_const_div_atTop_nhds_zero_nat C)
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with b hb
    linarith [(slot_bounds hm h hb).2]
  · filter_upwards [eventually_ge_atTop 1] with b hb
    exact (slot_bounds hm h hb).1


theorem dyadic_series_of_transfers {m : ℕ} {C : ℝ} (hm : 0 < m) (h : Transfers m C)
    (hdbl : ∀ b : ℕ, 0 < b → W m b ≤ W m (2*b)) :
    HasSum (fun k : ℕ => (W m (2^(k+1)) : ℝ) - (W m (2^k) : ℝ)) (limitValue m - 1) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).mpr
  · have ht := (slot_tendsto_of_transfers hm h).comp
        (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
    have hs (n : ℕ) : (∑ k ∈ range n, ((W m (2^(k+1)) : ℝ) - (W m (2^k) : ℝ))) =
        (W m (2^n) : ℝ) - 1 := by
      induction n with
      | zero => simp [one_slot m hm]
      | succ n ih => rw [sum_range_succ, ih]; ring
    simpa only [hs, Function.comp_apply] using ht.sub_const 1
  · intro k
    apply sub_nonneg.mpr
    have hk : W m (2^k) ≤ W m (2^(k+1)) := by
      rw [pow_succ, Nat.mul_comm (2^k) 2]
      exact hdbl (2^k) (pow_pos (by decide) _)
    exact_mod_cast hk


#print axioms totalIE
#print axioms deck_probability
#print axioms deck_coefficient
#print axioms thin_count
#print axioms selected_supersets
#print axioms occupied_count
#print axioms absolute_weights
#print axioms group_score_le
#print axioms grouped_marks
#print axioms equal_block_fibers
#print axioms one_slot
#print axioms deck_tendsto_of_transfers
#print axioms slot_bounds
#print axioms deck_bounds
#print axioms dyadic_series_of_transfers
#eval W 2 2
end Guess908