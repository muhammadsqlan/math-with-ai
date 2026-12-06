import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic

/- Archer and Laudone, Conjecture 32, restricted to exponents coprime to 3. -/
namespace CoprimeTripling
open Function

abbrev Word := List ℕ

/-- All one-line permutations of [1,n]. -/
def words (n : ℕ) : Finset Word := (List.range' 1 n).permutations.toFinset

theorem mem_words {p : Word} {n : ℕ} :
    p ∈ words n ↔ p.Perm (List.range' 1 n) := by
  simp [words, List.mem_permutations]

/-- Follow the letters after a cycle maximum until returning to that maximum. -/
def cycleTail (p : Word) (top : ℕ) : ℕ → ℕ → Word
  | 0, _ => []
  | fuel + 1, x =>
    if x = top then [] else x :: cycleTail p top fuel (p[x-1]?.getD 0)

/-- Descend through possible cycle maxima and prepend each previously unvisited cycle. -/
def theta (p : Word) : Word :=
  (List.range' 1 p.length).reverse.foldl (fun output top =>
    if output.contains top then output else
      (top :: cycleTail p top p.length (p[top-1]?.getD 0)) ++ output) []

abbrev fixed (k : ℕ) (p : Word) := IsPeriodicPt theta k p

def f (S : Finset Word) (k : ℕ) : ℕ := (S.filter (fixed k)).card

/-- The equality of the two fixed-point counts for nested exponents is pointwise. -/
private theorem count_eq_iff (S : Finset Word) {k l : ℕ} (hkl : k ∣ l) :
    f S l = f S k ↔ ∀ p ∈ S, fixed l p → fixed k p := by
  have hsub : S.filter (fixed k) ⊆ S.filter (fixed l) := by
    intro p hp
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, hk.trans_dvd hkl⟩
  constructor
  · intro h p hm hl
    have eq := Finset.eq_of_subset_of_card_le hsub (show f S l ≤ f S k from h.le)
    have hp : p ∈ S.filter (fixed k) := eq ▸ Finset.mem_filter.mpr ⟨hm, hl⟩
    exact (Finset.mem_filter.mp hp).2
  · intro h
    have back : S.filter (fixed l) ⊆ S.filter (fixed k) := by
      intro p hp
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hm, h p hm hl⟩
    exact congrArg Finset.card (Finset.Subset.antisymm back hsub)

def tripling (S : Finset Word) (i : ℕ) : Prop :=
  (f S i = f S 1 ↔ f S (3*i) = f S 3)

private theorem split_suffices (S : Finset Word) {i : ℕ} (hi : Nat.Coprime i 3)
    (split : ∀ p ∈ S, fixed (3*i) p → fixed 3 p ∨ fixed i p) : tripling S i := by
  unfold tripling
  rw [count_eq_iff S (one_dvd i), count_eq_iff S (dvd_mul_right 3 i)]
  constructor
  · intro h p hp h3i
    rcases split p hp h3i with h3 | h_i
    · exact h3
    · exact (h p hp h_i).trans_dvd (one_dvd 3)
  · intro h p hp h_i
    have h3 := h p hp (h_i.trans_dvd (dvd_mul_left i 3))
    apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    simpa [hi.gcd_eq_one] using Nat.dvd_gcd h_i.minimalPeriod_dvd h3.minimalPeriod_dvd

/-- Each small permutation either returns after 3 steps or has an exhibited
    return time coprime to 3. Testing a return needs no minimal-period oracle. -/
private theorem small_periods :
    ∀ n ∈ Finset.range 6, ∀ p ∈ words n, fixed 3 p ∨
      ∃ d ∈ ([1,2,4,7,17,22,25] : List ℕ), Nat.Coprime d 3 ∧ fixed d p := by
  native_decide

theorem all_before_six {n i : ℕ} (hn : n < 6) (hi : Nat.Coprime i 3)
    (S : Finset Word) (hs : S ⊆ words n) : tripling S i := by
  apply split_suffices S hi
  intro p hp h3i
  rcases small_periods n (Finset.mem_range.mpr hn) p (hs hp) with h3 | ⟨d, _, hc, hd⟩
  · exact Or.inl h3
  · right
    apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    exact (hc.of_dvd_left hd.minimalPeriod_dvd).dvd_of_dvd_mul_left h3i.minimalPeriod_dvd

private theorem six_at_two_split :
    ∀ p ∈ words 6, fixed 6 p → fixed 3 p ∨ fixed 2 p := by
  native_decide

theorem all_before_four {i : ℕ} (hp : 0 < i) (hb : i < 4) (hi : Nat.Coprime i 3)
    (S : Finset Word) (hs : S ⊆ words 6) : tripling S i := by
  have hne : i ≠ 3 := by
    intro e
    subst i
    exact (by decide : ¬ Nat.Coprime 3 3) hi
  have h : i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl
  · simp [tripling]
  · exact split_suffices S hi fun p hmem => six_at_two_split p (hs hmem)

/-- Exclude all triples of positions with strictly increasing entries. The
    fallbacks for list indexing are unreachable at the bounded positions. -/
def avoiders123 (n : ℕ) : Finset Word := (words n).filter fun p =>
  ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n, ∀ c ∈ Finset.range n,
    a < b → b < c →
      ¬ ((p[a]?.getD 0) < (p[b]?.getD 0) ∧ (p[b]?.getD 0) < (p[c]?.getD 0))

theorem twelve_fixed_words :
    (avoiders123 6).filter (fixed 12) =
      { [3,2,1,6,5,4], [2,6,5,1,4,3], [5,6,1,4,3,2],
        [6,3,5,4,1,2], [6,4,5,2,1,3] } := by native_decide

theorem witness_counts :
    (f (avoiders123 6) 1, f (avoiders123 6) 4, f (avoiders123 6) 3, f (avoiders123 6) 12)
    = (0,0,1,5) := by native_decide

theorem first_failure : ¬ tripling (avoiders123 6) 4 := by
  have h := witness_counts
  simp only [Prod.mk.injEq] at h
  unfold tripling
  change ¬ (f (avoiders123 6) 4 = f (avoiders123 6) 1 ↔ f (avoiders123 6) 12 = f (avoiders123 6) 3)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  decide

/-- The first failing size and the first eligible exponent at that size.
    Minimality holds even for every subset of the appropriate symmetric group. -/
theorem least_failure :
    (Nat.Coprime 4 3 ∧ ¬ tripling (avoiders123 6) 4) ∧
    (∀ n i : ℕ, n < 6 → Nat.Coprime i 3 →
      ∀ S : Finset Word, S ⊆ words n → tripling S i) ∧
    (∀ i : ℕ, 0 < i → i < 4 → Nat.Coprime i 3 →
      ∀ S : Finset Word, S ⊆ words 6 → tripling S i) :=
  ⟨⟨by decide, first_failure⟩,
   fun _ _ hn hi S hs => all_before_six hn hi S hs,
   fun _ hp hb hi S hs => all_before_four hp hb hi S hs⟩

#print axioms least_failure

end CoprimeTripling
