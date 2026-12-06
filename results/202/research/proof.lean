import Init

/-!
Nonconvergence for the midpoint seating rule in Acton, Petersen, Shirman and Toal.
Proposition 5 of arXiv:2209.11833 supplies the recurrence defining E.
The final theorem proves the failure of the rational Cauchy criterion.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace Napkin202

def E (n : Nat) : Rat :=
  if n < 3 then 0
  else if n = 3 then 1/2
  else if n = 4 then 3/4
  else (E (n-1) + E ((n+1)/2) + E ((n+2)/2))/2
termination_by n
decreasing_by all_goals omega

theorem recurrence (n : Nat) (hn : 5 ≤ n) :
    2 * E n = E (n-1) + E ((n+1)/2) + E ((n+2)/2) := by
  conv => lhs; rw [E]
  simp only [ite_eq_right (show ¬n < 3 by omega), ite_eq_right (show n ≠ 3 by omega),
    ite_eq_right (show n ≠ 4 by omega)]
  grind

def increment (n : Nat) := E n - E (n-1)

theorem diff_recurrence (n : Nat) (hn : 6 ≤ n) :
    2 * increment n = increment (n-1) + increment (n/2+1) := by
  have a := recurrence n (by omega)
  have b := recurrence (n-1) (by omega)
  have t₁ : (n-1+1)/2 = n/2 := by omega
  have t₂ : (n-1+2)/2 = (n+1)/2 := by omega
  have t₃ : (n+2)/2 = n/2+1 := by omega
  have t₄ : n/2+1-1 = n/2 := by omega
  rw [t₁,t₂] at b
  rw [t₃] at a
  simp only [increment, t₄]
  grind

theorem inc_bounds (n : Nat) (hn : 4 ≤ n) :
    1/8 ≤ increment n ∧ increment n ≤ 1/4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : n = 4
    · subst n; decide +kernel
    by_cases h5 : n = 5
    · subst n; decide +kernel
    have hu := ih (n-1) (by omega) (by omega)
    have hv := ih (n/2+1) (by omega) (by omega)
    have hw := diff_recurrence n (by omega)
    grind

theorem doubling (m : Nat) (hm : 3 ≤ m) :
    -(1/16) ≤ E (2*m) - 2 * E m ∧ E (2*m) - 2 * E m ≤ 1/16 := by
  have he := recurrence (2*m) (by omega)
  have hi := diff_recurrence (2*m) (by omega)
  have l := inc_bounds (2*m-1) (by omega)
  have r := inc_bounds (m+1) (by omega)
  have t₁ : (2*m+1)/2 = m := by omega
  have t₂ : (2*m+2)/2 = m+1 := by omega
  have t₃ : 2*m/2 = m := by omega
  rw [t₁,t₂] at he
  rw [t₃] at hi
  simp only [increment, Nat.add_sub_cancel] at hi l r
  grind

-- The numerator at index n represents the value with denominator 2^(n-2).
-- Every entry is checked against the defining recurrence below.
private def numerators : Array Nat := #[
    0, 0, 0, 1, 3, 7,
    17, 41, 93, 205, 453, 997,
    2197, 4821, 10421, 22325, 47349, 99829,
    210293, 442229, 929397, 1950325, 4096117, 8595573,
    18031733, 37778549, 78867573, 164236405, 341048437, 706821237,
    1460477045, 3012009077, 6199139445, 12741532789, 26174807157, 53738331253,
    110283775093, 226211454069, 463957056629, 951228750965, 1949766442101, 3994830429301,
    8187439406197, 16777619364981, 34380910877813, 70433357094005, 144301088234613, 295562227932277,
    605278086814837, 1239096963554421, 2534504994102389, 5180861609335925, 10582647866317941, 21604366433311861,
    44069771588328565]

private def entry (n : Nat) : Rat :=
  ((numerators[n]?.getD 0 : Nat) : Rat) / ((2 ^ (n-2) : Nat) : Rat)

private def nextValue (n : Nat) (g : Nat → Rat) : Rat :=
  if n < 3 then 0 else if n = 3 then 1/2 else if n = 4 then 3/4
  else (g (n-1) + g ((n+1)/2) + g ((n+2)/2))/2

private theorem certificate : ∀ i : Fin 55,
    entry i.val = nextValue i.val entry := by decide +kernel

private theorem entry_correct (n : Nat) (hn : n < 55) : E n = entry n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc := certificate ⟨n,hn⟩
    change entry n = nextValue n entry at hc
    conv => lhs; rw [E]
    rw [hc]
    unfold nextValue
    by_cases h1 : n < 3
    · simp [h1]
    by_cases h3 : n = 3
    · simp [h3]
    by_cases h4 : n = 4
    · simp [h4]
    have a := ih (n-1) (by omega) (by omega)
    have b := ih ((n+1)/2) (by omega) (by omega)
    have c := ih ((n+2)/2) (by omega) (by omega)
    simp only [ite_eq_right h1, ite_eq_right h3, ite_eq_right h4, a, b, c]

private theorem low_value : E 40 + 1/16 < (179/1000 : Rat) * 40 := by
  rw [entry_correct 40 (by decide)]
  decide +kernel

private theorem high_value : (180/1000 : Rat) * 54 < E 54 - 1/16 := by
  rw [entry_correct 54 (by decide)]
  decide +kernel

private def low (m : Nat) := E m + 1/16 < (179/1000) * (m : Rat)
private def high (m : Nat) := (180/1000) * (m : Rat) < E m - 1/16

private theorem low_double (m : Nat) (hm : 3 ≤ m) (h : low m) : low (2*m) := by
  have d := doubling m hm
  simp only [low] at h ⊢
  have hc : ((2*m : Nat) : Rat) = 2 * (m : Rat) := by simp
  rw [hc]
  grind

private theorem high_double (m : Nat) (hm : 3 ≤ m) (h : high m) : high (2*m) := by
  have d := doubling m hm
  simp only [high] at h ⊢
  have hc : ((2*m : Nat) : Rat) = 2 * (m : Rat) := by simp
  rw [hc]
  grind

private theorem ray_invariants (k : Nat) : low (40 * 2^k) ∧ high (54 * 2^k) := by
  induction k with
  | zero => exact ⟨low_value, high_value⟩
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    have lo := low_double (40*2^k) (by omega) ih.1
    have hi := high_double (54*2^k) (by omega) ih.2
    rw [Nat.pow_succ]
    have a : 40*(2^k*2) = 2*(40*2^k) := by omega
    have b : 54*(2^k*2) = 2*(54*2^k) := by omega
    rw [a,b]
    exact ⟨lo,hi⟩

def proportion (n : Nat) : Rat := E n / (n : Rat)

theorem separated_rays (k : Nat) :
    proportion (40 * 2^k) < 179/1000 ∧ 180/1000 < proportion (54 * 2^k) := by
  obtain ⟨lo,hi⟩ := ray_invariants k
  unfold low at lo
  unfold high at hi
  have hp := Nat.two_pow_pos k
  have a := Rat.natCast_pos.mpr (show 0 < 40 * 2^k by omega)
  have b := Rat.natCast_pos.mpr (show 0 < 54 * 2^k by omega)
  unfold proportion
  constructor
  · apply (Rat.div_lt_iff a).2
    grind
  · apply (Rat.lt_div_iff b).2
    grind

theorem gap_at_every_cutoff (N : Nat) :
    ∃ i j : Nat, N ≤ i ∧ N ≤ j ∧ (1/1000 : Rat) < proportion j - proportion i := by
  have h := separated_rays N
  have hp : N < 2^N := Nat.lt_two_pow_self
  exact ⟨40 * 2^N, 54 * 2^N, by omega, by omega, by grind⟩

/-- The ordinary two-sided Cauchy criterion, using positive rational tolerances. -/
theorem not_cauchy :
    ¬ (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j →
      -ε < proportion j - proportion i ∧ proportion j - proportion i < ε) := by
  intro hc
  obtain ⟨N,hs⟩ := hc (1/1000) (by decide +kernel)
  obtain ⟨i,j,hi,hj,hgap⟩ := gap_at_every_cutoff N
  have hsmall := (hs i j hi hj).2
  grind

#print axioms not_cauchy
end Napkin202
