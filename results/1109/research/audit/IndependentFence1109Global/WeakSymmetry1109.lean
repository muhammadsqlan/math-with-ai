import WeakTransfer1109

namespace Fence1109
open scoped BigOperators

abbrev Row := ℕ → ℕ

def weakStep (m : ℕ) (e : Bool) (f : Row) : Row :=
  fun x => ∑ y∈Finset.range m, if good e y x then f y else 0

def weakWord (m : ℕ) : List Bool → Row → Row
  | [],f => f
  | e::es,f => weakStep m e (weakWord m es f)

def pairWeak (m : ℕ) (f g : Row) : ℕ := ∑ x∈Finset.range m, f x*g x

theorem weak_edge_swap (e : Bool) (x y : ℕ) : good e x y ↔ good (!e) y x := by
  cases e <;> rfl

theorem weak_adjoint (m : ℕ) (e : Bool) (f g : Row) :
    pairWeak m (weakStep m e f) g = pairWeak m f (weakStep m (!e) g) := by
  unfold pairWeak weakStep
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : good e y x
  · rw [if_pos h,if_pos ((weak_edge_swap e y x).1 h)]
  · rw [if_neg h,if_neg (fun hh => h ((weak_edge_swap e y x).2 hh)),zero_mul,mul_zero]

theorem weakWord_append (m : ℕ) (u v : List Bool) (f : Row) :
    weakWord m (u++v) f = weakWord m u (weakWord m v f) := by
  induction u with
  | nil => rfl
  | cons e u ih => simp [weakWord,ih]

theorem weakWord_adjoint (m : ℕ) (es : List Bool) (f g : Row) :
    pairWeak m (weakWord m es f) g =
      pairWeak m f (weakWord m (es.reverse.map (!·)) g) := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih =>
    rw [weakWord,weak_adjoint,ih,List.reverse_cons,List.map_append,List.map_singleton,weakWord_append]
    rfl

theorem weakWord_last (m : ℕ) (es : List Bool) (x : ℕ) :
    weakWord m es 1 x = (weakLists m es x).length := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [weakWord,weakLists_length,weakStep,ih]

theorem weakCount_flip_reverse (m : ℕ) (es : List Bool) :
    weakCount (es.reverse.map (!·)) m = weakCount es m := by
  have h := weakWord_adjoint m es 1 1
  simpa only [pairWeak,Pi.one_apply,one_mul,mul_one,weakWord_last,weakCount] using h.symm

theorem iterated_transfer_literal_weak_maps (m : ℕ) (es : List Bool) :
    total (forwardWord ((m:ℚ)+1) es 1) =
      (weakCount es (m+1) : ℚ)*((m:ℚ)+1)⁻¹ := by
  rw [iterated_transfer_weak_maps,weakCount_flip_reverse]

#print axioms weakCount_flip_reverse
#print axioms iterated_transfer_literal_weak_maps
end Fence1109
