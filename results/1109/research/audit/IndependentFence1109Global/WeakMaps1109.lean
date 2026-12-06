import FenceRecurrence1109
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Polynomial.Roots

namespace Fence1109
open Polynomial
open scoped BigOperators

def good (e : Bool) (y x : ℕ) : Prop :=
  if e then y≤x else x≤y

instance (e : Bool) (y x : ℕ) : Decidable (good e y x) := by
  unfold good
  split <;> infer_instance

def WeakTail (m : ℕ) : List Bool → ℕ → List ℕ → Prop
  | [],_,xs => xs=[]
  | e::es,x,y::ys => y<m ∧ good e y x ∧ WeakTail m es y ys
  | _::_,_,[] => False

def weakLists (m : ℕ) : List Bool → ℕ → List (List ℕ)
  | [],_ => [[]]
  | e::es,x => (List.range m).flatMap fun y =>
    if good e y x then (weakLists m es y).map (y::·) else []

theorem weakLists_exact (m : ℕ) (es : List Bool) (x : ℕ) (xs : List ℕ) :
    xs∈weakLists m es x ↔ WeakTail m es x xs := by
  induction es generalizing x xs with
  | nil => simp [weakLists,WeakTail]
  | cons e es ih =>
    cases xs with
    | nil =>
      simp only [weakLists,List.mem_flatMap,WeakTail,iff_false]
      rintro ⟨y,_,hy⟩
      by_cases hg : good e y x <;> simp [hg] at hy
    | cons y ys =>
      simp only [weakLists,List.mem_flatMap,WeakTail,List.mem_range]
      constructor
      · rintro ⟨q,hq,hv⟩
        by_cases hg : good e q x
        · simp only [hg,if_true,List.mem_map,List.cons.injEq] at hv
          obtain ⟨w,hw,rfl,rfl⟩ := hv
          exact ⟨hq,hg,(ih _ _).1 hw⟩
        · simp [hg] at hv
      · rintro ⟨hy,hg,hw⟩
        exact ⟨y,hy,by simp [hg,(ih _ _).2 hw]⟩

theorem weakLists_nodup (m : ℕ) (es : List Bool) (x : ℕ) :
    (weakLists m es x).Nodup := by
  induction es generalizing x with
  | nil => simp [weakLists]
  | cons e es ih =>
    rw [weakLists,List.nodup_flatMap]
    constructor
    · intro y _
      by_cases hg : good e y x
      · simpa only [hg,if_true] using (ih y).map (fun _ _ hh => (List.cons.inj hh).2)
      · simp [hg]
    · apply (List.nodup_range (n := m)).imp
      intro a b hne w hw₁ hw₂
      dsimp at hw₁ hw₂
      by_cases ha : good e a x
      · by_cases hb : good e b x
        · simp only [ha,hb,if_true,List.mem_map] at hw₁ hw₂
          obtain ⟨w₁,_,rfl⟩ := hw₁
          obtain ⟨w₂,_,he⟩ := hw₂
          exact hne (List.cons.inj he).1.symm
        · simp [hb] at hw₂
      · simp [ha] at hw₁

def weakCount (es : List Bool) (m : ℕ) : ℕ :=
  ∑ x ∈ Finset.range m, (weakLists m es x).length

private theorem sum_list_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.range_succ,Finset.sum_range_succ,ih]

theorem weakLists_length (m : ℕ) (es : List Bool) (e : Bool) (x : ℕ) :
    (weakLists m (e::es) x).length =
      ∑ y ∈ Finset.range m, if good e y x then (weakLists m es y).length else 0 := by
  rw [weakLists,List.length_flatMap,sum_list_range]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hg : good e y x <;> simp [hg]

theorem ascending_endpoint (m l x : ℕ) (hx : x<m) :
    (weakLists m (List.replicate l true) x).length=(x+l).choose l := by
  induction l generalizing x with
  | zero => simp [weakLists]
  | succ l ih =>
    rw [List.replicate_succ,weakLists_length]
    calc
      _ = ∑ y∈Finset.range (x+1), (y+l).choose l := by
        rw [← Finset.sum_filter]
        have hset : (Finset.range m).filter (fun y => good true y x) = Finset.range (x+1) := by
          ext y
          simp only [Finset.mem_filter,Finset.mem_range,good,if_true]
          omega
        rw [hset]
        apply Finset.sum_congr rfl
        intro y hy
        exact ih y (by have := Finset.mem_range.mp hy; omega)
      _ = _ := by simpa only [Nat.add_assoc] using Nat.sum_range_add_choose x l

theorem ascending_weakCount (m l : ℕ) (hm : 0<m) :
    weakCount (List.replicate l true) m = (m+l).choose (l+1) := by
  unfold weakCount
  calc
    _ = ∑ x∈Finset.range m, (x+l).choose l := by
      apply Finset.sum_congr rfl
      intro x hx
      exact ascending_endpoint m l x (Finset.mem_range.mp hx)
    _ = _ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      simpa [Nat.succ_eq_add_one,Nat.add_right_comm] using Nat.sum_range_add_choose m l

theorem cap_eval (m n : ℕ) :
    (listPoly (cap n)).eval (m:ℤ) = (m.ascFactorial n : ℤ) := by
  induction n with
  | zero => simp [cap,listPoly]
  | succ n ih =>
    change ((X+C (n:ℤ))*listPoly (cap n)).eval (m:ℤ) = _
    rw [eval_mul,eval_add,eval_X,eval_C,ih,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add]

/-- Literal weak-map chain count evaluates the exact comparison polynomial. -/
theorem chain_witness (l m : ℕ) (hm : 0<m) :
    (fenceRecPoly (List.replicate l true)).eval (m:ℤ) =
      ((l+1).factorial * weakCount (List.replicate l true) m : ℕ) := by
  rw [consistently_ascending,cap_eval,ascending_weakCount _ _ hm,Nat.ascFactorial_eq_factorial_mul_choose']
  have h : m+(l+1)-1 = m+l := by omega
  rw [h]

#print axioms weakLists_exact
#print axioms weakLists_nodup
#print axioms chain_witness

/-- Formulation of the normalized order polynomial by its literal weak-map values. -/
def NormalizedOrder (es : List Bool) (p : ℤ[X]) : Prop :=
    ∀ m : ℕ, 0<m → p.eval (m:ℤ) = ((es.length+1).factorial*weakCount es m : ℕ)

theorem order_unique {es : List Bool} {p q : ℤ[X]}
    (hp : NormalizedOrder es p) (hq : NormalizedOrder es q) : p=q := by
  apply eq_of_infinite_eval_eq
  let f : ℕ → ℤ := fun m => (m:ℤ)+1
  have hf : Function.Injective f := by intro a b h; dsimp [f] at h; omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro x ⟨m,rfl⟩
  change eval (f m) p=eval (f m) q
  have he : f m = ((m+1 : ℕ):ℤ) := by simp [f]
  rw [he,hp _ (by omega),hq _ (by omega)]

theorem actual_chain_normalized (l : ℕ) :
    NormalizedOrder (List.replicate l true) (listPoly (cap (l+1))) := by
  intro m hm
  rw [← consistently_ascending]
  simpa only [List.length_replicate] using chain_witness l m hm

/-- Comparison for the literal order polynomial, once the published
    recurrence-to-order-polynomial evaluation identity is supplied.
    That identity is explicitly a hypothesis, not an admitted theorem. -/
theorem comparison_for_normalized_order (es : List Bool) (p : ℤ[X]) (i : ℕ)
    (hp : NormalizedOrder es p)
    (publishedIdentity : NormalizedOrder es (fenceRecPoly es)) :
    p.coeff i * (listPoly (cap (es.length+1))).coeff (i+1) ≤
      p.coeff (i+1) * (listPoly (cap (es.length+1))).coeff i := by
  rw [order_unique hp publishedIdentity]
  exact fenceRec_ratio es i

theorem literal_chain_equality (l i : ℕ) (p : ℤ[X])
    (hp : NormalizedOrder (List.replicate l true) p) :
    p.coeff i * (listPoly (cap (l+1))).coeff (i+1) =
      p.coeff (i+1) * (listPoly (cap (l+1))).coeff i := by
  rw [order_unique hp (actual_chain_normalized l),mul_comm]

#print axioms comparison_for_normalized_order
#print axioms literal_chain_equality
end Fence1109
