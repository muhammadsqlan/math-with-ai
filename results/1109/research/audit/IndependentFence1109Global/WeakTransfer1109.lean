import Integration1109
import WeakMaps1109

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def band (e : Bool) (m h : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m+1), if good e h k then B m k else 0

theorem reflected_prefix (n j : ℕ) (hj : j≤n) :
    (prefixB n j).comp (1-X) = band true n (n-j) := by
  change compRingHom (1-X) (prefixB n j) = _
  unfold prefixB band
  rw [map_sum,←Finset.sum_filter]
  apply Finset.sum_bij (fun k _ => n-k)
  · intro k hk
    have h := Finset.mem_range.mp hk
    simp only [Finset.mem_filter,Finset.mem_range,good,if_true]
    omega
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    omega
  · intro b hb
    have h := Finset.mem_filter.mp hb
    have h₁ := Finset.mem_range.mp h.1
    have h₂ : n-j≤b := h.2
    exact ⟨n-b,Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have h := Finset.mem_range.mp hk
    exact bernsteinPolynomial.flip ℚ n k (by omega)

theorem prefix_as_band (n j : ℕ) (hj : j≤n) : prefixB n j = band false n j := by
  unfold prefixB band
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range,good,Bool.false_eq_true,if_false]
  omega

theorem backward_negative_basis (m j : ℕ) (hj : j≤m) :
    backward ((m:ℚ)+1) false (B m j) = band true m j := by
  have h : C ((m:ℚ)+1)*prim (B m j) = (prefixB (m+1) (m-j)).comp (1-X) := by
    apply primitive_unique
    · rw [derivative_C_mul,derivative_prim,derivative_comp_one_sub_X,derivative_prefixB]
      simp only [neg_mul,neg_comp,mul_comp,neg_neg,add_comp,one_comp,natCast_comp,
        bernsteinPolynomial.flip ℚ m (m-j) (by omega),show m-(m-j)=j by omega,C_add,C_1,map_natCast]
    · rw [eval_mul,prim_zero,mul_zero,eval_comp]
      simpa using (prefixB_at_one m (m-j) (by omega)).symm
  have hh := bernstein_negative_transfer m (m-j) (by omega)
  rw [show m-(m-j)=j by omega] at hh
  rw [backward, if_neg (by decide : false ≠ true),h,hh,reflected_prefix _ _ (by omega),
    show m-(m-j)=j by omega]

theorem backward_band (m h : ℕ) (hh : h≤m) (e : Bool) :
    backward ((m:ℚ)+1) e (B m h) = band (!e) m h := by
  cases e
  · exact backward_negative_basis m h hh
  · rw [backward_positive_basis m h hh]
    exact prefix_as_band m h hh

theorem tail_add (p q : ℚ[X]) : tailPrim (p+q)=tailPrim p+tailPrim q := by
  simp [tailPrim,total_add,prim_add]
  ring

theorem tail_C_mul (a : ℚ) (p : ℚ[X]) : tailPrim (C a*p)=C a*tailPrim p := by
  simp [tailPrim,total_C_mul,prim_C_mul]
  ring

theorem backward_add (m : ℚ) (e : Bool) (p q : ℚ[X]) :
    backward m e (p+q)=backward m e p+backward m e q := by
  cases e <;> simp [backward,tail_add,prim_add] <;> ring

theorem backward_C_mul (m a : ℚ) (e : Bool) (p : ℚ[X]) :
    backward m e (C a*p)=C a*backward m e p := by
  cases e <;> simp [backward,tail_C_mul,prim_C_mul] <;> ring

theorem backward_zero (m : ℚ) (e : Bool) : backward m e 0=0 := by
  have h := backward_add m e 0 0
  simp only [add_zero] at h
  exact left_eq_add.mp h

theorem backward_sum {α : Type} (m : ℚ) (e : Bool) (s : Finset α) (f : α → ℚ[X]) :
    backward m e (∑ x∈s,f x) = ∑ x∈s,backward m e (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [backward_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, backward_add,ih]

noncomputable def weakBernstein (m : ℕ) (es : List Bool) : ℚ[X] :=
  ∑ h ∈ Finset.range (m+1), C ((weakLists (m+1) es h).length : ℚ)*B m h

theorem weakBernstein_empty (m : ℕ) : weakBernstein m []=1 := by
  simpa [weakBernstein,weakLists] using bernsteinPolynomial.sum ℚ m

theorem weakBernstein_step (m : ℕ) (es : List Bool) (e : Bool) :
    backward ((m:ℚ)+1) e (weakBernstein m es) = weakBernstein m ((!e)::es) := by
  unfold weakBernstein
  rw [backward_sum]
  simp_rw [backward_C_mul]
  trans ∑ h ∈ Finset.range (m+1), C ((weakLists (m+1) es h).length : ℚ)*band (!e) m h
  · apply Finset.sum_congr rfl
    intro h hh
    rw [backward_band _ _ (by have := Finset.mem_range.mp hh; omega)]
  · unfold band
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [weakLists_length,Nat.cast_sum,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases he : good (!e) h k <;> simp [he]

theorem backwardWord_weakBernstein (m : ℕ) (es : List Bool) (seed : List Bool) :
    backwardWord ((m:ℚ)+1) es (weakBernstein m seed) =
    weakBernstein m ((es.reverse.map (!·))++seed) := by
  induction es generalizing seed with
  | nil => rfl
  | cons e es ih =>
    change backwardWord ((m:ℚ)+1) es (backward ((m:ℚ)+1) e (weakBernstein m seed)) = _
    rw [weakBernstein_step,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem total_sum {α : Type} (s : Finset α) (f : α → ℚ[X]) :
    total (∑ x∈s,f x)=∑ x∈s,total (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => have hh := total_add 0 0; simp_all
  | insert x s hx ih => simp [Finset.sum_insert hx,total_add,ih]

theorem total_weakBernstein (m : ℕ) (es : List Bool) :
    total (weakBernstein m es) = (weakCount es (m+1) : ℚ)*((m:ℚ)+1)⁻¹ := by
  unfold weakBernstein weakCount
  rw [total_sum,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [total_C_mul,beta_total _ _ (by have := Finset.mem_range.mp hj; omega)]

/-- Global iterated rational transfer gives the actual weak-map count,
    with reversal and sign flip made explicit rather than assumed. -/
theorem iterated_transfer_weak_maps (m : ℕ) (es : List Bool) :
    total (forwardWord ((m:ℚ)+1) es 1) =
      (weakCount (es.reverse.map (!·)) (m+1) : ℚ)*((m:ℚ)+1)⁻¹ := by
  calc
    _ = total (backwardWord ((m:ℚ)+1) es 1) := by
      simpa only [one_mul,mul_one] using word_adjoint ((m:ℚ)+1) es 1 1
    _ = _ := by rw [←weakBernstein_empty m,backwardWord_weakBernstein,List.append_nil,total_weakBernstein]

#print axioms backward_negative_basis
#print axioms weakBernstein_step
#print axioms iterated_transfer_weak_maps
end Fence1109
