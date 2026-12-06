import RelabelCorners
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

theorem on_unordered (x a b : Fin 8) :
    onEdge x (CubeCorners.unordered a b) ↔ x=a ∨ x=b := by
  unfold onEdge CubeCorners.unordered
  split <;> simp [or_comm]

theorem move_edge_iff {s : CubeCorners.AxisOrder} (hs : s ∈ CubeCorners.axes)
    (f t : Fin 8) (e : CubeCorners.Edge) :
    onEdge (CubeCorners.moveV s f t) (CubeCorners.moveE s f e) ↔ onEdge t e := by
  rw [CubeCorners.moveE,on_unordered,onEdge]
  simp only [(injective_moved_codes hs f).eq_iff]

theorem normalization_proved : Normalization := by
  intro b H h₁ h₂
  obtain ⟨i,j,ne,hi,hj,only⟩ := choose_two_edge_boxes h₂
  obtain ⟨e,em,he⟩ := brick_has_coded_edge (H.good i) hi
  obtain ⟨g,gm,hg⟩ := brick_has_coded_edge (H.good j) hj
  have notShared (a : Fin 8) : ¬(onEdge a e ∧ onEdge a g) := by
    rintro ⟨h,h'⟩
    exact ne ((corner_owner H _).unique ((he _).mpr h) ((hg _).mpr h'))
  have d (a c : Fin 8) (ha : onEdge a e) (hc : onEdge c g) : a ≠ c := by
    intro eq; subst c; exact notShared _ ⟨ha,hc⟩
  have dis : CubeCorners.disjoint e g = true := by
    simp [CubeCorners.disjoint,
      d e.1 g.1 (Or.inl rfl) (Or.inl rfl), d e.1 g.2 (Or.inl rfl) (Or.inr rfl),
      d e.2 g.1 (Or.inr rfl) (Or.inl rfl), d e.2 g.2 (Or.inr rfl) (Or.inr rfl)]
  obtain ⟨s,hs,f,hcanon⟩ := coded_edge_orbit em gm dis
  let S := axisPerm s hs
  let b' : Fin 6 → Brick := fun k => moved S (decodeVertex f) (b k)
  have H' : Partition b' := partition_moved H (Equiv.refl _) S (decodeVertex f)
  have sv : Function.Surjective (CubeCorners.moveV s f) :=
    Finite.surjective_of_injective (injective_moved_codes hs f)
  let p := CubeCorners.moveE s f e
  let q := CubeCorners.moveE s f g
  have hp (x : Fin 8) : holdsCorner b' x i ↔ onEdge x p := by
    obtain ⟨u,rfl⟩ := sv x
    change pt (decodeVertex (CubeCorners.moveV s f u)) ∈
      carrier (moved S (decodeVertex f) (b i)) ↔ _
    rw [moved_corner_mem (H.good i) hs,he,move_edge_iff hs]
  have hq (x : Fin 8) : holdsCorner b' x j ↔ onEdge x q := by
    obtain ⟨u,rfl⟩ := sv x
    change pt (decodeVertex (CubeCorners.moveV s f u)) ∈
      carrier (moved S (decodeVertex f) (b j)) ↔ _
    rw [moved_corner_mem (H.good j) hs,hg,move_edge_iff hs]
  have other (k : Fin 6) (hki : k ≠ i) (hkj : k ≠ j) : vertices (b k)=1 := by
    rcases one_or_two_from_counts h₁ h₂ k with h|h
    · exact h
    · exact ((only k h).elim hki hkj).elim
  have col (x y : Fin 8) (h : owner H' x = owner H' y) (ne' : x ≠ y) :
      (onEdge x p ∧ onEdge y p) ∨ (onEdge x q ∧ onEdge y q) := by
    have hx := owner_mem H' x
    have hy := owner_mem H' y
    rw [← h] at hy
    by_cases hki : owner H' x=i
    · rw [hki] at hx hy
      exact Or.inl ⟨(hp x).mp hx,(hp y).mp hy⟩
    by_cases hkj : owner H' x=j
    · rw [hkj] at hx hy
      exact Or.inr ⟨(hq x).mp hx,(hq y).mp hy⟩
    obtain ⟨u,eu⟩ := sv x
    obtain ⟨v,ev⟩ := sv y
    have hux : holdsCorner b' (CubeCorners.moveV s f u) (owner H' x) := by rw [eu]; exact hx
    have huy : holdsCorner b' (CubeCorners.moveV s f v) (owner H' x) := by rw [ev]; exact hy
    have ux := (moved_corner_mem (H.good (owner H' x)) hs f u).mp hux
    have uy := (moved_corner_mem (H.good (owner H' x)) hs f v).mp huy
    have eq := only_one_corner (H.good _) (other _ hki hkj) ux uy
    have eq' : u = v := by simpa only [encode_decode] using congrArg encodeVertex eq
    subst v
    exact (ne' (eu.symm.trans ev)).elim
  have hc : CubeCorners.canonical p q = true := hcanon
  have ch : (p,q)=CubeCorners.diagonal ∨ (p,q)=CubeCorners.adjacent ∨ (p,q)=CubeCorners.perpendicular ∨
       (q,p)=CubeCorners.diagonal ∨ (q,p)=CubeCorners.adjacent ∨ (q,p)=CubeCorners.perpendicular := by
    simpa [CubeCorners.canonical,or_assoc] using hc
  have found : ∃ π : Equiv.Perm (Fin 6), Normal (fun k => b' (π k)) := by
    rcases ch with h|h|h|h|h|h
    · have ep : p = CubeCorners.diagonal.1 := congrArg Prod.fst h
      have eq : q = CubeCorners.diagonal.2 := congrArg Prod.snd h
      exact diagonal_from_corners H' i j (by simpa only [ep] using hp)
        (by simpa only [eq] using hq) (by simpa only [ep,eq] using col)
    · have ep : p = CubeCorners.adjacent.1 := congrArg Prod.fst h
      have eq : q = CubeCorners.adjacent.2 := congrArg Prod.snd h
      exact adjacent_from_corners H' i j (by simpa only [ep] using hp)
        (by simpa only [eq] using hq) (by simpa only [ep,eq] using col)
    · have ep : p = CubeCorners.perpendicular.1 := congrArg Prod.fst h
      have eq : q = CubeCorners.perpendicular.2 := congrArg Prod.snd h
      exact perpendicular_from_corners H' i j (by simpa only [ep] using hp)
        (by simpa only [eq] using hq) (by simpa only [ep,eq] using col)
    · have eq : q = CubeCorners.diagonal.1 := congrArg Prod.fst h
      have ep : p = CubeCorners.diagonal.2 := congrArg Prod.snd h
      exact diagonal_from_corners H' j i (by simpa only [eq] using hq)
        (by simpa only [ep] using hp) (by simpa only [ep,eq,or_comm] using col)
    · have eq : q = CubeCorners.adjacent.1 := congrArg Prod.fst h
      have ep : p = CubeCorners.adjacent.2 := congrArg Prod.snd h
      exact adjacent_from_corners H' j i (by simpa only [eq] using hq)
        (by simpa only [ep] using hp) (by simpa only [ep,eq,or_comm] using col)
    · have eq : q = CubeCorners.perpendicular.1 := congrArg Prod.fst h
      have ep : p = CubeCorners.perpendicular.2 := congrArg Prod.snd h
      exact perpendicular_from_corners H' j i (by simpa only [eq] using hq)
        (by simpa only [ep] using hp) (by simpa only [ep,eq,or_comm] using col)
  obtain ⟨π,norm⟩ := found
  exact ⟨π,S,decodeVertex f,norm⟩

theorem six_box_lower_bound : Bound := bound_of_normalization normalization_proved
theorem six_box_sharp : IsLeast feasible (7/8) := sharp_of_normalization normalization_proved
theorem six_box_balanced_lower_bound : BalancedBound := balanced_of_bound six_box_lower_bound

def balancedFeasible := {t : ℝ | ∃ b : Fin 6 → Brick, Partition b ∧
  (∀ i, vol (b i) ≤ 1/2) ∧ ∀ i, area (b i) ≤ t}

theorem six_box_balanced_sharp : IsLeast balancedFeasible (7/8) := by
  refine ⟨⟨witness,witness_partition,fun i => (witness_data i).2,
    fun i => (witness_data i).1.le⟩,?_⟩
  rintro t ⟨b,H,cap,h⟩
  obtain ⟨i,hi⟩ := six_box_balanced_lower_bound b H cap
  exact hi.trans (h i)

#print axioms normalization_proved
#print axioms six_box_lower_bound
#print axioms six_box_sharp
#print axioms six_box_balanced_lower_bound
#print axioms six_box_balanced_sharp

end Audit1087
