import AxisSymmetry
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

abbrev onEdge (v : Fin 8) (e : CubeCorners.Edge) := v=e.1 ∨ v=e.2
def holdsCorner (b : Fin 6 → Brick) (v : Fin 8) (i : Fin 6) :=
  pt (decodeVertex v) ∈ carrier (b i)

def owner {b : Fin 6 → Brick} (H : Partition b) (v : Fin 8) : Fin 6 :=
  Classical.choose (corner_owner H (decodeVertex v))

theorem owner_mem {b : Fin 6 → Brick} (H : Partition b) (v : Fin 8) :
    holdsCorner b v (owner H v) := (Classical.choose_spec (corner_owner H _) ).1

theorem owner_eq_iff {b : Fin 6 → Brick} (H : Partition b) (v : Fin 8) (i : Fin 6) :
    owner H v = i ↔ holdsCorner b v i := by
  constructor
  · intro h; rw [← h]; exact owner_mem H v
  · intro h; exact (corner_owner H _).unique (owner_mem H v) h

theorem owner_rep_inj {b : Fin 6 → Brick} (H : Partition b) {p q : CubeCorners.Edge}
    (r : Fin 6 → Fin 8)
    (rInj : Function.Injective r)
    (singleRep : ∀ i j, i ≠ j → ¬(onEdge (r i) p ∧ onEdge (r j) p)
                      ∧ ¬(onEdge (r i) q ∧ onEdge (r j) q))
    (col : ∀ x y, owner H x = owner H y → x ≠ y →
      (onEdge x p ∧ onEdge y p) ∨ (onEdge x q ∧ onEdge y q)) :
    Function.Injective (fun i => owner H (r i)) := by
  intro i j e
  by_cases h : i=j
  · exact h
  · exact ((col (r i) (r j) e (rInj.ne h)).elim (singleRep i j h).1 (singleRep i j h).2).elim

theorem mem_relabel_pt {b : Fin 6 → Brick} (H : Partition b) (π : Equiv.Perm (Fin 6))
    (i : Fin 6) (v : Fin 8) (h : owner H v = π i) :
    pt (decodeVertex v) ∈ carrier (b (π i)) := (owner_eq_iff H v (π i)).mp h


theorem diagonal_from_corners {b : Fin 6 → Brick} (H : Partition b) (i j : Fin 6)
    (hi : ∀ x, holdsCorner b x i ↔ onEdge x (CubeCorners.diagonal).1)
    (hj : ∀ x, holdsCorner b x j ↔ onEdge x (CubeCorners.diagonal).2)
    (co : ∀ x y, owner H x = owner H y → x ≠ y →
      (onEdge x (CubeCorners.diagonal).1 ∧ onEdge y (CubeCorners.diagonal).1) ∨
      (onEdge x (CubeCorners.diagonal).2 ∧ onEdge y (CubeCorners.diagonal).2)) :
    ∃ π : Equiv.Perm (Fin 6), Normal (fun k => b (π k)) := by
  let r : Fin 6 → Fin 8 := ![0,3,2,6,1,5]
  have rd : Function.Injective r := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have rs : ∀ a b, a ≠ b → ¬(onEdge (r a) (CubeCorners.diagonal).1 ∧ onEdge (r b) (CubeCorners.diagonal).1)
      ∧ ¬(onEdge (r a) (CubeCorners.diagonal).2 ∧ onEdge (r b) (CubeCorners.diagonal).2) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let R := fun k => owner H (r k)
  have ri : Function.Injective R := owner_rep_inj H r rd rs co
  let π := Equiv.ofBijective R ⟨ri,Finite.surjective_of_injective ri⟩
  refine ⟨π, diagonal_endpoints (by
    simpa only [moved, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte] using
      partition_moved H π (Equiv.refl _) (fun _ => false))
    (fun k => ⟨decodeVertex (r k), owner_mem H (r k)⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have cv : pt (decodeVertex (0:Fin 8)) = ![(0:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (0:Fin 8)
  · have cv : pt (decodeVertex (1:Fin 8)) = ![(0:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (1:Fin 8)
  · have cv : pt (decodeVertex (2:Fin 8)) = ![(0:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (2:Fin 8)
  · have cv : pt (decodeVertex (3:Fin 8)) = ![(0:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (3:Fin 8)
  · have cv : pt (decodeVertex (4:Fin 8)) = ![(1:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (0:Fin 8) = i :=
      (owner_eq_iff H _ _).mpr ((hi _).mpr (by decide))
    have hh : holdsCorner b (4:Fin 8) (π 0) := by
      change holdsCorner b (4:Fin 8) (owner H (0:Fin 8))
      rw [hown]; exact (hi _).mpr (by decide)
    exact hh
  · have cv : pt (decodeVertex (5:Fin 8)) = ![(1:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (5:Fin 8)
  · have cv : pt (decodeVertex (6:Fin 8)) = ![(1:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (6:Fin 8)
  · have cv : pt (decodeVertex (7:Fin 8)) = ![(1:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (3:Fin 8) = j :=
      (owner_eq_iff H _ _).mpr ((hj _).mpr (by decide))
    have hh : holdsCorner b (7:Fin 8) (π 1) := by
      change holdsCorner b (7:Fin 8) (owner H (3:Fin 8))
      rw [hown]; exact (hj _).mpr (by decide)
    exact hh

#print axioms diagonal_from_corners

theorem adjacent_from_corners {b : Fin 6 → Brick} (H : Partition b) (i j : Fin 6)
    (hi : ∀ x, holdsCorner b x i ↔ onEdge x (CubeCorners.adjacent).1)
    (hj : ∀ x, holdsCorner b x j ↔ onEdge x (CubeCorners.adjacent).2)
    (co : ∀ x y, owner H x = owner H y → x ≠ y →
      (onEdge x (CubeCorners.adjacent).1 ∧ onEdge y (CubeCorners.adjacent).1) ∨
      (onEdge x (CubeCorners.adjacent).2 ∧ onEdge y (CubeCorners.adjacent).2)) :
    ∃ π : Equiv.Perm (Fin 6), Normal (fun k => b (π k)) := by
  let r : Fin 6 → Fin 8 := ![0,2,1,5,3,7]
  have rd : Function.Injective r := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have rs : ∀ a b, a ≠ b → ¬(onEdge (r a) (CubeCorners.adjacent).1 ∧ onEdge (r b) (CubeCorners.adjacent).1)
      ∧ ¬(onEdge (r a) (CubeCorners.adjacent).2 ∧ onEdge (r b) (CubeCorners.adjacent).2) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let R := fun k => owner H (r k)
  have ri : Function.Injective R := owner_rep_inj H r rd rs co
  let π := Equiv.ofBijective R ⟨ri,Finite.surjective_of_injective ri⟩
  refine ⟨π, adjacent_endpoints (by
    simpa only [moved, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte] using
      partition_moved H π (Equiv.refl _) (fun _ => false))
    (fun k => ⟨decodeVertex (r k), owner_mem H (r k)⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have cv : pt (decodeVertex (0:Fin 8)) = ![(0:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (0:Fin 8)
  · have cv : pt (decodeVertex (1:Fin 8)) = ![(0:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (1:Fin 8)
  · have cv : pt (decodeVertex (2:Fin 8)) = ![(0:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (2:Fin 8)
  · have cv : pt (decodeVertex (3:Fin 8)) = ![(0:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (3:Fin 8)
  · have cv : pt (decodeVertex (4:Fin 8)) = ![(1:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (0:Fin 8) = i :=
      (owner_eq_iff H _ _).mpr ((hi _).mpr (by decide))
    have hh : holdsCorner b (4:Fin 8) (π 0) := by
      change holdsCorner b (4:Fin 8) (owner H (0:Fin 8))
      rw [hown]; exact (hi _).mpr (by decide)
    exact hh
  · have cv : pt (decodeVertex (5:Fin 8)) = ![(1:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (5:Fin 8)
  · have cv : pt (decodeVertex (6:Fin 8)) = ![(1:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (2:Fin 8) = j :=
      (owner_eq_iff H _ _).mpr ((hj _).mpr (by decide))
    have hh : holdsCorner b (6:Fin 8) (π 1) := by
      change holdsCorner b (6:Fin 8) (owner H (2:Fin 8))
      rw [hown]; exact (hj _).mpr (by decide)
    exact hh
  · have cv : pt (decodeVertex (7:Fin 8)) = ![(1:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (7:Fin 8)

#print axioms adjacent_from_corners

theorem perpendicular_from_corners {b : Fin 6 → Brick} (H : Partition b) (i j : Fin 6)
    (hi : ∀ x, holdsCorner b x i ↔ onEdge x (CubeCorners.perpendicular).1)
    (hj : ∀ x, holdsCorner b x j ↔ onEdge x (CubeCorners.perpendicular).2)
    (co : ∀ x y, owner H x = owner H y → x ≠ y →
      (onEdge x (CubeCorners.perpendicular).1 ∧ onEdge y (CubeCorners.perpendicular).1) ∨
      (onEdge x (CubeCorners.perpendicular).2 ∧ onEdge y (CubeCorners.perpendicular).2)) :
    ∃ π : Equiv.Perm (Fin 6), Normal (fun k => b (π k)) := by
  let r : Fin 6 → Fin 8 := ![1,0,3,7,4,6]
  have rd : Function.Injective r := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have rs : ∀ a b, a ≠ b → ¬(onEdge (r a) (CubeCorners.perpendicular).1 ∧ onEdge (r b) (CubeCorners.perpendicular).1)
      ∧ ¬(onEdge (r a) (CubeCorners.perpendicular).2 ∧ onEdge (r b) (CubeCorners.perpendicular).2) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let R := fun k => owner H (r k)
  have ri : Function.Injective R := owner_rep_inj H r rd rs co
  let π := Equiv.ofBijective R ⟨ri,Finite.surjective_of_injective ri⟩
  refine ⟨π, skewLayout_endpoints (by
    simpa only [moved, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte] using
      partition_moved H π (Equiv.refl _) (fun _ => false))
    (fun k => ⟨decodeVertex (r k), owner_mem H (r k)⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have cv : pt (decodeVertex (0:Fin 8)) = ![(0:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (0:Fin 8)
  · have cv : pt (decodeVertex (1:Fin 8)) = ![(0:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (1:Fin 8)
  · have cv : pt (decodeVertex (2:Fin 8)) = ![(0:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (0:Fin 8) = j :=
      (owner_eq_iff H _ _).mpr ((hj _).mpr (by decide))
    have hh : holdsCorner b (2:Fin 8) (π 1) := by
      change holdsCorner b (2:Fin 8) (owner H (0:Fin 8))
      rw [hown]; exact (hj _).mpr (by decide)
    exact hh
  · have cv : pt (decodeVertex (3:Fin 8)) = ![(0:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (3:Fin 8)
  · have cv : pt (decodeVertex (4:Fin 8)) = ![(1:ℝ),0,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (4:Fin 8)
  · have cv : pt (decodeVertex (5:Fin 8)) = ![(1:ℝ),0,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    have hown : owner H (1:Fin 8) = i :=
      (owner_eq_iff H _ _).mpr ((hi _).mpr (by decide))
    have hh : holdsCorner b (5:Fin 8) (π 0) := by
      change holdsCorner b (5:Fin 8) (owner H (1:Fin 8))
      rw [hown]; exact (hi _).mpr (by decide)
    exact hh
  · have cv : pt (decodeVertex (6:Fin 8)) = ![(1:ℝ),1,0] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (6:Fin 8)
  · have cv : pt (decodeVertex (7:Fin 8)) = ![(1:ℝ),1,1] := by
      funext k; fin_cases k <;> rfl
    rw [← cv]
    exact owner_mem H (7:Fin 8)

#print axioms perpendicular_from_corners

end Audit1087
