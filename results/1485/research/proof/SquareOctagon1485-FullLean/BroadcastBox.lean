import BroadcastPatterns
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
open scoped BigOperators
namespace Broadcast1485
open Port

def interval (r : ℕ) : Finset ℤ := Finset.Icc (-(r:ℤ)) (r:ℤ)
def box (r : ℕ) : Finset Location := (interval r).product (interval r)
def vertices (r : ℕ) : Finset Vertex := (box r).product Finset.univ

theorem interval_card (r : ℕ) : (interval r).card = 2*r+1 := by
  rw [interval,Int.card_Icc]
  omega

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^2 := by
  simp [box,interval_card,pow_two]

theorem port_card : Fintype.card Port = 4 := by decide
theorem vertices_card (r : ℕ) : (vertices r).card = 4*(2*r+1)^2 := by
  simp [vertices,box_card,port_card,Nat.mul_comm]

theorem box_nested {r s : ℕ} (h : r ≤ s) : box r ⊆ box s := by
  rintro ⟨x,y⟩ 
  simp [box,interval]
  omega

theorem box_stepped (r : ℕ) (p : Port) : (box r).image (fun l => step l p) ⊆ box (r+1) := by
  intro l hl
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp hl
  simp [box,interval] at hh
  cases p <;> simp [step,box,interval] <;> omega

theorem towers_in_vertices (T : Placement) (r : ℕ) :
    towerCount T (vertices r) = ∑ l ∈ box r, localTowers T l := by
  unfold towerCount vertices localTowers
  exact Finset.sum_product (box r) (Finset.univ : Finset Port) (fun v : Vertex => on (T v.1 v.2))

theorem towers_monotone (T : Placement) {a b : Finset Vertex} (h : a ⊆ b) :
    towerCount T a ≤ towerCount T b :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem box_broadcast3_lower (T : Placement) (H : covered3 T) (r : ℕ) :
    2*(2*r+1)^2 ≤ 3*towerCount T (vertices (r+1)) := by
  rw [towers_in_vertices,← box_card]
  exact finite_mark_bound T H (box r) (box (r+1)) (box_nested (by omega)) (box_stepped r)

theorem box_broadcast2_lower (T : Placement) (H : covered2 T) (r : ℕ) :
    2*(2*r+1)^2 ≤ towerCount T (vertices r) := by
  rw [towers_in_vertices,← box_card]
  have p := Finset.sum_le_sum (s:=box r) (fun l _ => two_tower_local_bound T H l)
  simpa [Nat.mul_comm] using p

theorem pair_box_count (r : ℕ) :
    towerCount oppositePair (vertices r) = 2*(2*r+1)^2 := by
  simp [towers_in_vertices,pair_local_count,box_card,Nat.mul_comm]

/-- A nonperiodic lower bound valid for any sequence of octagon-size patches
    between the inner and outer square arrays. -/
theorem patch_broadcast3_lower (T : Placement) (H : covered3 T) (r : ℕ)
    (P : Finset Vertex) (includeCore : vertices (r+1) ⊆ P) :
    2*(2*r+1)^2 ≤ 3*towerCount T P :=
  (box_broadcast3_lower T H r).trans (Nat.mul_le_mul_left _ (towers_monotone T includeCore))

#print axioms box_broadcast3_lower
#print axioms patch_broadcast3_lower
#print axioms box_broadcast2_lower
end Broadcast1485
