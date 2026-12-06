import CodedEdgeBridge
import NormalizeEndpoints
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

theorem one_or_two_from_counts {b : Fin 6 → Brick}
    (h₁ : (∑ i, flag (vertices (b i)=1)) = 4)
    (h₂ : (∑ i, flag (vertices (b i)=2)) = 2) (i : Fin 6) :
    vertices (b i)=1 ∨ vertices (b i)=2 := by
  classical
  have dis (j : Fin 6) : flag (vertices (b j)=1) + flag (vertices (b j)=2) ≤ 1 := by
    unfold flag; split_ifs <;> omega
  have hs : (∑ j, (flag (vertices (b j)=1) + flag (vertices (b j)=2))) = ∑ _ : Fin 6, (1:ℕ) := by
    rw [Finset.sum_add_distrib,h₁,h₂]; decide
  have h := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
    (f:=fun j : Fin 6 => flag (vertices (b j)=1) + flag (vertices (b j)=2))
    (g:=fun _ => 1) (fun j _ => dis j)).mp hs i (Finset.mem_univ i)
  by_cases h1 : vertices (b i)=1
  · exact Or.inl h1
  · by_cases h2 : vertices (b i)=2
    · exact Or.inr h2
    · simp [flag,h1,h2] at h

theorem only_one_corner {B : Brick} (g : legal B) (h : vertices B = 1)
    {u v : Vertex} (hu : pt u ∈ carrier B) (hv : pt v ∈ carrier B) :
    u=v := by
  have g0 (k : Fin 3) : 1 ≤ ends B k := by
    have hh := (corner_mem_endpoints g u).mp hu k
    rw [end_formula g k]
    cases e : u k <;> simp [e] at hh <;> simp [hh]
  funext k
  by_contra he
  have hh := (corner_mem_endpoints g u).mp hu k
  have hh' := (corner_mem_endpoints g v).mp hv k
  have g1 : 2 ≤ ends B k := by
    rw [end_formula g k]
    cases e : u k <;> cases e' : v k <;> simp_all
  have contra : 2 ≤ vertices B := by
    unfold vertices
    fin_cases k
    · exact (by decide : 2 ≤ 2*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul g1 (g0 1)) (g0 2))
    · exact (by decide : 2 ≤ 1*2*1).trans (Nat.mul_le_mul (Nat.mul_le_mul (g0 0) g1) (g0 2))
    · exact (by decide : 2 ≤ 1*1*2).trans (Nat.mul_le_mul (Nat.mul_le_mul (g0 0) (g0 1)) g1)
  omega

theorem choose_two_edge_boxes {b : Fin 6 → Brick}
    (h₂ : (∑ i, flag (vertices (b i)=2)) = 2) :
    ∃ i j : Fin 6, i ≠ j ∧ vertices (b i)=2 ∧ vertices (b j)=2 ∧
      ∀ k : Fin 6, vertices (b k)=2 → k=i ∨ k=j := by
  classical
  let F := Finset.univ.filter (fun k : Fin 6 => vertices (b k)=2)
  have hadd : F.card = 2 := by
    dsimp only [F]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun k _ => by unfold flag; split_ifs <;> rfl).trans h₂
  obtain ⟨i,j,hij,eq⟩ := Finset.card_eq_two.mp hadd
  have mm (k : Fin 6) : vertices (b k)=2 ↔ k=i ∨ k=j := by
    have t : k ∈ F ↔ k=i ∨ k=j := by rw [eq]; simp
    simpa [F] using t
  exact ⟨i,j,hij,(mm i).mpr (Or.inl rfl),(mm j).mpr (Or.inr rfl),fun k => (mm k).mp⟩

#print axioms one_or_two_from_counts
#print axioms only_one_corner
#print axioms choose_two_edge_boxes

end Audit1087
