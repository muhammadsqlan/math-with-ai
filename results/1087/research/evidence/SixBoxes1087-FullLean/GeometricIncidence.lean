import SixBoxes1087
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

theorem corner_mem_endpoints {B : Brick} (g : legal B) (v : Vertex) :
    pt v ∈ carrier B ↔ ∀ k, (if v k then B.hi k = 1 else B.lo k = 0) := by
  constructor
  · intro h k
    have hl := h.1 k
    have hh := h.2 k
    obtain ⟨h0,ht,h1⟩ := g k
    cases e : v k <;> simp [pt,e] at hl hh ⊢ <;> linarith
  · intro h
    constructor <;> intro k <;>
      have hk := h k <;>
      obtain ⟨h0,ht,h1⟩ := g k <;>
      cases e : v k <;> simp [pt,e] at hk ⊢ <;> linarith

theorem everyAxis (p : Fin 3 → Prop) : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨a,b,c⟩ i; fin_cases i <;> assumption

/-- A positive-volume brick with exactly two cube corners owns precisely
    the two ends of one axis edge. -/
theorem two_corners_are_edge {B : Brick} (g : legal B) (h : vertices B = 2) :
    ∃ k : Fin 3, ∃ v : Vertex, v k = false ∧
      ∀ w : Vertex, pt w ∈ carrier B ↔ ∀ j, j ≠ k → w j = v j := by
  rw [vertices, end_formula g 0, end_formula g 1, end_formula g 2] at h
  by_cases h0 : B.lo 0 = 0 <;> by_cases h1 : B.hi 0 = 1 <;>
    by_cases h2 : B.lo 1 = 0 <;> by_cases h3 : B.hi 1 = 1 <;>
    by_cases h4 : B.lo 2 = 0 <;> by_cases h5 : B.hi 2 = 1 <;> norm_num [h0,h1,h2,h3,h4,h5] at h
  all_goals first
    | (refine ⟨0, ![false,false,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨0, ![false,false,true], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨0, ![false,true,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨0, ![false,true,true], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨1, ![false,false,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨1, ![false,false,true], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨1, ![true,false,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨1, ![true,false,true], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨2, ![false,false,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨2, ![false,true,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨2, ![true,false,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)
    | (refine ⟨2, ![true,true,false], rfl, ?_⟩; intro w; rw [corner_mem_endpoints g, everyAxis, everyAxis];
       simp [h0,h1,h2,h3,h4,h5, Matrix.cons_val]; done)

#print axioms corner_mem_endpoints
#print axioms two_corners_are_edge

end Audit1087
