import GeometricIncidence
import CornerOrbits419
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

def encodeVertex (v : Vertex) : CubeCorners.Vertex :=
  CubeCorners.makeVertex (v 0) (v 1) (v 2)

def decodeVertex (i : CubeCorners.Vertex) : Vertex := CubeCorners.bit i

theorem encode_decode (i : CubeCorners.Vertex) :
    encodeVertex (decodeVertex i) = i := by
  fin_cases i <;> rfl

theorem decode_encode (v : Vertex) : decodeVertex (encodeVertex v) = v := by
  funext k
  fin_cases k <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [encodeVertex,decodeVertex,h0,h1,h2] <;> rfl

theorem encoded_edge (v : Vertex) (k : Fin 3) (hk : v k=false) :
    (encodeVertex v,encodeVertex (Function.update v k true)) ∈ CubeCorners.edges := by
  fin_cases k <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [encodeVertex,Function.update_of_ne,h0,h1,h2] at hk ⊢ <;> decide

/-- Turn a real brick carrying two cube corners into a member of the 12-edge code. -/
theorem brick_has_coded_edge {B : Brick} (g : legal B) (h : vertices B = 2) :
    ∃ e ∈ CubeCorners.edges, ∀ i, pt (decodeVertex i) ∈ carrier B ↔ i=e.1 ∨ i=e.2 := by
  obtain ⟨k,v,hk,he⟩ := two_corners_are_edge g h
  refine ⟨_,encoded_edge v k hk,?_⟩
  intro i
  rw [he]
  constructor
  · intro eq
    cases e : decodeVertex i k
    · left
      have hv : decodeVertex i = v := by
        funext j; by_cases r : j=k
        · subst j; exact e.trans hk.symm
        · exact eq j r
      rw [← hv,encode_decode]
    · right
      have hv : decodeVertex i = Function.update v k true := by
        funext j; by_cases r : j=k
        · subst j; simpa using e
        · simpa [Function.update_of_ne r] using eq j r
      rw [← hv,encode_decode]
  · intro h' j hj
    rcases h' with e | e <;> dsimp at e
    · rw [e,decode_encode]
    · rw [e,decode_encode,Function.update_of_ne hj]

#print axioms encode_decode
#print axioms decode_encode
#print axioms brick_has_coded_edge

end Audit1087
