import Assembly
open MeasureTheory Set
noncomputable section

namespace Audit1087

def axisFun (s : CubeCorners.AxisOrder) : Fin 3 → Fin 3 := ![s.1,s.2.1,s.2.2]

theorem axisFun_inj {s : CubeCorners.AxisOrder} (h : s ∈ CubeCorners.axes) :
    Function.Injective (axisFun s) := by
  simp [CubeCorners.axes] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

noncomputable def axisPerm (s : CubeCorners.AxisOrder) (h : s ∈ CubeCorners.axes) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (axisFun s) ⟨axisFun_inj h,Finite.surjective_of_injective (axisFun_inj h)⟩

theorem make_bits (a b c : Bool) (k : Fin 3) :
    decodeVertex (CubeCorners.makeVertex a b c) k = ![a,b,c] k := by
  cases a <;> cases b <;> cases c <;> fin_cases k <;> rfl

theorem moved_bits (s : CubeCorners.AxisOrder) (f v : Fin 8) (k : Fin 3) :
    decodeVertex (CubeCorners.moveV s f v) k =
      xor (decodeVertex v (axisFun s k)) (decodeVertex f k) := by
  rcases s with ⟨a,b,c⟩
  unfold CubeCorners.moveV
  rw [make_bits]
  fin_cases k <;> rfl

theorem injective_moved_codes {s : CubeCorners.AxisOrder} (hs : s ∈ CubeCorners.axes) (f : Fin 8) :
    Function.Injective (CubeCorners.moveV s f) := by
  intro a b e
  have E : decodeVertex a = decodeVertex b := by
    funext k
    obtain ⟨j,rfl⟩ := (axisPerm s hs).surjective k
    change decodeVertex a (axisFun s j) = decodeVertex b (axisFun s j)
    have eq := congrArg (fun t => decodeVertex t j) e
    change decodeVertex (CubeCorners.moveV s f a) j = decodeVertex (CubeCorners.moveV s f b) j at eq
    rw [moved_bits,moved_bits] at eq
    cases h : decodeVertex f j <;> cases ha : decodeVertex a (axisFun s j) <;>
      cases hb : decodeVertex b (axisFun s j) <;> simp_all
  have eq := congrArg encodeVertex E
  simpa only [encode_decode] using eq

theorem moved_corner_mem {B : Brick} (g : legal B) {s : CubeCorners.AxisOrder}
    (hs : s ∈ CubeCorners.axes) (f v : Fin 8) :
    pt (decodeVertex (CubeCorners.moveV s f v)) ∈
       carrier (moved (axisPerm s hs) (decodeVertex f) B) ↔
    pt (decodeVertex v) ∈ carrier B := by
  let S := axisPerm s hs
  have gg : legal (moved S (decodeVertex f) B) := by
    intro k
    obtain ⟨h0,ht,h1⟩ := g (S k)
    cases e : decodeVertex f k <;> simp [moved,e] <;> exact ⟨by linarith,by linarith,by linarith⟩
  rw [corner_mem_endpoints gg,corner_mem_endpoints g]
  have local_iff (k : Fin 3) :
      (if decodeVertex (CubeCorners.moveV s f v) k then (moved S (decodeVertex f) B).hi k=1
        else (moved S (decodeVertex f) B).lo k=0) ↔
      (if decodeVertex v (S k) then B.hi (S k)=1 else B.lo (S k)=0) := by
    have bits := moved_bits s f v k
    change _ = xor (decodeVertex v (S k)) (decodeVertex f k) at bits
    rw [bits]
    cases e : decodeVertex f k <;> cases a : decodeVertex v (S k) <;>
      simp [moved,e,a] <;> constructor <;> intro h <;> linarith
  constructor
  · intro h k
    obtain ⟨j,rfl⟩ := S.surjective k
    exact (local_iff j).mp (h j)
  · intro h k
    exact (local_iff k).mpr (h (S k))

theorem coded_edge_orbit {e g : CubeCorners.Edge} (he : e ∈ CubeCorners.edges)
    (hg : g ∈ CubeCorners.edges) (hd : CubeCorners.disjoint e g = true) :
    ∃ s ∈ CubeCorners.axes, ∃ f : Fin 8,
       CubeCorners.canonical (CubeCorners.moveE s f e) (CubeCorners.moveE s f g) = true := by
  have h := List.all_eq_true.mp CubeCorners.allDisjointPairsNormalize e he
  have h' := List.all_eq_true.mp h g hg
  simp only [hd,Bool.not_true,Bool.false_or,CubeCorners.hasCanonicalImage,List.any_eq_true] at h'
  obtain ⟨s,hs,f,_,hc⟩ := h'
  exact ⟨s,hs,f,hc⟩

#print axioms moved_corner_mem
#print axioms coded_edge_orbit

end Audit1087
