import BroadcastBox
open scoped BigOperators
namespace Broadcast1485
open Port

/-- Ordered eight vertices of the octagon whose southwest small square is (x,y). -/
def octagon (x y : ℤ) : Finset Vertex :=
  {((x,y),E),((x+1,y),W),((x+1,y),N),((x+1,y+1),S),
    ((x+1,y+1),W),((x,y+1),E),((x,y+1),S),((x,y),N)}

def octagonLowerCorners (n : ℕ) : Finset Location :=
  (Finset.Icc (-(n:ℤ)) ((n:ℤ)-1)).product (Finset.Icc (-(n:ℤ)) ((n:ℤ)-1))

/-- Centered patch consisting of 2n by 2n octagons, with the central small square at (0,0). -/
def octagonPatch (n : ℕ) : Finset Vertex :=
  (octagonLowerCorners n).biUnion fun l => octagon l.1 l.2

theorem patch_inside (n : ℕ) : octagonPatch n ⊆ vertices n := by
  rintro ⟨⟨x,y⟩,p⟩ h
  obtain ⟨⟨u,v⟩,hu,hp⟩ := Finset.mem_biUnion.mp h
  simp [octagonLowerCorners] at hu
  simp [octagon,Prod.mk.injEq,Finset.mem_insert,Finset.mem_singleton] at hp
  simp [vertices,box,interval]
  rcases hp with h|h|h|h|h|h|h|h <;> omega

theorem core_in_patch (n : ℕ) (hn : 1≤n) : vertices (n-1) ⊆ octagonPatch n := by
  rintro ⟨⟨x,y⟩,p⟩ h
  simp [vertices,box,interval] at h
  simp only [octagonPatch,Finset.mem_biUnion]
  cases p
  · refine ⟨(x,y),?_,?_⟩
    · simp [octagonLowerCorners]; omega
    · simp [octagon]
  · refine ⟨(x,y),?_,?_⟩
    · simp [octagonLowerCorners]; omega
    · simp [octagon]
  · refine ⟨(x-1,y-1),?_,?_⟩
    · simp [octagonLowerCorners]; omega
    · simp [octagon]
  · refine ⟨(x-1,y-1),?_,?_⟩
    · simp [octagonLowerCorners]; omega
    · simp [octagon]

theorem octagon_card_lower (n : ℕ) (hn : 1≤n) :
    4*(2*(n-1)+1)^2 ≤ (octagonPatch n).card := by
  rw [← vertices_card]; exact Finset.card_le_card (core_in_patch n hn)

theorem octagon_card_upper (n : ℕ) :
    (octagonPatch n).card ≤ 4*(2*n+1)^2 := by
  rw [← vertices_card]; exact Finset.card_le_card (patch_inside n)

theorem octagon_3_lower (T : Placement) (H : covered3 T) (n : ℕ) (hn : 2≤n) :
    2*(2*(n-2)+1)^2 ≤ 3*towerCount T (octagonPatch n) := by
  apply patch_broadcast3_lower T H (n-2)
  rw [show n-2+1=n-1 by omega]
  exact core_in_patch n (by omega)

theorem octagon_2_lower (T : Placement) (H : covered2 T) (n : ℕ) (hn : 1≤n) :
    2*(2*(n-1)+1)^2 ≤ towerCount T (octagonPatch n) :=
  (box_broadcast2_lower T H (n-1)).trans (towers_monotone T (core_in_patch n hn))

#print axioms patch_inside
#print axioms core_in_patch
#print axioms octagon_3_lower
end Broadcast1485
