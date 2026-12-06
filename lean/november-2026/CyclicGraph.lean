import Layout
namespace Workings.CyclicGraph
open Workings.Words

/-- A star in each block, rooted at its first occurrence in the layout. -/
def forest (blocks : List Nat) : List (Nat × Nat) :=
  (List.range blocks.length).filterMap fun i =>
    let r := blocks.idxOf blocks[i]!
    if r=i then none else some (r,i)

def ColorClosed (n a : Nat) (cut : Nat → Bool) : Prop :=
  ∀ i<n, cut i = cut ((n+a-i)%n)

theorem every_color_connected {d k : Nat} (small : d<3)
    (oddLength : (3*k + (if d=0 then 9 else 3+d))%2 = 1)
    (a : Nat) (axis : a < (cyclicBlocks d k).length) (cut : Nat → Bool)
    (color : ColorClosed (cyclicBlocks d k).length a cut)
    (stars : ∀ e ∈ forest (cyclicBlocks d k), cut e.1 = cut e.2) :
    ∀ i<(cyclicBlocks d k).length, ∀ j<(cyclicBlocks d k).length, cut i = cut j := by
  let blocks := cyclicBlocks d k
  let bits := fun b => cut (blocks.idxOf b)
  have incident (i : Nat) (hi : i<blocks.length) : bits blocks[i]! = cut i := by
    by_cases h : blocks.idxOf blocks[i]! = i
    · exact congrArg cut h
    · apply stars (blocks.idxOf blocks[i]!,i)
      apply List.mem_filterMap.mpr
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      change (if blocks.idxOf blocks[i]! = i then none else some (blocks.idxOf blocks[i]!,i)) = _
      rw [if_neg h]
  have value (i : Nat) (hi : i<blocks.length) : (blocks.map bits)[i]? = some (cut i) := by
    rw [List.getElem?_map,List.getElem?_eq_getElem hi]
    simpa [getElem!_pos,hi] using congrArg some (incident i hi)
  have reflection : Reflected (blocks.map bits) a := by
    refine ⟨by simpa [blocks] using axis,?_⟩
    intro i hi
    simp only [List.length_map] at hi ⊢
    have bound : (blocks.length+a-i)%blocks.length < blocks.length := Nat.mod_lt _ (by omega)
    rw [value i hi,value _ bound]
    exact congrArg some (color i hi)
  have member (i : Nat) (hi : i<blocks.length) : cut i ∈ blocks.map bits :=
    List.mem_map.mpr ⟨blocks[i]!,by simp [getElem!_pos,hi],
      incident i hi⟩
  intro i hi j hj
  cases ei : cut i <;> cases ej : cut j
  · rfl
  · exact False.elim (nonconstant_layout_breaks_reflections small oddLength bits
      (ej ▸ member j hj) (ei ▸ member i hi) a reflection)
  · exact False.elim (nonconstant_layout_breaks_reflections small oddLength bits
      (ei ▸ member i hi) (ej ▸ member j hj) a reflection)
  · rfl

#print axioms every_color_connected
end Workings.CyclicGraph
