import WildWords
namespace Workings.Words

theorem pal_of_reverse {w : List Bool} (h : w.reverse=w) : Pal w := by
  match w with
  | [] => exact .nil
  | a::xs =>
    rcases List.eq_nil_or_concat xs with rfl | ⟨middle,b,eq⟩
    · exact .one _
    · simp only [List.concat_eq_append] at eq
      subst xs
      have hh : b :: (middle.reverse ++ [a]) = a :: (middle ++ [b]) := by
        simpa [List.reverse_cons,List.reverse_append] using h
      have head := (List.cons.inj hh).1
      subst b
      have hm := (List.cons.inj hh).2
      exact .wrap _ (pal_of_reverse (List.append_cancel_right hm))
termination_by w.length
decreasing_by simp_all [List.concat_eq_append] <;> omega

private theorem pal_of_indices {w : List Bool} (h : ∀ i<w.length, w[i]? = w[w.length-1-i]?) :
    Pal w := by
  apply pal_of_reverse
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_reverse]
  have eq := h i hi'
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega)] at eq
  exact (Option.some.inj eq).symm

/-- Reflection about the axis x ↦ a−x in the cyclic group of the word length. -/
def Reflected (w : List Bool) (a : Nat) :=
  a<w.length ∧ ∀ i<w.length, w[i]? = w[(w.length+a-i)%w.length]?

theorem reflection_splits {w a} (h : Reflected w a) :
    Pal (w.take (a+1)) ∧ Pal (w.drop (a+1)) := by
  obtain ⟨ha,h⟩ := h
  have len : (w.take (a+1)).length=a+1 := by simp; omega
  constructor
  · apply pal_of_indices
    intro i hi
    rw [len] at hi ⊢
    have h₁ : w.length+a-i = w.length+(a-i) := by omega
    have h₂ : a-i<w.length := by omega
    have r := h i (by omega)
    rw [h₁, Nat.add_mod_left, Nat.mod_eq_of_lt h₂] at r
    simp only [List.getElem?_take, if_pos hi, Nat.add_sub_cancel]
    simpa only [if_pos (by omega : a-i<a+1)] using r
  · apply pal_of_indices
    intro i hi
    simp only [List.length_drop] at hi ⊢
    rw [List.getElem?_drop,List.getElem?_drop]
    have r := h (a+1+i) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at r
    have offset : a + 1 + (w.length - (a+1) - 1 - i) = w.length + a - (a+1+i) := by omega
    rw [offset]; exact r

theorem noReflection {d w} (small : d<3) (hw : Word d false false false w)
    (a : Nat) : ¬Reflected w a := by
  intro yes
  obtain ⟨px,py⟩ := reflection_splits yes
  have split : Word d false false false (w.take (a+1) ++ w.drop (a+1)) := by simpa using hw
  have casesD : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases casesD with rfl|rfl|rfl
  · exact D0.noSplit split ⟨px,py⟩
  · exact D1.noSplit split ⟨px,py⟩
  · exact D2.noSplit split ⟨px,py⟩

#print axioms noReflection
end Workings.Words
