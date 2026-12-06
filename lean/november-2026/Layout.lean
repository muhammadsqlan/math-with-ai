import Reflections
namespace Workings.Words

/-- The first block label is 0. Ordinary triples get successive positive labels.
    The two extra tail labels, when needed, follow the ordinary labels. -/
def tailLayout (d baseLabel prev a b : Nat) :=
  if d=0 then [baseLabel,a,prev,baseLabel,a,b,a,b,b]
  else if d=1 then [baseLabel,baseLabel,prev,baseLabel] else [baseLabel,baseLabel,prev,baseLabel,baseLabel]
def layout (d : Nat) (extraA extraB : Nat) : Nat → List Nat → List Nat
  | prev, [] => tailLayout d 0 prev extraA extraB
  | prev, u::us => [u,u,prev] ++ layout d extraA extraB u us

def cyclicBlocks (d k : Nat) :=
  layout d (k+1) (k+2) 0 ((List.range k).map (·+1))

private theorem suffix_mem (d : Nat) (small : d<3) (bits : Nat → Bool)
    (zero : bits 0 = false) (p a b : Nat) (seen odd : Bool) (parity : odd=(d==1))
    (selected : seen=true ∨ true ∈ (tailLayout d 0 p a b).map bits)
    (remember : bits p=true → seen=true) :
    (tailLayout d 0 p a b).map bits ∈ tails d (bits p) seen odd := by
  have e : d=0 ∨ d=1 ∨ d=2 := by omega
  subst odd
  rcases e with rfl|rfl|rfl <;>
    cases hp : bits p <;> cases ha : bits a <;> cases hb : bits b <;>
    cases seen <;> simp_all [tailLayout,tails]

private def flip : Bool → Nat → Bool
  | o, 0 => o
  | o, k+1 => flip (!o) k

private theorem atEnd (o : Bool) (k : Nat) :
    flip o k = (if k%2=0 then o else !o) := by
  induction k generalizing o with
  | zero => simp [flip]
  | succ k ih =>
    simp only [flip,ih]
    by_cases even : k%2=0
    · have odd : (k+1)%2≠0 := by omega
      simp [even,odd]
    · have odd : (k+1)%2=0 := by omega
      simp [even,odd]

private theorem layoutWord (d : Nat) (small : d<3) (bits : Nat → Bool) (zero : bits 0=false)
    (a b : Nat) (us : List Nat) (p : Nat) (seen odd : Bool)
    (parity : flip odd us.length = (d==1))
    (selected : seen=true ∨ true ∈ (layout d a b p us).map bits)
    (remember : bits p=true → seen=true) :
    Word d (bits p) seen odd ((layout d a b p us).map bits) := by
  induction us generalizing p seen odd with
  | nil => exact .tail (suffix_mem d small bits zero _ _ _ _ _ parity selected remember)
  | cons u us ih =>
    rw [layout,List.map_append]
    apply Word.more
    apply ih _ _ _ parity
    · simp only [layout,List.map_append,List.map_cons,List.map_nil,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] at selected
      rcases selected with h | (h|h|h) | h
      · simp [h]
      · simp [←h]
      · simp [←h]
      · simp [remember h.symm]
      · exact Or.inr h
    · intro h; simp [h]

/-- Every nonempty block union omitting block 0 in the explicit odd layout
    breaks every reflection, at every length. -/
theorem layout_breaks_reflections {d k : Nat} (small : d<3)
    (oddLength : (3*k + (if d=0 then 9 else 3+d))%2 = 1)
    (bits : Nat → Bool) (zero : bits 0=false)
    (nonempty : true ∈ (cyclicBlocks d k).map bits) (a : Nat) :
    ¬Reflected ((cyclicBlocks d k).map bits) a := by
  have parity : flip false ((List.range k).map (·+1)).length = (d==1) := by
    simp only [List.length_map,List.length_range,atEnd]
    have e : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases e with rfl|rfl|rfl <;> simp_all <;> omega
  have w := layoutWord d small bits zero (k+1) (k+2) ((List.range k).map (·+1))
    0 false false parity (Or.inr nonempty) (by simp [zero])
  rw [zero] at w
  exact noReflection small w a

theorem nonconstant_layout_breaks_reflections {d k : Nat} (small : d<3)
    (oddLength : (3*k + (if d=0 then 9 else 3+d))%2 = 1)
    (bits : Nat → Bool) (someTrue : true ∈ (cyclicBlocks d k).map bits)
    (someFalse : false ∈ (cyclicBlocks d k).map bits) (a : Nat) :
    ¬Reflected ((cyclicBlocks d k).map bits) a := by
  cases z : bits 0 with
  | false => exact layout_breaks_reflections small oddLength bits z someTrue a
  | true =>
    let inv := fun i => !(bits i)
    have present : true ∈ (cyclicBlocks d k).map inv := by
      obtain ⟨x,hx,hf⟩ := List.mem_map.mp someFalse
      exact List.mem_map.mpr ⟨x,hx,by simp [inv,hf]⟩
    apply fun h => layout_breaks_reflections small oddLength inv (by simp [inv,z]) present a ?_
    obtain ⟨ha,h⟩ := h
    constructor
    · simpa using ha
    · intro i hi
      have hi' : i < ((cyclicBlocks d k).map bits).length := by simpa using hi
      have eq := congrArg (Option.map Bool.not) (h i hi')
      simpa [inv,List.getElem?_map,Option.map_map,Function.comp_def] using eq

#print axioms nonconstant_layout_breaks_reflections
end Workings.Words
