import Std
namespace Workings.Independent

abbrev Adj := Nat → Nat → Bool
def Independent (adj : Adj) (w : List Nat) : Prop :=
  ∀ a ∈ w, ∀ b ∈ w, adj a b = false

/-- Greedily match disjoint conflicting pairs. Every pair holds at most one choice. -/
def cover (adj : Adj) : Nat → List Nat → Nat
  | 0, l => l.length
  | _+1, [] => 0
  | n+1, x::xs =>
    match xs.find? (adj x) with
    | none => 1 + cover adj n xs
    | some y => 1 + cover adj n (xs.erase y)

private theorem erase_count (p : Nat → Bool) {l : List Nat} {y : Nat} (h : y ∈ l) :
    l.countP p = (l.erase y).countP p + (p y).toNat := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x=y
    · subst x; cases hp : p y <;> simp [hp]
    · have hy : y ∈ xs := by simpa [Ne.symm e] using h
      have := ih hy
      rw [List.erase_cons_tail (by simpa using e)]
      cases hp : p x <;> simp [hp] <;> omega

theorem cover_bound (adj : Adj) (p : Nat → Bool) (n : Nat) (l : List Nat)
    (safe : ∀ a ∈ l, ∀ b ∈ l, adj a b = true → p a = true → p b = false) :
    l.countP p ≤ cover adj n l := by
  induction n generalizing l with
  | zero => exact List.countP_le_length
  | succ n ih =>
    cases l with
    | nil => simp [cover]
    | cons x xs =>
      have hs : ∀ a ∈ xs, ∀ b ∈ xs, adj a b = true → p a = true → p b = false :=
        fun a ha b hb => safe a (by simp [ha]) b (by simp [hb])
      cases h : xs.find? (adj x) with
      | none =>
        have := ih xs hs
        cases hp : p x <;> simp [cover,h,hp] <;> omega
      | some y =>
        have hy := List.mem_of_find?_eq_some h
        have hxy := List.find?_some h
        have hcnt := erase_count p hy
        have hi := ih (xs.erase y) (fun a ha b hb => hs a (List.mem_of_mem_erase ha)
          b (List.mem_of_mem_erase hb))
        have cannot := safe x (by simp) y (by simp [hy]) hxy
        cases hx : p x <;> cases hh : p y <;>
          simp_all [cover] <;> omega

/-- Pick the vertex with the largest conflict neighborhood. -/
def pivot (adj : Adj) (l : List Nat) := l.foldl (fun best x =>
  let d := l.countP (adj x)
  if d > best.2 then (x,d) else best) (0,0)

/-- Returning true certifies absence. Exhausting fuel is inconclusive. -/
def refute (adj : Adj) (accept : List Nat → Bool) (target : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | n+1, l =>
    if !accept l || cover adj l.length l < target then true else
    let (x,d) := pivot adj l
    if d == 0 then false else
    refute adj accept target n (l.filter (fun y => !adj x y)) &&
    refute adj accept target n (l.filter (· != x))

theorem refute_sound (adj : Adj) (accept : List Nat → Bool) (target n : Nat)
    (mono : ∀ {w l : List Nat}, w.Sublist l → accept w = true → accept l = true)
    {w l : List Nat} (sub : w.Sublist l) (distinct : l.Nodup)
    (indep : Independent adj w) (enough : target ≤ w.length) (yes : accept w = true) :
    refute adj accept target n l = false := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    let p := fun x => decide (x ∈ w)
    have hin (x : Nat) : p x = true ↔ x ∈ w := by simp [p]
    have hw : w.countP p = w.length := List.countP_eq_length.mpr (fun x hx => (hin x).2 hx)
    have bound := cover_bound adj p l.length l (by
      intro a ha b hb bad pa
      cases h : p b with
      | false => rfl
      | true => simp [indep a ((hin a).mp pa) b ((hin b).mp h)] at bad)
    have hc := sub.countP_le (p:=p)
    have ok : ¬cover adj l.length l < target := by omega
    simp only [refute, mono sub yes, Bool.not_true, Bool.false_or, decide_eq_false ok,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · let x := (pivot adj l).1
      by_cases hx : x ∈ w
      · have keep : w.filter (fun y => !adj x y) = w :=
          List.filter_eq_self.mpr (fun y hy => by simp [indep x hx y hy])
        have hs := sub.filter (fun y => !adj x y)
        rw [keep] at hs
        have hh := ih hs (distinct.filter _)
        dsimp [x] at hh
        simp [hh]
      · have keep : w.filter (· != x) = w :=
          List.filter_eq_self.mpr (fun y hy => by
            have : y ≠ x := fun h => hx (h ▸ hy)
            simpa using this)
        have hs := sub.filter (· != x)
        rw [keep] at hs
        have hh := ih hs (distinct.filter _)
        dsimp [x] at hh
        simp [hh]

end Workings.Independent
