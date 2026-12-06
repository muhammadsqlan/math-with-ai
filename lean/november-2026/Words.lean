import Std
namespace Workings.Words

inductive Pal {α : Type} : List α → Prop
  | nil : Pal []
  | one (a : α) : Pal [a]
  | wrap (a : α) {w : List α} : Pal w → Pal (a :: (w ++ [a]))

abbrev Edge (S : Type) := S × Bool × S

inductive Run {S : Type} (E : List (Edge S)) : S → List Bool → S → Prop
  | nil (s) : Run E s [] s
  | cons {s a u w t} : (s,a,u) ∈ E → Run E u w t → Run E s (a::w) t

theorem join {S E} {s t u : S} {x y} (hx : Run E s x t) (hy : Run E t y u) :
    Run E s (x++y) u := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h (ih hy)

theorem cut {S E} {s t : S} {x y} (h : Run E s (x++y) t) :
    ∃ u, Run E s x u ∧ Run E u y t := by
  induction x generalizing s with
  | nil => exact ⟨s,.nil _,h⟩
  | cons a x ih =>
    cases h with
    | cons he hr => obtain ⟨u,h₁,h₂⟩ := ih hr; exact ⟨u,.cons he h₁,h₂⟩

def walk {S} [DecidableEq S] (E : List (Edge S)) (s : S) : List Bool → S → Bool
  | [], t => s == t
  | b::xs, t => E.any (fun (u,a,v) => s == u && b == a && walk E v xs t)

theorem walk_sound {S} [DecidableEq S] {E} {s t : S} {w}
    (h : walk E s w t = true) : Run E s w t := by
  induction w generalizing s with
  | nil => simp [walk] at h; exact h ▸ .nil s
  | cons a w ih =>
    obtain ⟨⟨u,b,v⟩,he,h'⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at h'
    obtain ⟨⟨rfl,rfl⟩,hw⟩ := h'
    exact .cons he (ih hw)

structure Invariant {S} (E : List (Edge S)) (R : S → S → Bool) (s t : S) : Prop where
  diag : ∀ x, R x x = true
  single : ∀ e ∈ E, R e.1 e.2.2 = true
  wrap : ∀ e ∈ E, ∀ f ∈ E, e.2.1 = f.2.1 → R e.2.2 f.1 = true → R e.1 f.2.2 = true
  disjoint : ∀ u, ¬(R s u = true ∧ R u t = true)

theorem pal_related {S E R} {s t u v : S} (I : Invariant E R s t)
    {w} (hp : Pal w) (h : Run E u w v) : R u v = true := by
  induction hp generalizing u v with
  | nil => cases h; exact I.diag _
  | one a =>
    cases h with
    | cons he hr => cases hr; exact I.single _ he
  | wrap a hp ih =>
    cases h with
    | cons he hr =>
      obtain ⟨m,hw,ht⟩ := cut hr
      cases ht with
      | cons hf hn => cases hn; exact I.wrap _ he _ hf rfl (ih hw)

def tails (d : Nat) (prev seen odd : Bool) : List (List Bool) := Id.run do
  if odd != (d == 1) then return []
  if d == 0 then
    return ([false,true].flatMap fun a => [false,true].filterMap fun b =>
      if seen || a || b then some [false,a,prev,false,a,b,a,b,b] else none)
  if !seen then return []
  return [if d == 1 then [false,false,prev,false] else [false,false,prev,false,false]]

/-- Membership strings with the block containing vertex 2 omitted. -/
inductive Word (d : Nat) : Bool → Bool → Bool → List Bool → Prop
  | tail {p s o w} : w ∈ tails d p s o → Word d p s o w
  | more {p s o b w} : Word d b (s || b) (!o) w → Word d p s o ([b,b,p]++w)

theorem words_run {S} [DecidableEq S] {d E} {core : Bool → Bool → Bool → S} {endState}
    (chunk : ∀ p s o b, walk E (core p s o) [b,b,p] (core b (s||b) (!o)) = true)
    (last : ∀ p s o, (tails d p s o).all (fun w => walk E (core p s o) w endState) = true)
    {p s o w} (hw : Word d p s o w) : Run E (core p s o) w endState := by
  induction hw with
  | tail h => exact walk_sound ((List.all_eq_true.mp (last _ _ _)) _ h)
  | more _ ih => exact join (walk_sound (chunk _ _ _ _)) ih

theorem exclude {S} [DecidableEq S] {d E R} {core : Bool → Bool → Bool → S} {t}
    (hc : ∀ p s o b, walk E (core p s o) [b,b,p] (core b (s||b) (!o)) = true)
    (hl : ∀ p s o, (tails d p s o).all (fun w => walk E (core p s o) w t) = true)
    (I : Invariant E R (core false false false) t)
    {x y} (h : Word d false false false (x++y)) : ¬(Pal x ∧ Pal y) := by
  obtain ⟨u,hx,hy⟩ := cut (words_run hc hl h)
  intro ⟨px,py⟩
  exact I.disjoint u ⟨pal_related I px hx, pal_related I py hy⟩

end Workings.Words
