import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find

namespace Zebra1365

abbrev Square := Fin 9 × Fin 15

/-- The original (2,3)-knight on a 9-row, 15-column board. -/
def Jump (a b : Square) : Prop :=
  let dr := ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs
  let dc := ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs
  (dr = 2 ∧ dc = 3) ∨ (dr = 3 ∧ dc = 2)

instance (a b : Square) : Decidable (Jump a b) := by unfold Jump; infer_instance

/-- Parity of zero-indexed row plus column agrees with one-indexed parity. -/
def color (a : Square) : ℕ := (a.1.val + a.2.val) % 2
def minority (a : Square) : Prop := color a = 1
instance : DecidablePred minority := fun _ => by unfold minority; infer_instance

def inX (a : Square) : Prop :=
  let r := a.1.val + 1
  let c := a.2.val + 1
  ((r ∈ [1,3,7,9]) ∧ c ∈ [2,8,14]) ∨ ((r ∈ [2,8]) ∧ c ∈ [1,3,7,9,13,15])

def inN (a : Square) : Prop :=
  let r := a.1.val + 1
  let c := a.2.val + 1
  ((r ∈ [1,3,7,9]) ∧ c ∈ [5,11]) ∨ ((r ∈ [4,6]) ∧ c ∈ [4,6,10,12]) ∨
  (r = 5 ∧ c ∈ [1,3,5,7,9,11,13,15])

instance : DecidablePred inX := fun _ => by unfold inX; infer_instance
instance : DecidablePred inN := fun _ => by unfold inN; infer_instance

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem card_X : Fintype.card {a : Square // inX a} = 24 := by decide
theorem card_N : Fintype.card {a : Square // inN a} = 24 := by decide
theorem card_minority : Fintype.card {a : Square // minority a} = 67 := by decide

theorem X_minority : ∀ a, inX a → minority a := by decide
theorem neighbors_X : ∀ a b, inX a → Jump a b → inN b := by decide
theorem neighbors_X_complete : ∀ b, inN b → ∃ a, inX a ∧ Jump a b := by decide
theorem jump_symm (a b : Square) (h : Jump a b) : Jump b a := by
  unfold Jump at *
  simp only [Int.natAbs_eq_iff, Int.reduceNeg] at *
  rcases h with ⟨p|p,q|q⟩|⟨p|p,q|q⟩
  all_goals first | (left; constructor <;> omega) | (right; constructor <;> omega)

theorem jump_color {a b} (hj : Jump a b) : color b = (color a + 1) % 2 := by
  unfold Jump at hj
  simp only [Int.natAbs_eq_iff, Int.reduceNeg] at hj
  unfold color
  rcases hj with ⟨p|p,q|q⟩|⟨p|p,q|q⟩ <;> omega

/-- A spanning path labels the board bijectively by visit index and takes legal jumps. -/
def IsTour (p : Fin 135 ≃ Square) : Prop :=
  ∀ (i : ℕ) (hi : i+1 < 135), Jump (p ⟨i, by omega⟩) (p ⟨i+1, hi⟩)

theorem alternating (p : Fin 135 ≃ Square) (hp : IsTour p) :
    ∀ i (hi : i < 135), color (p ⟨i,hi⟩) = (color (p 0) + i) % 2 := by
  intro i
  induction i with
  | zero =>
    intro hi
    change color (p 0) = (color (p 0) + 0) % 2
    unfold color
    omega
  | succ i ih =>
    intro hi
    have hj := jump_color (hp i hi)
    rw [hj, ih (by omega)]
    omega

theorem endpoints_majority (p : Fin 135 ≃ Square) (hp : IsTour p) :
    color (p 0) = 0 ∧ color (p 134) = 0 := by
  have h0 : color (p 0) = 0 := by
    by_contra hz
    have hm : color (p 0) = 1 := by unfold color at *; omega
    let f (i : Fin 68) : {a : Square // minority a} :=
      ⟨p ⟨2*i.val, by have := i.isLt; omega⟩, by
        unfold minority
        rw [alternating p hp, hm]
        omega⟩
    have hi : Function.Injective f := by
      intro i j he
      have hh := p.injective (congrArg Subtype.val he)
      apply Fin.ext
      have hval : 2*i.val = 2*j.val := congrArg Fin.val hh
      omega
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin, card_minority] at hc
    omega
  refine ⟨h0, ?_⟩
  have hr := alternating p hp 134 (by decide)
  change color (p 134) = _ at hr
  rw [hr,h0]


theorem no_tour (p : Fin 135 ≃ Square) (hp : IsTour p) : False := by
  classical
  obtain ⟨hzero, hlast⟩ := endpoints_majority p hp
  have prevX (x : Fin 135) (h : inX (p x)) : 0 < x.val := by
    by_contra! he
    have hx : x = 0 := Fin.ext (by simpa using he)
    have hmid : color (p x) = 1 := X_minority (p x) h
    rw [hx, hzero] at hmid
    contradiction
  have nextX (x : Fin 135) (h : inX (p x)) : x.val + 1 < 135 := by
    by_contra! he
    have hbound := x.isLt
    have hx : x = 134 := Fin.ext (by change x.val = 134; omega)
    have hmid : color (p x) = 1 := X_minority (p x) h
    rw [hx, hlast] at hmid
    contradiction
  let VisitsX (v : ℕ) := ∃ hv : v < 135, inX (p ⟨v,hv⟩)
  let firstSquare : Square := (0,1)
  have existsX : ∃ v, VisitsX v := by
    refine ⟨(p.symm firstSquare).val, (p.symm firstSquare).isLt, ?_⟩
    change inX (p (p.symm firstSquare))
    simp only [Equiv.apply_symm_apply]
    decide
  let m := Nat.find existsX
  obtain ⟨hm, hmin⟩ := Nat.find_spec existsX
  have hm' : m < 135 := hm
  have hmin' : inX (p ⟨m,hm'⟩) := hmin
  have hm0 : 0 < m := prevX ⟨m,hm'⟩ hmin'
  let prev : Fin 135 := ⟨m-1, by omega⟩
  have edgePrev : Jump (p prev) (p ⟨m,hm'⟩) := by
    have h1 : (m-1)+1 < 135 := by omega
    have ha : (⟨(m-1)+1,h1⟩ : Fin 135) = ⟨m,hm'⟩ := Fin.ext (by change (m-1)+1 = m; omega)
    have h := hp (m-1) h1
    rwa [ha] at h
  let hPrev : {a : Square // inN a} :=
    ⟨p prev, neighbors_X _ _ hmin' (jump_symm _ _ edgePrev)⟩
  have atX (x : {a : Square // inX a}) : inX (p (p.symm x.val)) := by simp [x.property]
  let succ (x : {a : Square // inX a}) : Fin 135 :=
    ⟨(p.symm x.val).val+1, nextX _ (atX x)⟩
  have edgeSucc (x : {a : Square // inX a}) : Jump (p (p.symm x.val)) (p (succ x)) :=
    hp (p.symm x.val).val (nextX _ (atX x))
  let hSucc (x : {a : Square // inX a}) : {a : Square // inN a} :=
    ⟨p (succ x), neighbors_X _ _ (atX x) (edgeSucc x)⟩
  have hsuccinj : Function.Injective hSucc := by
    intro x y he
    have hs := p.injective (congrArg Subtype.val he)
    have hh := congrArg Fin.val hs
    change (p.symm x.val).val+1 = (p.symm y.val).val+1 at hh
    exact Subtype.ext (p.symm.injective (Fin.ext (by omega)))
  have hprev_ne (x : {a : Square // inX a}) : hPrev ≠ hSucc x := by
    intro he
    have hs := p.injective (congrArg Subtype.val he)
    have hh := congrArg Fin.val hs
    change m-1 = (p.symm x.val).val+1 at hh
    have hle : m ≤ (p.symm x.val).val := Nat.find_min' existsX ⟨_, atX x⟩
    omega
  let f : {a : Square // inX a} ⊕ Unit → {a : Square // inN a} :=
    Sum.elim hSucc (fun _ => hPrev)
  have hfi : Function.Injective f := by
    intro a b hab
    rcases a with x|x <;> rcases b with y|y
    · exact congrArg Sum.inl (hsuccinj hab)
    · exact (hprev_ne x hab.symm).elim
    · exact (hprev_ne y hab).elim
    · cases x; cases y; rfl
  have hc := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_sum, card_X, card_N] at hc
  simp at hc

theorem no_open_tour : ¬ ∃ p : Fin 135 ≃ Square, IsTour p :=
  fun ⟨p,hp⟩ => no_tour p hp

#print axioms card_X
#print axioms card_N
#print axioms neighbors_X
#print axioms neighbors_X_complete
#print axioms endpoints_majority
#print axioms no_open_tour

end Zebra1365
