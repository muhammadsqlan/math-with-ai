import Insertion1109
import Mathlib.Data.Fintype.EquivFin

namespace Fence1109
open Polynomial
open scoped BigOperators

/-- Insertion at the newest position, with the older values standardized
    through the order-preserving deletion of the rank p. -/
def permInsertFun {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    Fin (n+1) → Fin (n+1) := Fin.cases p (p.succAbove ∘ a)

@[simp] theorem permInsertFun_zero {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    permInsertFun p a 0 = p := rfl

@[simp] theorem permInsertFun_succ {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) (i : Fin n) :
    permInsertFun p a i.succ = p.succAbove (a i) := rfl

theorem permInsertFun_injective {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    Function.Injective (permInsertFun p a) := by
  intro i j h
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change p = p.succAbove (a j) at h
      exact (Fin.succAbove_ne _ _ h.symm).elim
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      change p.succAbove (a i) = p at h
      exact (Fin.succAbove_ne _ _ h).elim
    | succ j =>
      change p.succAbove (a i) = p.succAbove (a j) at h
      exact congrArg Fin.succ (a.injective (Fin.succAbove_right_injective h))

theorem permInsertFun_surjective {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    Function.Surjective (permInsertFun p a) := by
  intro x
  by_cases h : x=p
  · exact ⟨0, h.symm⟩
  · obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq h
    exact ⟨(a.symm y).succ, by simp [hy]⟩

noncomputable def permInsert {n : ℕ} (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (permInsertFun p a) ⟨permInsertFun_injective p a,permInsertFun_surjective p a⟩

private theorem delete_rank {n : ℕ} (q : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    ∃ y, (q 0).succAbove y = q i.succ := by
  apply Fin.exists_succAbove_eq
  intro h
  exact Fin.succ_ne_zero i (q.injective h)

noncomputable def deletePermFun {n : ℕ} (q : Equiv.Perm (Fin (n+1))) : Fin n → Fin n :=
  fun i => Classical.choose (delete_rank q i)

theorem deletePermFun_spec {n : ℕ} (q : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    (q 0).succAbove (deletePermFun q i) = q i.succ :=
  Classical.choose_spec (delete_rank q i)

theorem deletePermFun_injective {n : ℕ} (q : Equiv.Perm (Fin (n+1))) :
    Function.Injective (deletePermFun q) := by
  intro i j h
  apply Fin.succ_injective n
  apply q.injective
  rw [← deletePermFun_spec q i, ← deletePermFun_spec q j,h]

noncomputable def deletePerm {n : ℕ} (q : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (deletePermFun q) (Finite.injective_iff_bijective.mp (deletePermFun_injective q))

/-- Every literal permutation has one and only one rank-insertion
    decomposition, with order preserved on all old labels. -/
noncomputable def permInsertEquiv (n : ℕ) :
    (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) where
  toFun z := permInsert z.1 z.2
  invFun q := (q 0,deletePerm q)
  left_inv := by
    rintro ⟨p,a⟩
    apply Prod.ext
    · rfl
    · apply Equiv.ext
      intro i
      change deletePermFun (permInsert p a) i = a i
      apply Fin.succAbove_right_injective (p := p)
      exact deletePermFun_spec (permInsert p a) i
  right_inv := by
    intro q
    apply Equiv.ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact deletePermFun_spec q i

/-- Scans a literal tuple of labels, recursively from oldest to newest.
The sign word is written from newest edge to oldest. -/
def greedyScan {α : Type} [LinearOrder α] :
    (es : List Bool) → (Fin (es.length+1) → α) → α × ℕ
  | [], a => (a 0,1)
  | e::es, a =>
    let old := greedyScan es (fun i => a i.succ)
    let x := a 0
    if (if e then old.1<x else x<old.1) then (x,old.2+1) else old

theorem greedyScan_map {α β : Type} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hg : StrictMono g) (es : List Bool) (a : Fin (es.length+1) → α) :
    greedyScan es (g ∘ a) = (g (greedyScan es a).1,(greedyScan es a).2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [greedyScan,greedyScan]
    change (if (if e then _ else _) then _ else _) = _
    rw [show (fun i : Fin (es.length+1) => (g ∘ a) i.succ) =
      g ∘ (fun i : Fin (es.length+1) => a i.succ) by rfl, ih]
    cases e <;> simp only [Bool.false_eq_true,if_false,if_pos rfl,Function.comp_apply,
      hg.lt_iff_lt, ite_true, ite_false] <;> split_ifs <;> rfl

private theorem skip_rank {n : ℕ} (x : Fin (n+1)) (h : Fin n) :
    (x.succAbove h).val = if h.val < x.val then h.val else h.val+1 := by
  by_cases hh : h.val<x.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ hh,if_pos hh]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt hh),if_neg hh]
    rfl

theorem greedy_insert_exact (es : List Bool) (e : Bool)
    (p : Fin (es.length+2)) (a : Equiv.Perm (Fin (es.length+1))) :
    let old := greedyScan es a
    let new := greedyScan (e::es) (permInsert p a)
    new.1.val = newRank e old.1.val p.val ∧
    new.2 = old.2 + (if records e old.1.val p.val then 1 else 0) := by
  dsimp only
  rw [greedyScan]
  have hm (i : Fin (es.length+1)) :
      (permInsert p a) i.succ = p.succAbove (a i) := rfl
  simp_rw [hm]
  rw [show (fun i : Fin (es.length+1) => p.succAbove (a i)) = p.succAbove ∘ a by rfl,
    greedyScan_map p.succAbove (show StrictMono p.succAbove from (Fin.succAboveOrderEmb p).strictMono)]
  have hzero : (permInsert p a) 0 = p := rfl
  rw [hzero]
  simp only [Fin.lt_def,skip_rank]
  unfold newRank records
  cases e <;> simp only [Bool.false_eq_true,if_false,if_pos rfl] <;>
    split_ifs <;> simp [skip_rank, *] <;> try omega
  all_goals exact (by assumption : ¬ True) trivial

#print axioms permInsertEquiv
#print axioms greedy_insert_exact
end Fence1109
