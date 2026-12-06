import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
/-
Copyright (c) 2021 Alena Gusakov, Bhavik Mehta, Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alena Gusakov, Bhavik Mehta, Kyle Miller
-/

/-!
# Hall's Marriage Theorem for finite index types

This module proves the basic form of Hall's theorem.
In contrast to the theorem described in `Combinatorics.Hall.Basic`, this
version requires that the indexed family `t : ι → Finset α` have `ι` be finite.
The `Combinatorics.Hall.Basic` module applies a compactness argument to this version
to remove the `Finite` constraint on `ι`.

The modules are split like this since the generalized statement
depends on the topology and category theory libraries, but the finite
case in this module has few dependencies.

A description of this formalization is in [Gusakov2021].

## Main statements

* `Finset.all_card_le_biUnion_card_iff_existsInjective'` is Hall's theorem with
  a finite index set.  This is elsewhere generalized to
  `Finset.all_card_le_biUnion_card_iff_existsInjective`.

## Tags

Hall's Marriage Theorem, indexed families
-/


open Finset

universe u v

namespace HallMarriageTheorem

variable {ι : Type u} {α : Type v} [DecidableEq α] {t : ι → Finset α}

section Fintype

variable [Fintype ι]

theorem hall_cond_of_erase {x : ι} (a : α)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t))
    (s' : Finset { x' : ι | x' ≠ x }) : #s' ≤ #(s'.biUnion fun x' => (t x').erase a) := by
  haveI := Classical.decEq ι
  specialize ha (s'.image fun z => z.1)
  rw [image_nonempty, Finset.card_image_of_injective s' Subtype.coe_injective] at ha
  by_cases he : s'.Nonempty
  · have ha' : #s' < #(s'.biUnion fun x => t x) := by
      convert ha he fun h => by simpa [← h] using mem_univ x using 2
      ext x
      simp only [mem_image, mem_biUnion, exists_prop, SetCoe.exists, exists_and_right,
        exists_eq_right, Subtype.coe_mk]
    rw [← erase_biUnion]
    by_cases hb : a ∈ s'.biUnion fun x => t x
    · rw [card_erase_of_mem hb]
      exact Nat.le_sub_one_of_lt ha'
    · rw [erase_eq_of_not_mem hb]
      exact Nat.le_of_lt ha'
  · rw [nonempty_iff_ne_empty, not_not] at he
    subst s'
    simp

/-- First case of the inductive step: assuming that
`∀ (s : Finset ι), s.Nonempty → s ≠ univ → #s < #(s.biUnion t)`
and that the statement of **Hall's Marriage Theorem** is true for all
`ι'` of cardinality ≤ `n`, then it is true for `ι` of cardinality `n + 1`.
-/
theorem hall_hard_inductive_step_A {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos _)
  haveI := Classical.decEq ι
  -- Choose an arbitrary element `x : ι` and `y : t x`.
  let x := Classical.arbitrary ι
  have tx_ne : (t x).Nonempty := by
    rw [← Finset.card_pos]
    calc
      0 < 1 := Nat.one_pos
      _ ≤ #(.biUnion {x} t) := ht {x}
      _ = (t x).card := by rw [Finset.singleton_biUnion]

  choose y hy using tx_ne
  -- Restrict to everything except `x` and `y`.
  let ι' := { x' : ι | x' ≠ x }
  let t' : ι' → Finset α := fun x' => (t x').erase y
  have card_ι' : Fintype.card ι' = n :=
    calc
      Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq _
      _ = n := by rw [hn, Nat.add_succ_sub_one, add_zero]

  rcases ih t' card_ι'.le (hall_cond_of_erase y ha) with ⟨f', hfinj, hfr⟩
  -- Extend the resulting function.
  refine ⟨fun z => if h : z = x then y else f' ⟨z, h⟩, ?_, ?_⟩
  · rintro z₁ z₂
    have key : ∀ {x}, y ≠ f' x := by
      intro x h
      simpa [t', ← h] using hfr x
    by_cases h₁ : z₁ = x <;> by_cases h₂ : z₂ = x <;>
      simp [h₁, h₂, hfinj.eq_iff, key, key.symm]
  · intro z
    simp only [ne_eq, Set.mem_setOf_eq]
    split_ifs with hz
    · rwa [hz]
    · specialize hfr ⟨z, hz⟩
      rw [mem_erase] at hfr
      exact hfr.2

theorem hall_cond_of_restrict {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) (s' : Finset (s : Set ι)) :
    #s' ≤ #(s'.biUnion fun a' => t a') := by
  classical
    rw [← card_image_of_injective s' Subtype.coe_injective]
    convert ht (s'.image fun z => z.1) using 1
    apply congr_arg
    ext y
    simp

theorem hall_cond_of_compl {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (hus : #s = #(s.biUnion t)) (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (s' : Finset (sᶜ : Set ι)) : #s' ≤ #(s'.biUnion fun x' => t x' \ s.biUnion t) := by
  haveI := Classical.decEq ι
  have disj : Disjoint s (s'.image fun z => z.1) := by
    simp only [disjoint_left, not_exists, mem_image, exists_prop, SetCoe.exists, exists_and_right,
      exists_eq_right, Subtype.coe_mk]
    intro x hx hc _
    exact absurd hx hc
  have : #s' = #(s ∪ s'.image fun z => z.1) - #s := by
    simp [disj, card_image_of_injective _ Subtype.coe_injective, Nat.add_sub_cancel_left]
  rw [this, hus]
  refine (Nat.sub_le_sub_right (ht _) _).trans ?_
  rw [← card_sdiff]
  · refine (card_le_card ?_).trans le_rfl
    intro t
    simp only [mem_biUnion, mem_sdiff, not_exists, mem_image, and_imp, mem_union, exists_and_right,
      exists_imp]
    rintro x (hx | ⟨x', hx', rfl⟩) rat hs
    · exact False.elim <| (hs x) <| And.intro hx rat
    · use x', hx', rat, hs
  · apply biUnion_subset_biUnion_of_subset_left
    apply subset_union_left

/-- Second case of the inductive step: assuming that
`∃ (s : Finset ι), s ≠ univ → #s = #(s.biUnion t)`
and that the statement of **Hall's Marriage Theorem** is true for all
`ι'` of cardinality ≤ `n`, then it is true for `ι` of cardinality `n + 1`.
-/
theorem hall_hard_inductive_step_B {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (s : Finset ι) (hs : s.Nonempty) (hns : s ≠ univ) (hus : #s = #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  haveI := Classical.decEq ι
  -- Restrict to `s`
  rw [Nat.add_one] at hn
  have card_ι'_le : Fintype.card s ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      Fintype.card s = #s := Fintype.card_coe _
      _ < Fintype.card ι := (card_lt_iff_ne_univ _).mpr hns
      _ = n.succ := hn
  let t' : s → Finset α := fun x' => t x'
  rcases ih t' card_ι'_le (hall_cond_of_restrict ht) with ⟨f', hf', hsf'⟩
  -- Restrict to `sᶜ` in the domain and `(s.biUnion t)ᶜ` in the codomain.
  set ι'' := (s : Set ι)ᶜ
  let t'' : ι'' → Finset α := fun a'' => t a'' \ s.biUnion t
  have card_ι''_le : Fintype.card ι'' ≤ n := by
    simp_rw [ι'', ← Nat.lt_succ_iff, ← hn, ← Finset.coe_compl, coe_sort_coe]
    rwa [Fintype.card_coe, card_compl_lt_iff_nonempty]
  rcases ih t'' card_ι''_le (hall_cond_of_compl hus ht) with ⟨f'', hf'', hsf''⟩
  -- Put them together
  have f'_mem_biUnion : ∀ (x') (hx' : x' ∈ s), f' ⟨x', hx'⟩ ∈ s.biUnion t := by
    intro x' hx'
    rw [mem_biUnion]
    exact ⟨x', hx', hsf' _⟩
  have f''_not_mem_biUnion : ∀ (x'') (hx'' : ¬x'' ∈ s), ¬f'' ⟨x'', hx''⟩ ∈ s.biUnion t := by
    intro x'' hx''
    have h := hsf'' ⟨x'', hx''⟩
    rw [mem_sdiff] at h
    exact h.2
  have im_disj :
      ∀ (x' x'' : ι) (hx' : x' ∈ s) (hx'' : ¬x'' ∈ s), f' ⟨x', hx'⟩ ≠ f'' ⟨x'', hx''⟩ := by
    intro x x' hx' hx'' h
    apply f''_not_mem_biUnion x' hx''
    rw [← h]
    apply f'_mem_biUnion x
  refine ⟨fun x => if h : x ∈ s then f' ⟨x, h⟩ else f'' ⟨x, h⟩, ?_, ?_⟩
  · refine hf'.dite _ hf'' (@fun x x' => im_disj x x' _ _)
  · intro x
    simp only [of_eq_true]
    split_ifs with h
    · exact hsf' ⟨x, h⟩
    · exact sdiff_subset (hsf'' ⟨x, h⟩)

end Fintype

variable [Finite ι]

/-- Here we combine the two inductive steps into a full strong induction proof,
completing the proof the harder direction of **Hall's Marriage Theorem**.
-/
theorem hall_hard_inductive (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  cases nonempty_fintype ι
  generalize hn : Fintype.card ι = m
  induction m using Nat.strongRecOn generalizing ι with | ind n ih => _
  rcases n with (_ | n)
  · rw [Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have ih' : ∀ (ι' : Type u) [Fintype ι'] (t' : ι' → Finset α), Fintype.card ι' ≤ n →
        (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
        ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x := by
      intro ι' _ _ hι' ht'
      exact ih _ (Nat.lt_succ_of_le hι') ht' _ rfl
    by_cases h : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)
    · refine hall_hard_inductive_step_A hn ht (@fun ι' => ih' ι') h
    · push_neg at h
      rcases h with ⟨s, sne, snu, sle⟩
      exact hall_hard_inductive_step_B hn ht (@fun ι' => ih' ι')
        s sne snu (Nat.le_antisymm (ht _) sle)

end HallMarriageTheorem

/-- This is the version of **Hall's Marriage Theorem** in terms of indexed
families of finite sets `t : ι → Finset α` with `ι` finite.
It states that there is a set of distinct representatives if and only
if every union of `k` of the sets has at least `k` elements.

See `Finset.all_card_le_biUnion_card_iff_exists_injective` for a version
where the `Finite ι` constraint is removed.
-/
theorem Finset.all_card_le_biUnion_card_iff_existsInjective' {ι α : Type*} [Finite ι]
    [DecidableEq α] (t : ι → Finset α) :
    (∀ s : Finset ι, #s ≤ #(s.biUnion t)) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  constructor
  · exact HallMarriageTheorem.hall_hard_inductive
  · rintro ⟨f, hf₁, hf₂⟩ s
    rw [← card_image_of_injective s hf₁]
    apply card_le_card
    intro
    rw [mem_image, mem_biUnion]
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hf₂ x⟩
open Finset
open scoped BigOperators
namespace Price892

variable {G : Type} [Fintype G] [DecidableEq G]
abbrev I := Fin 3

def bundle (f : G → I) (j : I) : Finset G := univ.filter (fun g => f g = j)
def val (v : I → G → ℝ) (i : I) (S : Finset G) := ∑ g ∈ S, v i g
def own (v : I → G → ℝ) (f : G → I) (i : I) := val v i (bundle f i)
def best (v : I → G → ℝ) (f : G → I) := ∀ g i, v i g ≤ v (f g) g
def energy (v : I → G → ℝ) (f : G → I) := ∑ i, (own v f i)^2

private lemma third (i j : I) (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k :=
  (by decide : ∀ x y : Fin 3, x ≠ y → ∃ k, x ≠ k ∧ y ≠ k) i j h

private lemma sum3 (x : I → ℝ) (i j k : I) (h : i ≠ j) (h' : i ≠ k)
    (h'' : j ≠ k) : (∑ z, x z) = x i + x j + x k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

omit [DecidableEq G] in
private lemma sumViews (v : I → G → ℝ) (f : G → I) (i : I) :
    (∑ j, val v i (bundle f j)) = val v i univ := by
  exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun g _ => mem_univ (f g)) (v i)

private lemma transfer (v : I → G → ℝ) (f : G → I) (hf : best v f)
    (hmin : ∀ y, best v y → energy v f ≤ energy v y)
    {i j : I} (ij : i ≠ j) {g : G} (owner : f g = j)
    (tie : v i g = v j g) (positive : 0 < v i g) :
    own v f j ≤ own v f i + v i g := by
  classical
  let u := Function.update f g i
  have hu : best v u := by
    intro x z
    by_cases e : x = g
    · subst x
      simpa [u, owner, tie] using hf g z
    · simpa [u, Function.update_of_ne e] using hf x z
  have buns (s : I) :
      bundle u s = if i = s then insert g ((bundle f s).erase g)
                   else (bundle f s).erase g := by
    ext x
    by_cases e : x = g
    · subst x
      by_cases b : i = s <;> simp [u, bundle, b]
    · by_cases b : i = s <;> simp [u, bundle, e, b, Function.update_of_ne e]
  have gi : g ∉ bundle f i := by simp [bundle, owner, Ne.symm ij]
  have gj : g ∈ bundle f j := by simp [bundle, owner]
  obtain ⟨k,ik,jk⟩ := third i j ij
  have gk : g ∉ bundle f k := by simp [bundle, owner, jk]
  have ei : own v u i = own v f i + v i g := by
    simp [own, buns, erase_eq_of_not_mem gi, val, sum_insert gi, add_comm]
  have ej : own v u j = own v f j - v i g := by
    simp only [own, buns, if_neg ij, val]
    have h := sum_erase_add (bundle f j) (v j) gj
    linarith
  have ek : own v u k = own v f k := by
    simp [own, buns, ik, erase_eq_of_not_mem gk]
  have h := hmin u hu
  change (∑ z, (own v f z)^2) ≤ ∑ z, (own v u z)^2 at h
  rw [sum3 _ i j k ij ik jk, sum3 (fun z => (own v u z)^2) i j k ij ik jk,
      ei,ej,ek] at h
  apply le_of_not_gt
  intro bad
  have hp := mul_pos positive (sub_pos.mpr bad)
  nlinarith only [h,hp]

omit [Fintype G] [DecidableEq G] in
private lemma countLevels (t : ℝ) (ht : 3 ≤ t) (w : G → ℝ)
    (hw : ∀ g, w g = 0 ∨ w g = 1 ∨ w g = t) (S : Finset G) :
    ∃ h l : ℕ, (∑ g ∈ S, w g) = t * h + l := by
  classical
  refine ⟨(S.filter (w · = t)).card, (S.filter (w · = 1)).card, ?_⟩
  calc
    _ = ∑ g ∈ S, (t * (if w g = t then (1:ℝ) else 0) +
      (if w g = 1 then (1:ℝ) else 0)) := by
        apply sum_congr rfl
        intro g _
        rcases hw g with e|e|e <;>
          simp [e, show (0:ℝ) ≠ t by linarith, show (1:ℝ) ≠ t by linarith,
                show t ≠ (1:ℝ) by linarith]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]

omit [DecidableEq G] in
private lemma noTie (t : ℝ) (ht : 3 ≤ t) (v : I → G → ℝ)
    (V : ∀ i g, v i g = 0 ∨ v i g = 1 ∨ v i g = t)
    (f : G → I) (hf : best v f) (i j : I)
    (miss : ¬ ∃ g ∈ bundle f j, v i g = v j g) :
    ∃ m : ℕ, val v i (bundle f j) = m ∧ t * m ≤ own v f j ∧
      (0 < m → ∃ g ∈ bundle f j, v i g = 1) := by
  classical
  have point {g} (hg : g ∈ bundle f j) :
      (v i g = 0 ∨ v i g = 1) ∧ t * v i g ≤ v j g := by
    have e : f g = j := (mem_filter.mp hg).2
    have hh := hf g i
    rw [e] at hh
    have ne : v i g ≠ v j g := fun z => miss ⟨g,hg,z⟩
    rcases V i g with a|a|a <;> rcases V j g with b|b|b <;>
      simp_all <;> linarith
  let S := (bundle f j).filter (v i · = 1)
  have count : val v i (bundle f j) = (S.card : ℝ) := by
    calc
      _ = ∑ g ∈ bundle f j, (if v i g = 1 then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro g hg
        rcases (point hg).1 with e|e <;> simp [e]
      _ = _ := sum_boole _ _
  refine ⟨S.card, count, ?_, ?_⟩
  · rw [← count]
    unfold val own
    rw [mul_sum]
    exact sum_le_sum fun g hg => (point hg).2
  · intro pos
    obtain ⟨g,hg⟩ := card_pos.mp pos
    exact ⟨g,(mem_filter.mp hg).1,(mem_filter.mp hg).2⟩

theorem zeroLoss {t : ℝ} (ht : 3 ≤ t) (v : I → G → ℝ)
    (V : ∀ i g, v i g = 0 ∨ v i g = 1 ∨ v i g = t)
    (N : ∀ i j, val v i univ = val v j univ)
    (P : ∀ g, ∃ i, 0 < v i g) :
    ∃ f : G → I, best v f ∧ ∀ i j, (bundle f j).Nonempty →
      ∃ g ∈ bundle f j, val v i ((bundle f j).erase g) ≤ own v f i := by
  classical
  have ex : ∃ f : G → I, best v f := by
    have H (g : G) : ∃ z, ∀ i, v i g ≤ v z g := by
      obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset I) (v · g) univ_nonempty
      exact ⟨z,fun i => hz i (mem_univ i)⟩
    choose f Hf using H
    exact ⟨f, Hf⟩
  let F := (univ : Finset (G → I)).filter (best v)
  have ne : F.Nonempty := by
    obtain ⟨f,hf⟩ := ex
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_min_image F (energy v) ne
  have B : best v f := (mem_filter.mp hf).2
  have minF : ∀ y, best v y → energy v f ≤ energy v y :=
    fun y hy => hm y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have v0 (s : I) (g : G) : 0 ≤ v s g := by rcases V s g with e|e|e <;> linarith
  have vt (s : I) (g : G) : v s g ≤ t := by rcases V s g with e|e|e <;> linarith
  have vpos {g : G} {j : I} (hg : g ∈ bundle f j) : 0 < v j g := by
    obtain ⟨z,hz⟩ := P g
    have h := hz.trans_le (B g z)
    rwa [(mem_filter.mp hg).2] at h
  have dom (s r : I) : val v s (bundle f r) ≤ own v f r := by
    apply sum_le_sum
    intro g hg
    simpa only [(mem_filter.mp hg).2] using B g s
  have total (s i : I) : own v f s ≤ val v i univ := by
    rw [← N s i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => v0 s g)
  have tbound {s r : I} (sr : s ≠ r)
      (ov : ∃ g ∈ bundle f r, v s g = v r g) :
      own v f r ≤ own v f s + t := by
    obtain ⟨g,hg,eq⟩ := ov
    exact (transfer v f B minF sr (mem_filter.mp hg).2 eq (eq.symm ▸ vpos hg)).trans
      (add_le_add_left (vt s g) _)
  refine ⟨f,B,?_⟩
  intro i j neJ
  by_contra! bad
  have ij : i ≠ j := by
    rintro rfl
    obtain ⟨g,hg⟩ := neJ
    have h := bad g hg
    have E := sum_erase_add (bundle f i) (v i) hg
    change own v f i < ∑ g' ∈ (bundle f i).erase g, v i g' at h
    unfold own val at h
    linarith [v0 i g]
  have miss : ¬ ∃ g ∈ bundle f j, v i g = v j g := by
    rintro ⟨g,hg,tie⟩
    have T := transfer v f B minF ij (mem_filter.mp hg).2 tie (tie.symm ▸ vpos hg)
    have D := dom i j
    have E := sum_erase_add (bundle f j) (v i) hg
    have H := bad g hg
    unfold val at D H
    linarith
  obtain ⟨m,me,mb,one⟩ := noTie t ht v V f B i j miss
  have own0 : 0 ≤ own v f i := sum_nonneg (fun g _ => v0 i g)
  have mp : 0 < m := by
    obtain ⟨g,hg⟩ := neJ
    have H := bad g hg
    have E := sum_erase_add (bundle f j) (v i) hg
    unfold val at H me
    have mpos : (0:ℝ) < m := by linarith [v0 i g]
    exact_mod_cast mpos
  obtain ⟨g,hg,wg⟩ := one mp
  have strong : own v f i + 1 < m := by
    have H := bad g hg
    have E := sum_erase_add (bundle f j) (v i) hg
    unfold val at H me
    linarith
  obtain ⟨k,ik,jk⟩ := third i j ij
  have partition := sumViews v f i
  rw [sum3 _ i j k ij ik jk] at partition
  change own v f i + val v i (bundle f j) + val v i (bundle f k) = val v i univ at partition
  rw [me] at partition
  have mT := mb.trans (total j i)
  by_cases ov : ∃ x ∈ bundle f k, v i x = v k x
  · obtain ⟨h,l,us⟩ := countLevels t ht (v i) (V i) (bundle f i)
    change own v f i = t * h + l at us
    have spare : (3:ℝ)*h + l + 1 < m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) h)]
    have spareN : 3*h+l+1 < m := by exact_mod_cast spare
    have countN : 3*h+l+2 ≤ m := by omega
    have countR : (3:ℝ)*h+l+2 ≤ m := by exact_mod_cast countN
    have U := (dom i k).trans (tbound ik ov)
    have A := mul_le_mul_of_nonneg_left countR (show 0 ≤ t-1 by linarith)
    have C := mul_nonneg (sub_nonneg.mpr ht)
      (add_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) l))
    nlinarith only [partition,mT,U,us,A,C,ht]
  · obtain ⟨q,qe,qb,_⟩ := noTie t ht v V f B i k ov
    have qT := qb.trans (total k i)
    rw [qe] at partition
    have hm3 := (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m)).trans mT
    have hq3 := (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) q)).trans qT
    linarith

theorem zeroLossUnscaled {a b : ℝ} (hb : 0 < b) (gap : 3*b ≤ a)
    (v : I → G → ℝ) (V : ∀ i g, v i g = 0 ∨ v i g = b ∨ v i g = a)
    (N : ∀ i j, val v i univ = val v j univ) (P : ∀ g, ∃ i, 0 < v i g) :
    ∃ f : G → I, best v f ∧ ∀ i j, (bundle f j).Nonempty →
      ∃ g ∈ bundle f j, val v i ((bundle f j).erase g) ≤ own v f i := by
  let w : I → G → ℝ := fun i g => v i g / b
  have W (i : I) (S : Finset G) : val w i S = val v i S / b := by
    simp [val,w,div_eq_mul_inv,Finset.sum_mul]
  have L (i : I) (g : G) : w i g = 0 ∨ w i g = 1 ∨ w i g = a/b := by
    rcases V i g with h|h|h <;> simp [w,h,hb.ne']
  have Z (i j : I) : val w i univ = val w j univ := by simp only [W, N i j]
  have pos (g : G) : ∃ i, 0 < w i g := by
    obtain ⟨i,h⟩ := P g
    exact ⟨i,div_pos h hb⟩
  obtain ⟨f,B,H⟩ := zeroLoss ((le_div_iff₀ hb).mpr gap) w L Z pos
  refine ⟨f,fun g i => (div_le_div_iff_of_pos_right hb).mp (B g i),?_⟩
  intro i j h
  obtain ⟨g,hg,e⟩ := H i j h
  change val w i _ ≤ val w i _ at e
  rw [W,W] at e
  exact ⟨g,hg,(div_le_div_iff_of_pos_right hb).mp e⟩

omit [DecidableEq G] in
theorem welfareSum (v : I → G → ℝ) (f : G → I) :
    (∑ i, own v f i) = ∑ g, v (f g) g := by
  calc
    _ = ∑ i, ∑ g ∈ bundle f i, v (f g) g := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro g hg
      rw [(mem_filter.mp hg).2]
    _ = _ := sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
      (fun g _ => mem_univ (f g)) (fun g => v (f g) g)

omit [DecidableEq G] in
theorem welfareMax {v : I → G → ℝ} {f : G → I} (H : best v f) (y : G → I) :
    (∑ i, own v y i) ≤ ∑ i, own v f i := by
  rw [welfareSum,welfareSum]
  exact sum_le_sum fun g _ => H g (y g)

abbrev FamilyGoods (x y : ℕ) := Fin x ⊕ (Fin x ⊕ Fin y)
def top {x y : ℕ} : FamilyGoods x y → I
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2
def specialV {x y : ℕ} (t : ℝ) (i : I) (g : FamilyGoods x y) : ℝ :=
  if i = top g then t else if i = 2 then 1 else 0

theorem counterFamily {x y : ℕ} {t : ℝ} (ht : 1 < t)
    (normal : 2*(x:ℝ) + t*y = t*x) (gap : t*y + 1 < x) :
    let v := specialV (x:=x) (y:=y) t
    (∀ i g, v i g = 0 ∨ v i g = 1 ∨ v i g = t) ∧
    (∀ i j, val v i univ = val v j univ) ∧ (∀ g, ∃ i, 0 < v i g) ∧
    ¬ ∃ f : FamilyGoods x y → I, best v f ∧ ∀ i j, (bundle f j).Nonempty →
        ∃ g ∈ bundle f j, val v i ((bundle f j).erase g) ≤ own v f i := by
  classical
  dsimp only
  let v := specialV (x:=x) (y:=y) t
  have eqV (i : I) : val v i univ = t*x := by
    fin_cases i <;> simp [val,v,Fintype.sum_sum_type,specialV,top,nsmul_eq_mul] <;> linarith
  refine ⟨?_,fun i j => (eqV i).trans (eqV j).symm,?_,?_⟩
  · intro i g
    unfold specialV
    split_ifs <;> simp
  · intro g
    exact ⟨top g,by simp [specialV]; linarith⟩
  · rintro ⟨f,B,H⟩
    have E : f = top := by
      funext g
      have w := B g (top g)
      by_cases h : f g = top g
      · exact h
      · exfalso
        have self : specialV t (top g) g = t := by simp [specialV]
        rw [self] at w
        change t ≤ (if f g = top g then t else if f g = 2 then 1 else 0) at w
        rw [if_neg h] at w
        split at w <;> linarith
    subst f
    have hx : 0 < x := by
      have pos : (0:ℝ) < x := by nlinarith [mul_nonneg (show 0 ≤ t by linarith)
                                              (Nat.cast_nonneg (α := ℝ) y)]
      exact_mod_cast pos
    have N : (bundle (top (x:=x) (y:=y)) 0).Nonempty :=
      ⟨Sum.inl ⟨0,hx⟩, by simp [bundle,top]⟩
    obtain ⟨g,hg,Hg⟩ := H 2 0 N
    have G0 := (mem_filter.mp hg).2
    have e : v 2 g = 1 := by simp [v,specialV,G0]
    have A : val v 2 (bundle top 0) = x := by
      simp [val,bundle,sum_filter,Fintype.sum_sum_type,v,specialV,top,nsmul_eq_mul]
    have O : own v top 2 = (y:ℝ)*t := by
      simp [own,val,bundle,sum_filter,Fintype.sum_sum_type,v,specialV,top,nsmul_eq_mul]
    have S := sum_erase_add (bundle top 0) (v 2) hg
    change val v 2 _ ≤ own v top 2 at Hg
    unfold val at Hg A
    linarith [mul_comm (y:ℝ) t]

theorem familyParameters {p q : ℕ} {t : ℝ} (qpos : 0 < q)
    (htq : t*(q:ℝ) = p) (lo : 2*q ≤ p) (hi : p < 3*q) :
    1 < t ∧ 2*(p:ℝ) + t*((p-2*q : ℕ):ℝ) = t*p ∧
      t*((p-2*q : ℕ):ℝ) + 1 < p := by
  have q0 : 0 < (q:ℝ) := by exact_mod_cast qpos
  have loR : (2:ℝ)*q ≤ p := by exact_mod_cast lo
  have ht : 2 ≤ t := by
    apply le_of_not_gt
    intro bad
    linarith [mul_lt_mul_of_pos_right bad q0]
  have hiN : p+1 ≤ 3*q := by omega
  have hiR : (p:ℝ)+1 ≤ 3*q := by exact_mod_cast hiN
  have bound := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 3*q-p by linarith)
                                                   (show 0 ≤ t by linarith)
  have y : ((p-2*q:ℕ):ℝ) = (p:ℝ)-2*q := by rw [Nat.cast_sub lo]; push_cast; rfl
  rw [y]
  constructor
  · linarith
  constructor <;> nlinarith

#print axioms Price892.zeroLossUnscaled
#print axioms Price892.welfareMax
#print axioms Price892.counterFamily
#print axioms Price892.familyParameters
end Price892


namespace Price892Attempt2

theorem eating {t H L Z B T D : ℝ} (h1 : 1 ≤ t) (h2 : 2*t ≤ 3)
    (hz : 0 ≤ Z) (hh : 0 ≤ H) (hl : 0 ≤ L)
    (hD : 3*D ≤ H-Z+B) (hB : 2*t*B ≤ 3*T-t*H)
    (hT : T ≤ H+L+(t-1)*Z) : 6*(t-1)*D ≤ t*H+L := by
  have hd : 6*t*D ≤ (t+3)*H+3*L := by
    nlinarith only [hB,hT,mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hD),
      mul_nonneg (show 0 ≤ 3-t by linarith) hz]
  have e := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hh hl)
  have a := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hd)
  by_contra! bad
  have b := mul_pos (show 0 < t by linarith) (sub_pos.mpr bad)
  nlinarith only [e,a,b]

theorem singleLow {t x r d W : ℝ} (ht : 1 ≤ t) (h2 : t ≤ 2)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hd : 2*d ≤ x-r) (hw : (2*t-1)*x ≤ W) :
    6*(t-1)*d ≤ W := by
  have h : 2*d ≤ x := by linarith
  nlinarith only [hw, mul_nonneg (sub_nonneg.mpr h2) hx,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

theorem singleUntied {t x r s d W : ℝ} (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hs : s ≤ 3*r) (hm : 2*d ≤ x-r) (hw : t^2*x-(t-1)*s ≤ W) :
    6*(t-1)*d ≤ W := by
  have e : 0 ≤ t^2-3*(t-1) := by nlinarith [sq_nonneg (t-3/2)]
  nlinarith only [hw, mul_nonneg e hx, mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr hs), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm)]

theorem singleTied {t x r s d W : ℝ} (h2 : 2 ≤ t) (h3 : t ≤ 3)
    (hx : 2 ≤ x) (hs : 2*s ≤ 3*r) (hr : r=0 ∨ 1 ≤ r)
    (htie : (t-1)*x ≤ 2*s+t) (hm : 2*d ≤ x-r)
    (hw : (2*t-1)*x ≤ W) : 6*(t-1)*d ≤ W := by
  have hr0 : 0 ≤ r := by rcases hr with h|h <;> linarith
  have hx0 : 0 ≤ x := by linarith
  have e : (t-2)*x ≤ 3*(t-1)*r := by
    rcases hr with h|h
    · have u := mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hx)
      have eq : t=2 := by nlinarith [u,htie]
      rw [h,eq]; norm_num
    · have a := mul_nonneg (sub_nonneg.mpr h3) hx0
      have b := mul_nonneg (sub_nonneg.mpr h2) hr0
      nlinarith only [htie,hs,h3,h,a,b]
  nlinarith only [e,hw,
    mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hm)]

theorem twoDonors {t S r s d W : ℝ} (ht : 2 ≤ t) (hs : s ≤ 3*r) (hr : 0 ≤ r)
    (hn : (t-2)*S ≤ 2*s) (hd : 3*d ≤ S-2*r) (hw : t*S+s ≤ W) :
    6*(t-1)*d ≤ W := by
  nlinarith only [hs,hr,hn,hw,mul_nonneg (sub_nonneg.mpr ht) hr,
    mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hd)]

theorem twoDonorsLow {t S r s d W : ℝ} (h1 : 1 ≤ t) (ht : t ≤ 2)
    (hS : 0 ≤ S) (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 3*d ≤ S-2*r)
    (hw : t*S+s ≤ W) : 6*(t-1)*d ≤ W := by
  have h : 3*d ≤ S := by linarith
  nlinarith only [hs,hw,mul_nonneg (sub_nonneg.mpr ht) hS,
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

theorem recipientsHigh {t J S d : ℝ} (ht : 2 ≤ t) (hj : 0 ≤ J)
    (hn : (t-1)*J ≤ t*S) (hd : t*d ≤ J-S) :
    6*(t-1)*d ≤ J+S := by
  have p := mul_nonneg (show 0 ≤ 7*t-6 by linarith) (sub_nonneg.mpr hn)
  have q := mul_nonneg (mul_nonneg (show 0 ≤ 2*t-3 by linarith) (sub_nonneg.mpr ht)) hj
  have b := mul_nonneg (show 0 ≤ t-1 by linarith) (sub_nonneg.mpr hd)
  have c : 6*(t-1)*(J-S) ≤ t*(J+S) := by
    by_contra! e
    have f := mul_pos (show 0 < t by linarith) (sub_pos.mpr e)
    nlinarith only [p,q,f]
  by_contra! e
  have f := mul_pos (show 0 < t by linarith) (sub_pos.mpr e)
  nlinarith only [c,b,f]

theorem recipientsLow {t n R S d : ℝ} (ht : 1 ≤ t) (h2 : t ≤ 2)
    (hn : 0 ≤ n) (hS : (t-1)*n ≤ S) (hr : S ≤ t*R) (hd : 3*d ≤ 2*n-R) :
    6*(t-1)*d ≤ t*n+S := by
  have e := mul_nonneg (show 0 ≤ 3*t-2 by linarith) (sub_nonneg.mpr hS)
  have a := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hr)
  have b := mul_nonneg (sub_nonneg.mpr h2) hn
  have c : (3*t-4)*n ≤ S+2*(t-1)*R := by
    by_contra! bad
    have k := mul_pos (show 0 < t by linarith) (sub_pos.mpr bad)
    nlinarith only [a,b,e,k]
  nlinarith only [c, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)]

end Price892Attempt2

open Finset
open scoped BigOperators
namespace Audit892
abbrev H := Fin 2
section

section Rounding
variable {S : Type} [Fintype S] [DecidableEq S]

private theorem supportPerm (m : S → S → ℕ) (q : ℕ) (hq : 0 < q)
    (row : ∀ i, ∑ j, m i j = q) (col : ∀ j, ∑ i, m i j = q) :
    ∃ p : Equiv.Perm S, ∀ i, 0 < m i (p i) := by
  classical
  let f (i : S) := univ.filter (fun j => m i j ≠ 0)
  have V (A : Finset S) : A.card ≤ (A.biUnion f).card := by
    have ri (i : S) : ∑ j ∈ f i, m i j = q := by
      rw [← row i]
      refine sum_subset (filter_subset _ _) (fun j _ hj => ?_)
      by_contra z
      exact hj (mem_filter.mpr ⟨mem_univ _,z⟩)
    have mass : A.card * q ≤ (A.biUnion f).card * q := calc
      _ = ∑ i ∈ A, ∑ j ∈ f i, m i j := by simp [ri]
      _ ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion f, m i j := by
        refine sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem f hi) ?_
        simp
      _ ≤ ∑ i, ∑ j ∈ A.biUnion f, m i j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
      _ = _ := by rw [sum_comm]; simp [col]
    exact Nat.le_of_mul_le_mul_right mass hq
  obtain ⟨u,hu,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp V
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu),
    fun i => Nat.pos_of_ne_zero (mem_filter.mp (hit i)).2⟩

/-- A rational bistochastic slot matrix, after clearing denominators, is the
sum of exactly q permutation matrices. This proves the decomposition used here
using finite Hall only. -/
theorem splitSlots (q : ℕ) (m : S → S → ℕ)
    (row : ∀ i, ∑ j, m i j = q) (col : ∀ j, ∑ i, m i j = q) :
    ∃ p : Fin q → Equiv.Perm S, ∀ i j, m i j = ∑ k, if p k i = j then 1 else 0 := by
  classical
  induction q generalizing m with
  | zero =>
    refine ⟨Fin.elim0,fun i j => ?_⟩
    have b : m i j ≤ ∑ z, m i z := single_le_sum (by simp) (mem_univ j)
    simp [row] at b
    simp [b]
  | succ q ih =>
    obtain ⟨σ,hs⟩ := supportPerm m (q+1) (by omega) row col
    let rest i j := m i j - (if σ i = j then 1 else 0)
    have iden i j : rest i j + (if σ i=j then 1 else 0) = m i j := by
      unfold rest
      split
      · rename_i e; subst j; have := hs i; omega
      · omega
    have r i : (∑ j, rest i j) + 1 = q+1 := calc
      _ = ∑ j, (rest i j + if σ i = j then 1 else 0) := by simp [sum_add_distrib]
      _ = _ := by simp only [iden,row]
    have c j : (∑ i, rest i j) + 1 = q+1 := calc
      _ = ∑ i, (rest i j + if σ i = j then 1 else 0) := by
        simp [sum_add_distrib,← σ.eq_symm_apply]
      _ = _ := by simp only [iden,col]
    obtain ⟨p,hp⟩ := ih rest (fun i => by have := r i; omega)
      (fun j => by have := c j; omega)
    refine ⟨Fin.cons σ p,fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simpa [Fin.cons_zero,Fin.cons_succ,← hp,add_comm] using (iden i j).symm

/-- One supported permutation earns at least the fractional welfare. -/
theorem bestSlot (q : ℕ) (hq : 0 < q) (m : S → S → ℕ)
    (row : ∀ i, ∑ j, m i j = q) (col : ∀ j, ∑ i, m i j = q) (w : S → S → ℝ) :
    ∃ σ : Equiv.Perm S, (∀ i, 0 < m i (σ i)) ∧
      (∑ i, ∑ j, (m i j : ℝ)*w i j) ≤ q * ∑ i, w i (σ i) := by
  classical
  obtain ⟨p,hp⟩ := splitSlots q m row col
  have pos (k : Fin q) (i : S) : 0 < m i (p k i) := by
    rw [hp]
    have h : (if p k i=p k i then 1 else 0) ≤
        ∑ a, (if p a i = p k i then 1 else 0 : ℕ) :=
      single_le_sum (f := fun a => if p a i = p k i then (1 : ℕ) else 0)
        (by simp) (mem_univ k)
    simpa using h
  letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset (Fin q))
    (fun a => ∑ i, w i (p a i)) univ_nonempty
  refine ⟨p k,pos k,?_⟩
  have hj i j : (m i j : ℝ)*w i j = ∑ a, if p a i=j then w i j else 0 := by
    rw [hp,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp
  calc
    _ = ∑ i, ∑ a, w i (p a i) := by
      apply sum_congr rfl
      intro i _
      simp_rw [hj]
      rw [sum_comm]
      simp
    _ = ∑ a, ∑ i, w i (p a i) := sum_comm
    _ ≤ ∑ _a : Fin q, ∑ i, w i (p k i) := sum_le_sum fun a _ => hk a (mem_univ _)
    _ = _ := by simp
end Rounding

end

section

open Price892
abbrev Slots (n : ℕ) := I × Fin (n+1)

def fair {G : Type} [Fintype G] [DecidableEq G] (v : I → G → ℝ) (f : G → I) :=
  ∀ i j, (bundle f j).Nonempty → ∃ g ∈ bundle f j, Price892.val v i ((bundle f j).erase g) ≤ own v f i

private lemma embedSum {A S : Type} [Fintype A] [Fintype S] (e : A ↪ S) (F : S → ℝ)
    (off : ∀ z, (∀ a, e a ≠ z) → F z=0) : ∑ z, F z = ∑ a, F (e a) := by
  classical
  have : ∑ z ∈ univ.image e, F z = ∑ z, F z := by
    apply sum_subset (subset_univ _)
    intro z _ miss
    exact off z fun a eq => miss (mem_image.mpr ⟨a,mem_univ _,eq⟩)
  rw [← this,sum_image (fun _ _ _ _ h => e.injective h)]

/-- A weight-maximizing supported matching yields an EF1 allocation of the
original real goods. All dummy columns may be discarded, even a first-slot dummy. -/
theorem roundPS {G : Type} [Fintype G] [DecidableEq G] {n q : ℕ} (hq : 0<q)
    (v : I → G → ℝ) (e : G ↪ Slots n) (V : I → Slots n → ℝ)
    (nonneg : ∀ i z, 0 ≤ V i z) (agree : ∀ i g, V i (e g) = v i g)
    (off : ∀ i z, (∀ g, e g ≠ z) → V i z=0)
    (m : Slots n → Slots n → ℕ) (row : ∀ z, ∑ y, m z y = q)
    (col : ∀ y, ∑ z, m z y = q)
    (prefer : ∀ i j (r : Fin n) x y, 0<m (i,r.castSucc) x →
      0<m (j,r.succ) y → V i y ≤ V i x) :
    ∃ f : G → I, fair v f ∧
      (∑ z, ∑ y, (m z y : ℝ)*V z.1 y) ≤ q * ∑ i, own v f i := by
  classical
  obtain ⟨p,supp,score⟩ := bestSlot q hq m row col (fun z y => V z.1 y)
  let f : G → I := fun g => (p.symm (e g)).1
  have views (i j : I) : Price892.val v i (bundle f j) = ∑ r, V i (p (j,r)) := by
    let F := fun z => if (p.symm z).1=j then V i z else 0
    calc
      _ = ∑ g, F (e g) := by simp [F,Price892.val,bundle,f,sum_filter,agree]
      _ = ∑ z, F z := (embedSum e F (fun z hz => by simp [F,off i z hz])).symm
      _ = ∑ z, F (p z) := (Equiv.sum_comp p F).symm
      _ = _ := by
        simp only [F,Fintype.sum_prod_type,Equiv.symm_apply_apply]
        rw [sum_comm]; simp
  refine ⟨f,?_,?_⟩
  · intro i j jn
    have drops : (∑ r, V i (p (j,r))) - V i (p (j,0)) ≤ ∑ r, V i (p (i,r)) := by
      rw [Fin.sum_univ_succ (fun r => V i (p (j,r))),Fin.sum_univ_castSucc (fun r => V i (p (i,r)))]
      have weak : ∑ r : Fin n, V i (p (j,r.succ)) ≤ ∑ r : Fin n, V i (p (i,r.castSucc)) :=
        sum_le_sum fun r _ => prefer i j r _ _ (supp _) (supp _)
      linarith [nonneg i (p (i,Fin.last n))]
    rw [← views,← views] at drops
    by_cases present : ∃ g, e g = p (j,0)
    · obtain ⟨g,hg⟩ := present
      have mem : g ∈ bundle f j := by simp [bundle,f,hg]
      rw [← hg,agree] at drops
      refine ⟨g,mem,?_⟩
      have drop := sum_erase_add (bundle f j) (v i) mem
      unfold own Price892.val at *
      linarith
    · have z := off i (p (j,0)) (by simpa using present)
      rw [z,sub_zero] at drops
      obtain ⟨g,mem⟩ := jn
      refine ⟨g,mem,?_⟩
      have drop := sum_erase_add (bundle f j) (v i) mem
      have h := nonneg i (e g)
      rw [agree] at h
      unfold own Price892.val at *
      linarith
  · have ownE (i : I) : own v f i = ∑ r, V i (p (i,r)) := views i i
    simpa [Fintype.sum_prod_type,ownE] using score

end

section

open Price892
variable {G : Type} [Fintype G] [DecidableEq G]

def strong (v : I → G → ℝ) (f : G → I) (i j : I) : Prop :=
  (bundle f j).Nonempty ∧ ∀ g ∈ bundle f j, own v f i < Price892.val v i ((bundle f j).erase g)
def balanced (v : I → G → ℝ) (f : G → I) : Prop :=
  best v f ∧ ∀ y, best v y → energy v f ≤ energy v y

theorem balancedExists (v : I → G → ℝ) : ∃ f, balanced v f := by
  classical
  have ex (g : G) : ∃ z, ∀ i, v i g ≤ v z g := by
    obtain ⟨z,_,hh⟩ := exists_max_image (univ : Finset I) (v · g) univ_nonempty
    exact ⟨z,fun i => hh i (mem_univ _)⟩
  choose f h using ex
  have bf : best v f := h
  let P := (univ : Finset (G → I)).filter (best v)
  have nP : P.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,bf⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image P (energy v) nP
  exact ⟨a,(mem_filter.mp ha).2,fun y hy => hm y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

theorem fairIffNoEdge (v : I → G → ℝ) (f : G → I) :
    fair v f ↔ ∀ i j, ¬ strong v f i j := by
  classical
  unfold fair strong
  push_neg
  rfl

omit [DecidableEq G] in
theorem domination {v : I → G → ℝ} {f : G → I} (B : best v f) (i j : I) :
    Price892.val v i (bundle f j) ≤ own v f j := by
  apply sum_le_sum
  intro g hg
  simpa only [(mem_filter.mp hg).2] using B g i

theorem edgeInfo {t : ℝ} (ht : 1<t) {v : I → G → ℝ}
    (levels : ∀ i g, v i g=0 ∨ v i g=1 ∨ v i g=t) {f : G → I} (B : balanced v f)
    {i j : I} (edge : strong v f i j) :
    (∀ g ∈ bundle f j, v i g=0 ∨ (v i g=1 ∧ v j g=t)) ∧
    ∃ x : ℕ, Price892.val v i (bundle f j) = x ∧
      own v f i+1 < x ∧ t*x ≤ own v f j := by
  classical
  obtain ⟨ne,fail⟩ := edge
  have nn (k : I) (g : G) : 0 ≤ v k g := by rcases levels k g with e|e|e <;> linarith
  have ij : i ≠ j := by
    rintro rfl
    obtain ⟨g,hg⟩ := ne
    have a := fail g hg
    have b := sum_erase_add (bundle f i) (v i) hg
    unfold own Price892.val at a
    linarith [nn i g]
  have point (g : G) (hg : g ∈ bundle f j) : v i g=0 ∨ (v i g=1 ∧ v j g=t) := by
    by_cases vi : v i g=0
    · exact Or.inl vi
    right
    have gt : 0 < v i g := lt_of_le_of_ne (nn i g) (Ne.symm vi)
    have owner := (mem_filter.mp hg).2
    have ge := B.1 g i
    rw [owner] at ge
    have different : v i g ≠ v j g := by
      intro same
      have a := Price892.transfer v f B.1 B.2 ij owner same gt
      have b := domination B.1 i j
      have c := sum_erase_add (bundle f j) (v i) hg
      have d := fail g hg
      unfold Price892.val at b d
      linarith
    rcases levels i g with a|a|a <;> rcases levels j g with b|b|b <;> simp_all <;> linarith
  refine ⟨point,?_⟩
  let D := (bundle f j).filter (v i · = 1)
  have cnt : Price892.val v i (bundle f j) = D.card := by
    calc
      _ = ∑ g ∈ bundle f j, (if v i g=1 then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro g hg
        rcases point g hg with h|h <;> simp [*]
      _ = _ := sum_boole _ _
  have rich : t*D.card ≤ own v f j := by
    rw [← cnt]
    unfold Price892.val own
    rw [mul_sum]
    apply sum_le_sum
    intro g hg
    rcases point g hg with h|⟨h,h'⟩
    · simp [h,nn]
    · simp [h,h']
  have pos : 0 < D.card := by
    obtain ⟨g,hg⟩ := ne
    have b := fail g hg
    have c := sum_erase_add (bundle f j) (v i) hg
    have oi : 0 ≤ own v f i := sum_nonneg (fun z _ => nn i z)
    unfold Price892.val at b cnt
    have posR : (0:ℝ) < D.card := by linarith [nn i g]
    exact_mod_cast posR
  obtain ⟨g,hg⟩ := card_pos.mp pos
  obtain ⟨gm,gv⟩ := mem_filter.mp hg
  refine ⟨D.card,cnt,?_,rich⟩
  have b := fail g gm
  have c := sum_erase_add (bundle f j) (v i) gm
  unfold Price892.val at b cnt
  linarith

/-- The initial directed chain gives a large pool of unit goods for its
poorer endpoint. The inequality for repairChain comes from normalization. -/
theorem chainSize {t s j k T x y z : ℝ} (half : 3 ≤ 2*t)
    (s0 : 0 ≤ s) (x0 : s+1<x) (j0 : t*x ≤ j) (y0 : j+1<y)
    (k0 : t*y ≤ k) (tj : j+y ≤ T) (ti : s+x+z=T) :
    2*x-s+1 < z ∧ s+t < k := by
  have xnn : 0 ≤ x := by linarith
  have h := mul_nonneg (show 0 ≤ 2*t-3 by linarith) xnn
  have J : s < j := by nlinarith only [s0,x0,j0,h]
  have jnn : 0 ≤ j := by linarith
  have p := mul_lt_mul_of_pos_left y0 (by linarith : 0<t)
  have q := mul_nonneg (show 0 ≤ t-1 by linarith) jnn
  constructor <;> nlinarith only [s0,x0,j0,y0,k0,tj,ti,h,J,p,q]

end

section

open Price892
variable {G : Type} [Fintype G] [DecidableEq G]

def optimum (v : I → G → ℝ) := ∑ g, max (v 0 g) (max (v 1 g) (v 2 g))

def goal (v : I → G → ℝ) := ∃ f : G → I, fair v f ∧
  5*optimum v ≤ 6*(∑ i, own v f i)

def instanceData (a b : ℝ) (v : I → G → ℝ) :=
  (∀ i g, v i g=0 ∨ v i g=b ∨ v i g=a) ∧
  (∀ i j, Price892.val v i univ = Price892.val v j univ) ∧
  (∀ g, ∃ i, 0<v i g)

/-- Exactly the registered universal existence claim. -/
def All892 : Prop := ∀ (X : Type) [Fintype X] [DecidableEq X],
  2 ≤ Fintype.card X → ∀ (a b : ℝ), 0<b → b<a →
  ∀ v : I → X → ℝ, instanceData a b v → goal v

omit [DecidableEq G] in
theorem bestIsOpt {v : I → G → ℝ} {f : G → I} (B : best v f) :
    (∑ i, own v f i) = optimum v := by
  rw [welfareSum]; unfold optimum
  apply sum_congr rfl
  intro g _
  apply le_antisymm
  · generalize f g = j; fin_cases j <;> simp
  · exact max_le (B g 0) (max_le (B g 1) (B g 2))

theorem zeroEdgeGoal {v : I → G → ℝ} {f : G → I} (B : best v f) (nn : ∀ i g, 0≤v i g)
    (E : ∀ i j, ¬strong v f i j) : goal v := by
  refine ⟨f,(fairIffNoEdge v f).2 E,?_⟩
  have nonneg : 0 ≤ ∑ i, own v f i := sum_nonneg (fun i _ => sum_nonneg (fun g _ => nn i g))
  rw [← bestIsOpt B]
  linarith

theorem bigGoal {t : ℝ} (ht : 3≤t) (v : I → G → ℝ) (D : instanceData t 1 v) : goal v := by
  obtain ⟨V,N,P⟩ := D
  obtain ⟨f,B,E⟩ := zeroLoss ht v V N P
  exact zeroEdgeGoal B (fun i g => by rcases V i g with e|e|e <;> linarith)
    ((fairIffNoEdge v f).1 E)

/-- The loss identity uses the actual two complete allocations and actual
number of goods whose owner changed. -/
theorem transferGoal {t : ℝ} {v : I → G → ℝ} (O F : G → I) (B : best v O)
    (E : fair v F) (move : ∀ g, O g ≠ F g → v (O g) g=t ∧ v (F g) g=1)
    (charge : 6*(t-1)*(univ.filter (fun g => O g ≠ F g)).card ≤ ∑ i, own v O i) :
    goal v := by
  classical
  have iden g : v (O g) g = v (F g) g + (t-1)*(if O g≠F g then 1 else 0) := by
    by_cases e : O g=F g
    · simp [e]
    · obtain ⟨hi,lo⟩ := move g e
      simp [e,hi,lo]
  have sumEq : (∑ i, own v O i) = (∑ i, own v F i) +
      (t-1)*(univ.filter (fun g => O g ≠ F g)).card := by
    rw [welfareSum,welfareSum]
    simp only [iden,sum_add_distrib,← mul_sum,sum_boole]
  refine ⟨F,E,?_⟩
  rw [← bestIsOpt B]
  linarith

/-- Finite observations of probabilistic serial. Only this construction needs
to be supplied to the small-ratio theorem. All entries in m are masses times q. -/
structure PSData (v : I → G → ℝ) (t : ℝ) where
  n : ℕ
  q : ℕ
  qpos : 0 < q
  e : G ↪ Slots n
  V : I → Slots n → ℝ
  nn : ∀ i z, 0 ≤ V i z
  agree : ∀ i g, V i (e g) = v i g
  off : ∀ i z, (∀ g, e g ≠ z) → V i z=0
  m : Slots n → Slots n → ℕ
  row : ∀ i, ∑ j, m i j = q
  col : ∀ j, ∑ i, m i j = q
  prefer : ∀ i j (r : Fin n) x y, 0<m (i,r.castSucc) x → 0<m (j,r.succ) y → V i y ≤ V i x
  H : ℝ
  L : ℝ
  Z : ℝ
  B : ℝ
  T : ℝ
  tau2 : ℝ
  first : ℝ
  mid : ℝ
  late : ℝ
  cMid : ℝ
  cLate : ℝ
  dMid : ℝ
  dLate : ℝ
  Hnn : 0≤H
  Lnn : 0≤L
  Znn : 0≤Z
  optEq : optimum v=t*H+L
  firstSeen : first≤Z
  firstTot : T≤H+L+(t-1)*first
  lastTot : t*(B+tau2)≤T
  toTau2 : H-B≤3*tau2
  highSplit : H=Z+cMid+dMid+B
  residual : B=cLate+dLate
  midTop : 2*mid≤cMid
  midLoss : dMid≤mid
  lateTop : late≤cLate
  lateLoss : dLate≤2*late
  value : (q:ℝ)*(optimum v-(t-1)*(dMid+dLate)) ≤ ∑ z, ∑ y, (m z y:ℝ)*V z.1 y

theorem smallGoal {t : ℝ} (ht : 1≤t) (h2 : 2*t≤3) {v : I → G → ℝ}
    (p : PSData v t) : goal v := by
  have a : 3*(p.dMid+p.dLate) ≤ p.H-p.Z+p.B := by
    linarith only [p.highSplit,p.residual,p.midTop,p.midLoss,p.lateTop,p.lateLoss]
  have b : 2*t*p.B ≤ 3*p.T-t*p.H := by
    nlinarith only [p.lastTot,mul_le_mul_of_nonneg_left p.toTau2 (by linarith : 0≤t)]
  have c : p.T≤p.H+p.L+(t-1)*p.Z := by
    nlinarith only [p.firstTot,mul_le_mul_of_nonneg_left p.firstSeen (by linarith : 0≤t-1)]
  have loss := Price892Attempt2.eating ht h2 p.Znn p.Hnn p.Lnn a b c
  obtain ⟨f,ef,sc⟩ := roundPS p.qpos v p.e p.V p.nn p.agree p.off p.m p.row p.col p.prefer
  have pq : (0:ℝ)<p.q := by exact_mod_cast p.qpos
  have val := le_of_mul_le_mul_left (p.value.trans sc) pq
  refine ⟨f,ef,?_⟩
  linarith only [val,loss,p.optEq]

/-- An explicit reduction of the exact universal statement. The middle-range
parameter is the remaining allocation-level theorem, not an axiom. -/
theorem reduceAll
    (ps : ∀ (X : Type) [Fintype X] [DecidableEq X], 2≤Fintype.card X →
      ∀ (t:ℝ), 1<t → 2*t≤3 → ∀ v : I → X → ℝ, instanceData t 1 v → Nonempty (PSData v t))
    (middle : ∀ (X : Type) [Fintype X] [DecidableEq X], 2≤Fintype.card X →
      ∀ (t:ℝ), 3<2*t → t<3 → ∀ v : I → X → ℝ, instanceData t 1 v → goal v) : All892 := by
  intro X _ _ card a b hb ba v D
  let w : I → X → ℝ := fun i g => v i g / b
  let t := a / b
  have ht : 1<t := (one_lt_div hb).mpr ba
  have sums (i : I) (A : Finset X) : Price892.val w i A = Price892.val v i A / b := by
    simp [Price892.val,w,div_eq_mul_inv,sum_mul]
  have dw : instanceData t 1 w := by
    obtain ⟨V,N,P⟩ := D
    refine ⟨fun i g => ?_,fun i j => by simp only [sums,N i j],fun g => ?_⟩
    · rcases V i g with z|z|z <;> simp [w,t,z,hb.ne']
    · obtain ⟨i,h⟩ := P g
      exact ⟨i,div_pos h hb⟩
  have won : goal w := by
    by_cases lo : 2*t≤3
    · exact smallGoal ht.le lo (Classical.choice (ps X card t ht lo w dw))
    by_cases hi : 3≤t
    · exact bigGoal hi w dw
    · exact middle X card t (lt_of_not_ge lo) (lt_of_not_ge hi) w dw
  obtain ⟨f,ef,sc⟩ := won
  refine ⟨f,?_,?_⟩
  · intro i j ne
    obtain ⟨g,hg,ok⟩ := ef i j ne
    unfold own at ok ⊢
    rw [sums,sums] at ok
    exact ⟨g,hg,(div_le_div_iff_of_pos_right hb).mp ok⟩
  · have wo : optimum w = optimum v / b := by
      unfold optimum w
      simp_rw [max_div_div_right hb.le]
      simp only [div_eq_mul_inv,sum_mul]
    have wf : (∑ i, own w f i) = (∑ i, own v f i)/b := by
      simp only [own,sums,div_eq_mul_inv,sum_mul]
    rw [wo,wf] at sc
    rw [← mul_div_assoc,← mul_div_assoc] at sc
    exact (div_le_div_iff_of_pos_right hb).mp sc

end

section

private def DonorsOK (r a b x y : ℕ) : Prop :=
  (0 < a → r+a+b ≤ x ∧ y ≤ x+1) ∧ (0 < b → r+a+b ≤ y ∧ x ≤ y+1)

private theorem finishDonors (r a b x y : ℕ) (ok : DonorsOK r a b x y) :
    ∃ A B X Y : ℕ, A+X=a+x ∧ B+Y=b+y ∧
      X ≤ r+A+B+1 ∧ Y ≤ r+A+B+1 ∧ DonorsOK r A B X Y := by
  by_cases stop : x ≤ r+a+b+1 ∧ y ≤ r+a+b+1
  · exact ⟨a,b,x,y,rfl,rfl,stop.1,stop.2,ok⟩
  rcases ok with ⟨ha,hb⟩
  by_cases lead : y ≤ x
  · have hot : r+a+b+1 < x := by omega
    have ok' : DonorsOK r (a+1) b (x-1) y := by
      constructor
      · intro _; constructor <;> omega
      · intro h; obtain ⟨_,_⟩ := hb h; constructor <;> omega
    obtain ⟨A,B,X,Y,ax,by',capx,capy,inv⟩ := finishDonors r (a+1) b (x-1) y ok'
    exact ⟨A,B,X,Y,by omega, by',capx,capy,inv⟩
  · have hot : r+a+b+1 < y := by omega
    have ok' : DonorsOK r a (b+1) x (y-1) := by
      constructor
      · intro h; obtain ⟨_,_⟩ := ha h; constructor <;> omega
      · intro _; constructor <;> omega
    obtain ⟨A,B,X,Y,ax,by',capx,capy,inv⟩ := finishDonors r a (b+1) x (y-1) ok'
    exact ⟨A,B,X,Y,ax,by omega,capx,capy,inv⟩
termination_by x+y
decreasing_by all_goals omega

/-- Numbers of grants and retained wanted goods for the two possible donors. -/
theorem donorCounts (r x y : ℕ) :
    ∃ a b X Y : ℕ, a+X=x ∧ b+Y=y ∧
      X ≤ r+a+b+1 ∧ Y ≤ r+a+b+1 ∧
      (0<a → r+a+b ≤ X) ∧ (0<b → r+a+b ≤ Y) := by
  obtain ⟨a,b,X,Y,hX,hY,cX,cY,p,q⟩ := finishDonors r 0 0 x y (by simp [DonorsOK])
  exact ⟨a,b,X,Y,by omega,by omega,cX,cY,fun h => (p h).1,fun h => (q h).1⟩

/-- If the observer has only binary values on a donor's eligible goods,
    remove all available zeroes before any ones. -/
theorem cheapest {G : Type} [DecidableEq G] (C K : Finset G) (d : ℕ) (hd : d ≤ C.card) :
    ∃ D ⊆ C, D.card = d ∧
      ((D ∩ K).Nonempty → C \ D ⊆ K) := by
  classical
  by_cases h : d ≤ (C \ K).card
  · obtain ⟨D,hD,hc⟩ := exists_subset_card_eq h
    refine ⟨D,hD.trans sdiff_subset,hc,?_⟩
    rintro ⟨g,hg⟩
    exact False.elim ((mem_sdiff.mp (hD (mem_inter.mp hg).1)).2 (mem_inter.mp hg).2)
  · have hz : (C \ K).card ≤ d := by omega
    have split : (C \ K).card + (C ∩ K).card = C.card := card_sdiff_add_card_inter _ _
    obtain ⟨E,hE,hc⟩ := exists_subset_card_eq (show d-(C \ K).card ≤ (C ∩ K).card by omega)
    have dis : Disjoint (C \ K) E := by
      refine disjoint_left.mpr ?_
      intro g hg e
      exact (mem_sdiff.mp hg).2 (mem_inter.mp (hE e)).2
    refine ⟨(C \ K) ∪ E,union_subset sdiff_subset (hE.trans inter_subset_left),?_,?_⟩
    · rw [card_union_of_disjoint dis,hc]; omega
    · intro _ g hg
      by_contra hh
      exact (mem_sdiff.mp hg).2 (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hg).1,hh⟩))

theorem floorLevels {t : ℝ} (ht : 1 ≤ t) (h l : ℕ) :
    t*h+l ≤ t*(⌊t*h+l⌋₊ : ℕ) ∧
      (2 ≤ t → 2*(t*h+l) ≤ t*(⌊t*h+l⌋₊ : ℕ)) := by
  have aux (k : ℕ) (hk : (k:ℝ) ≤ t) : k*h+l ≤ ⌊t*h+l⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) h)]
  constructor
  · have H : ((1*h+l : ℕ):ℝ) ≤ (⌊t*h+l⌋₊ : ℝ) := by exact_mod_cast aux 1 (by simpa using ht)
    push_cast at H
    nlinarith only [mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ t),
      mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) l)]
  · intro h2
    have H : ((2*h+l : ℕ):ℝ) ≤ (⌊t*h+l⌋₊ : ℝ) := by exact_mod_cast aux 2 (by simpa using h2)
    push_cast at H
    nlinarith only [mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ t),
      mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α := ℝ) l)]

end

section

variable {G : Type} [DecidableEq G]

abbrev Bags (α : Type) := H → List α
def grant (L : Bags G) (h : H) (g : G) : Bags G :=
  fun a => if a = h then g :: L a else L a
def util (s : H → ℝ) (L : Bags G) (i : H) : ℝ := s i + (L i).length
def eligible (s : H → ℝ) (w : H → G → Bool) (R : Finset G) (L : Bags G) (h : H) :=
  (∃ g ∈ R, w h g = true) ∧ util s L h+1 < R.card

omit [DecidableEq G] in
private lemma ug (s : H → ℝ) (L : Bags G) (h a : H) (g : G) :
    util s (grant L h g) a = util s L a + (if a=h then 1 else 0) := by
  by_cases e : a=h <;> simp [util,grant,e,add_assoc]

private lemma eligibleBack {s : H → ℝ} {w : H → G → Bool} {R : Finset G} {L : Bags G}
    {h a : H} {g : G} (hg : g ∈ R) (E : eligible s w (R.erase g) (grant L h g) a) :
    eligible s w R L a := by
  obtain ⟨⟨z,hz,wz⟩,num⟩ := E
  refine ⟨⟨z,(mem_erase.mp hz).2,wz⟩,?_⟩
  have n : ((R.erase g).card : ℝ) + 1 = R.card := by
    exact_mod_cast card_erase_add_one hg
  rw [ug] at num
  split at num <;> linarith

inductive GrantRun (s : H → ℝ) (w : H → G → Bool) (P : Finset G) :
    Finset G → Bags G → Prop
  | start : GrantRun s w P P (fun _ => [])
  | give {R L h g} (past : GrantRun s w P R L) (hg : g ∈ R) (hw : w h g = true)
      (E : eligible s w R L h)
      (least : ∀ a, eligible s w R L a → util s L h ≤ util s L a) :
      GrantRun s w P (R.erase g) (grant L h g)

/-- For every eligible least-utility execution, each prior grantee is at most one
unit above every eligible agent. This local invariant proves the last-grant bound. -/
theorem grantLimits {s : H → ℝ} {w : H → G → Bool} {P R : Finset G} {L : Bags G}
    (run : GrantRun s w P R L) :
    (∀ h, 0 < (L h).length → util s L h < R.card + 1) ∧
    (∀ h a, 0 < (L h).length → eligible s w R L a → util s L h ≤ util s L a+1) ∧
    (L 0).length + (L 1).length + R.card = P.card := by
  induction run with
  | start => simp
  | @give R L h g past hg hw E low ih =>
    obtain ⟨_,order,count⟩ := ih
    have hn := card_erase_add_one hg
    have n : ((R.erase g).card : ℝ) + 1 = R.card := by exact_mod_cast hn
    have e := E.2
    constructor
    · intro b hb
      rw [ug]
      by_cases eq : b=h
      · subst b; simp; linarith
      · have old : 0 < (L b).length := by simpa [grant,eq] using hb
        have bd := order b h old E
        simp [eq]; linarith
    constructor
    · intro b a hb ea
      have oldE := eligibleBack hg ea
      rw [ug,ug]
      by_cases eq : b=h
      · subst b
        have bd := low a oldE
        by_cases z : a=h
        · subst a; simp
        · simpa [z] using bd
      · have old : 0 < (L b).length := by simpa [grant,eq] using hb
        have bd := order b a old oldE
        simp [eq]
        split <;> linarith
    · fin_cases h <;> simp [grant] <;> omega

/-- Any run can be finished by grants from the remaining finite pool. -/
theorem finishGrants {Qinv : Finset G → Bags G → Prop}
    {s : H → ℝ} {w : H → G → Bool} {P : Finset G}
    (pres : ∀ R L h g, Qinv R L → g ∈ R → w h g = true → eligible s w R L h →
      (∀ a, eligible s w R L a → util s L h ≤ util s L a) → Qinv (R.erase g) (grant L h g))
    (R : Finset G) (L : Bags G) (past : GrantRun s w P R L) (ok : Qinv R L) :
    ∃ Q B, GrantRun s w P Q B ∧ Qinv Q B ∧ ∀ a, ¬ eligible s w Q B a := by
  classical
  by_cases done' : ∀ a, ¬ eligible s w R L a
  · exact ⟨R,L,past,ok,done'⟩
  push_neg at done'
  let A := univ.filter (eligible s w R L)
  have eA : A.Nonempty := by
    obtain ⟨h,hh⟩ := done'
    exact ⟨h,by simpa [A] using hh⟩
  obtain ⟨h,ha,low⟩ := exists_min_image A (util s L) eA
  have E : eligible s w R L h := (mem_filter.mp ha).2
  obtain ⟨g,hg,hw⟩ := E.1
  have pick (a) (e : eligible s w R L a) := low a (mem_filter.mpr ⟨mem_univ a,e⟩)
  exact finishGrants pres (R.erase g) (grant L h g) (past.give hg hw E pick)
    (pres R L h g ok hg hw E pick)
termination_by R.card
decreasing_by exact card_erase_lt_of_mem hg

omit [DecidableEq G] in
theorem stopComparison (s : H → ℝ) (w : H → G → Bool) (R : Finset G) (L : Bags G)
    (hs : ∀ h, 0 ≤ s h) (stop : ∀ h, ¬ eligible s w R L h) (h : H) :
    ((R.filter (w h · = true)).card : ℝ) ≤ util s L h + 1 := by
  classical
  by_cases ex : ∃ g ∈ R, w h g = true
  · have bn : ¬ util s L h + 1 < R.card := fun n => stop h ⟨ex,n⟩
    have le : ((R.filter (w h · = true)).card : ℝ) ≤ R.card := by exact_mod_cast card_filter_le _ _
    linarith
  · have emp : R.filter (w h · = true) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro g hg
      exact ex ⟨g,(mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
    simp [emp,util]
    linarith [hs h,Nat.cast_nonneg (α := ℝ) (L h).length]

end

section

variable {G : Type} [DecidableEq G]

def sees (c : H → H → ℝ) (w : H → G → Bool) (L : Bags G) (i j : H) :=
  c i j + ((L j).countP (w i) : ℝ)
def bestDrop (m : H → H → ℝ) (w : H → G → Bool) (L : Bags G) (i j : H) : ℝ :=
  max (m i j) (if (L j).any (w i) then 1 else 0)
def pairOK (s : H → ℝ) (c m : H → H → ℝ) (w : H → G → Bool) (L : Bags G) (i j : H) :=
  sees c w L i j ≤ util s L i + bestDrop m w L i j

omit [DecidableEq G] in
private lemma seesBound {c : H → H → ℝ} {s : H → ℝ} (dom : ∀ i j, c i j ≤ s j)
    (w : H → G → Bool) (L : Bags G) (i j : H) : sees c w L i j ≤ util s L j := by
  have lc : (((L j).countP (w i)):ℝ) ≤ (L j).length := by exact_mod_cast List.countP_le_length
  exact add_le_add (dom i j) lc

omit [DecidableEq G] in
/-- Every individual EF1 comparison between the two recipients is preserved
by a minimum-eligible grant. The scalar m is the original maximum removable value. -/
theorem preservePair {s : H → ℝ} {c m : H → H → ℝ} (dom : ∀ i j, c i j ≤ s j)
    (hm : ∀ i j, 0 ≤ m i j) {w : H → G → Bool} {R : Finset G} {L : Bags G}
    {h : H} {g : G} (hg : g ∈ R) (E : eligible s w R L h)
    (low : ∀ a, eligible s w R L a → util s L h ≤ util s L a)
    (i j : H) (old : pairOK s c m w L i j) : pairOK s c m w (grant L h g) i j := by
  unfold pairOK at old ⊢
  by_cases jh : j=h
  · subst j
    by_cases ih : i=h
    · subst i
      apply (seesBound dom w (grant L h g) h h).trans
      have k := (hm h h).trans (le_max_left (m h h) (if (grant L h g h).any (w h) then (1:ℝ) else 0))
      unfold bestDrop
      linarith
    · by_cases wi : w i g = true
      · have uc : util s L h ≤ util s L i := by
          by_cases e : util s L i+1 < R.card
          · exact low i ⟨⟨g,hg,wi⟩,e⟩
          · linarith [E.2]
        have str := (seesBound dom w L i h).trans uc
        have plus : sees c w (grant L h g) i h = sees c w L i h + 1 := by
          simp [sees,grant,List.countP_cons,wi,add_assoc]
        rw [plus,ug,if_neg ih,add_zero]
        have dr : 1 ≤ bestDrop m w (grant L h g) i h := by simp [bestDrop,grant,wi]
        linarith
      · have wi' : w i g = false := Bool.eq_false_iff.mpr wi
        simpa [sees,bestDrop,grant,List.countP_cons,wi',util,ih] using old
  · have SV : sees c w (grant L h g) i j = sees c w L i j := by simp [sees,grant,jh]
    have MV : bestDrop m w (grant L h g) i j = bestDrop m w L i j := by simp [bestDrop,grant,jh]
    rw [SV,MV,ug]
    split <;> linarith

/-- Count and eligibility in a chain i→j→k force the poorer agent to get
all grants up to the repair of i's initial envy of j. -/
theorem repairChain {s : H → ℝ} {w : H → G → Bool} {P : Finset G}
    (R : Finset G) (L : Bags G) (past : GrantRun s w P R L)
    {x : ℝ} (x0 : 0 ≤ x) (xj : x ≤ s 1) (l1 : L 1 = [])
    (many : 2*x - util s L 0 + 1 < ((R.filter (w 0 · = true)).card : ℝ)) :
    ∃ Q B, GrantRun s w P Q B ∧ B 1=[] ∧ x ≤ util s B 0 + 1 ∧
      (util s L 0 < x → util s B 0 < x) := by
  by_cases done' : x ≤ util s L 0+1
  · exact ⟨R,L,past,l1,done',id⟩
  have act : util s L 0+1 < x := lt_of_not_ge done'
  have count0 : 0 < (R.filter (w 0 · = true)).card := by
    by_contra! bad
    have z : (R.filter (w 0 · = true)).card = 0 := by omega
    rw [z,Nat.cast_zero] at many
    linarith
  obtain ⟨g,gw⟩ := card_pos.mp count0
  obtain ⟨hg,hw⟩ := mem_filter.mp gw
  have nc : ((R.filter (w 0 · = true)).card : ℝ) ≤ R.card := by exact_mod_cast card_filter_le _ _
  have E : eligible s w R L 0 := ⟨⟨g,hg,hw⟩,by linarith⟩
  have low (a : H) (_e : eligible s w R L a) : util s L 0 ≤ util s L a := by
    fin_cases a
    · exact le_rfl
    · change util s L 0 ≤ util s L 1
      have u1 : util s L 1 = s 1 := by simp [util,l1]
      linarith
  have changeN : (((R.erase g).filter (w 0 · = true)).card : ℝ) + 1 =
      (R.filter (w 0 · = true)).card := by
    rw [filter_erase]
    exact_mod_cast card_erase_add_one gw
  have changeU : util s (grant L 0 g) 0 = util s L 0+1 := by simp [ug]
  obtain ⟨Q,B,tr,one,cap,lb⟩ := repairChain (R.erase g) (grant L 0 g)
    (past.give hg hw E low) x0 xj (by simp [grant,l1]) (by rw [changeU]; linarith)
  exact ⟨Q,B,tr,one,cap,fun _ => lb (by rw [changeU]; exact act)⟩
termination_by R.card
decreasing_by exact card_erase_lt_of_mem hg

end

section

open Price892Attempt2
theorem donorFairBounds {t s d z v J T : ℝ} (ht : 3 ≤ 2*t) (hs : 0 ≤ s)
    (one : 1 ≤ d) (floor' : s+d-1 < z) (total : T = s+d+z+v)
    (other : v ≤ z+1 ∨ v ≤ s+t) (original : t*(z+1) ≤ J) :
    s+t*(d-1) < t*z ∧ T-J < t*z+1 := by
  have tz := mul_lt_mul_of_pos_left floor' (by linarith : 0<t)
  have a := mul_nonneg (show 0 ≤ t-1 by linarith) hs
  have zz : 0 ≤ z := by linarith
  have b := mul_nonneg (show 0 ≤ 2*t-3 by linarith) zz
  constructor
  · nlinarith only [tz,a]
  · rcases other with u|u <;> nlinarith only [u,ht,one,floor',total,original,b]

theorem observerNoTie {G : Type} [DecidableEq G] (C D K : Finset G)
    (selected : (D ∩ K).Nonempty → C \ D ⊆ K) (has : (D ∩ K).Nonempty) :
    (D ∩ K).card + (C \ D).card ≤ K.card := by
  have sep : Disjoint (D ∩ K) (C \ D) := by
    apply disjoint_left.mpr
    intro g hg hz
    exact (mem_sdiff.mp hz).2 (mem_inter.mp hg).1
  rw [← card_union_of_disjoint sep]
  exact card_le_card (union_subset inter_subset_right (selected has))

/-- The final pool and the two lists in the actual grant run give the charge
for all 3/2 ≤ t. In particular, nothing is assumed about how many recipients
received grants. -/
theorem grantCharge {G : Type} [DecidableEq G] {s : H → ℝ} {w : H → G → Bool}
    {P Q : Finset G} {L : Bags G} (run : GrantRun s w P Q L)
    {t J : ℝ} (ht : 3 ≤ 2*t) (lowJ : t*P.card ≤ J) (upJ : J ≤ s 0+s 1+P.card)
    (small : ∀ h, s h+1 < P.card) (lv : ∀ h, ∃ a b : ℕ, s h=t*a+b) :
    6*(t-1)*((L 0).length+(L 1).length : ℝ) ≤ J+(s 0+s 1) := by
  obtain ⟨limit,_,ncount⟩ := grantLimits run
  have ht1 : 1 ≤ t := by linarith
  have tn : 0 ≤ t := by linarith
  have nn : (0:ℝ) ≤ P.card := Nat.cast_nonneg _
  have jnn : 0 ≤ J := (mul_nonneg tn nn).trans lowJ
  have sn (h : H) : 0 ≤ s h := by
    obtain ⟨a,b,eq⟩ := lv h
    rw [eq]
    exact add_nonneg (mul_nonneg tn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have F (h : H) : s h ≤ t*⌊s h⌋₊ ∧ (2 ≤ t → 2*s h ≤ t*⌊s h⌋₊) := by
    obtain ⟨a,b,eq⟩ := lv h
    rw [eq]; exact floorLevels ht1 a b
  have used (h : H) (p : 0 < (L h).length) : ⌊s h⌋₊ + (L h).length ≤ Q.card := by
    have cap := limit h p
    unfold util at cap
    have lf := Nat.floor_le (sn h)
    have rr : (⌊s h⌋₊:ℝ) + (L h).length < (Q.card:ℝ)+1 := by linarith
    have ii : ⌊s h⌋₊+(L h).length < Q.card+1 := by exact_mod_cast rr
    omega
  have small' (h : H) : ⌊s h⌋₊ ≤ P.card := by
    have rr : (⌊s h⌋₊:ℝ) ≤ P.card := by linarith [Nat.floor_le (sn h),small h]
    exact_mod_cast rr
  have nind (h : H) : ⌊s h⌋₊+2*(L h).length ≤ P.card := by
    by_cases p : 0<(L h).length
    · have b := used h p
      fin_cases h <;> simp at b ⊢ <;> omega
    · have := small' h; omega
  have ri (h : H) : (⌊s h⌋₊:ℝ)+2*(L h).length ≤ P.card := by exact_mod_cast nind h
  have nf (h : H) : (0:ℝ) ≤ ⌊s h⌋₊ := Nat.cast_nonneg _
  have smin : (t-1)*P.card ≤ s 0+s 1 := by linarith
  by_cases two : 2 ≤ t
  · have a := mul_le_mul_of_nonneg_left (add_le_add (ri 0) (ri 1)) tn
    have d : t*((L 0).length+(L 1).length : ℝ) ≤ J-(s 0+s 1) := by
      nlinarith only [a,lowJ,(F 0).2 two,(F 1).2 two]
    apply recipientsHigh two jnn _ d
    nlinarith only [mul_le_mul_of_nonneg_left upJ tn, lowJ]
  · have t2 : t ≤ 2 := le_of_not_ge two
    by_cases both : 0<(L 0).length ∧ 0<(L 1).length
    · have bound : 3*((L 0).length+(L 1).length : ℝ) ≤
          2*(P.card:ℝ)-((⌊s 0⌋₊:ℝ)+⌊s 1⌋₊) := by
        have z0 := used 0 both.1
        have z1 := used 1 both.2
        have h : 3*((L 0).length+(L 1).length) + (⌊s 0⌋₊+⌊s 1⌋₊) ≤ 2*P.card := by omega
        have hh : 3*((L 0).length+(L 1).length : ℝ)+((⌊s 0⌋₊:ℝ)+⌊s 1⌋₊) ≤ 2*P.card := by exact_mod_cast h
        linarith
      have z := recipientsLow ht1 t2 nn smin (show s 0+s 1 ≤ t*((⌊s 0⌋₊:ℝ)+⌊s 1⌋₊) by
        nlinarith only [(F 0).1,(F 1).1]) bound
      linarith
    · have nc : 2*((L 0).length+(L 1).length) ≤ P.card := by
        have a := nind 0; have b := nind 1; omega
      have dd : 2*((L 0).length+(L 1).length : ℝ) ≤ (P.card:ℝ)-0 := by
        rw [sub_zero]; exact_mod_cast nc
      exact singleLow ht1 t2 nn (by norm_num) dd (by nlinarith only [lowJ,smin])

theorem recipientDonorFair {t s n d : ℝ} (ht : 1≤t) (hs : 0≤s)
    (lim : s+d<n+1) : s+t*(d-1)<t*n := by
  nlinarith only [mul_lt_mul_of_pos_left lim (by linarith : 0<t),
    mul_nonneg (sub_nonneg.mpr ht) hs]

theorem nonrecipientDonorFair {t n s y d r T J val : ℝ} (ht : 3≤2*t) (nn : 0≤n)
    (sn : s≤n) (yn : y<n-1) (rr : 0≤r) (floor' : s<r+1)
    (count : 2*d≤n-r) (tj : t*n≤J) (sum' : T≤s+y+n)
    (vy : val≤y) (cap : val≤T-J) : val≤t*(n-d) := by
  have nn2 : 0≤n-d := by linarith
  by_cases t2 : 2≤t
  · have k := mul_nonneg (sub_nonneg.mpr t2) nn2
    nlinarith only [vy,yn,k,count,rr]
  · have k := mul_nonneg (show 0≤2-t by linarith) (sub_nonneg.mpr sn)
    have k2 := mul_nonneg (show 0≤4*t-6 by linarith) nn
    have k3 := mul_le_mul_of_nonneg_left count (show 0≤t by linarith)
    have k4 := mul_lt_mul_of_pos_left floor' (show 0<t by linarith)
    nlinarith only [tj,sum',yn,cap,k,k2,k3,k4,t2]


end

section

open Price892
open Price892Attempt2
variable {G : Type} [Fintype G] [DecidableEq G]

noncomputable def angry (v : I → G → ℝ) (O : G → I) : Finset I := by
  classical exact univ.filter (fun i => ∃ j, strong v O i j)

theorem angryBound {v : I → G → ℝ} {O : G → I} (b : best v O)
    (nn : ∀ i g, 0≤v i g) : (angry v O).card ≤ 2 := by
  classical
  obtain ⟨i,_,big⟩ := exists_max_image (univ : Finset I) (own v O) univ_nonempty
  have miss : i ∉ angry v O := by
    intro hi
    obtain ⟨j,ne,bad⟩ := (mem_filter.mp hi).2
    obtain ⟨g,hg⟩ := ne
    have S := sum_erase_add (bundle O j) (v i) hg
    have D := domination b i j
    have L := bad g hg
    unfold Price892.val at L D
    linarith [nn i g,big j (mem_univ _)]
  have lt : (angry v O).card < Fintype.card I := (card_lt_iff_ne_univ _).mpr
    (fun z => miss (z ▸ mem_univ _))
  simpa [I] using Nat.le_of_lt_succ lt

/-- Data from an actual one-donor outcome. Its total-value equations and
the two alternatives for the unchanged bundle imply the charge. -/
structure Solo (t W d : ℝ) where
  s : ℝ
  x : ℝ
  y : ℝ
  J : ℝ
  K : ℝ
  levels : ∃ h l : ℕ, s=t*h+l
  xge : 2≤x
  count : 2*d ≤ x-⌊s⌋₊
  spec : t*x≤J
  dom : y≤K
  normal : J≤s+x+y
  score : s+J+K=W
  other : t*y≤K ∨ y≤s+t

theorem soloCharge {t W d : ℝ} (h : 3≤2*t) (lt : t<3) (p : Solo t W d) :
    6*(t-1)*d ≤ W := by
  have one : 1≤t := by linarith
  have x0 : 0≤p.x := by linarith [p.xge]
  have r0 : (0:ℝ) ≤ ⌊p.s⌋₊ := Nat.cast_nonneg _
  have low : (2*t-1)*p.x ≤ W := by nlinarith only [p.spec,p.dom,p.normal,p.score]
  by_cases t2 : t≤2
  · exact singleLow one t2 x0 r0 p.count low
  have high : 2≤t := by linarith
  obtain ⟨a,b,eq⟩ := p.levels
  have strongFloor : 2*p.s ≤ t*⌊p.s⌋₊ := by simpa only [eq] using (floorLevels one a b).2 high
  have cap : 2*p.s ≤ 3*⌊p.s⌋₊ := by
    nlinarith only [strongFloor,mul_nonneg (show 0≤3-t by linarith) r0]
  rcases p.other with untied|tied
  · have sn : 0≤p.s := by
      rw [eq]; exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    apply singleUntied (s := p.s) one x0 (by linarith) p.count
    have n : t*p.x ≤ p.s+p.x+p.y := p.spec.trans p.normal
    nlinarith only [untied,p.spec,p.score,mul_le_mul_of_nonneg_left n (show 0≤t by linarith)]
  · have dis : (⌊p.s⌋₊:ℝ)=0 ∨ 1≤(⌊p.s⌋₊:ℝ) := by
      by_cases z : ⌊p.s⌋₊=0
      · left; exact_mod_cast z
      · right; exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    apply singleTied high lt.le p.xge cap dis _ p.count low
    nlinarith only [p.spec,p.normal,tied]

structure DoubleDonor (t W d : ℝ) where
  s : ℝ
  X : ℝ
  nonneg : 0≤X
  levels : ∃ h l : ℕ, s=t*h+l
  count : 3*d≤X-2*⌊s⌋₊
  totals : t*X≤2*(s+X)
  score : s+t*X≤W

theorem doubleCharge {t W d : ℝ} (h : 3≤2*t) (lt : t<3) (p : DoubleDonor t W d) :
    6*(t-1)*d ≤ W := by
  have h1 : 1≤t := by linarith
  have r0 : (0:ℝ) ≤ ⌊p.s⌋₊ := Nat.cast_nonneg _
  obtain ⟨a,b,eq⟩ := p.levels
  have sn : 0≤p.s := by
    rw [eq]; exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_cases t2 : t≤2
  · exact twoDonorsLow h1 t2 p.nonneg r0 sn p.count (by linarith [p.score])
  have high : 2≤t := by linarith
  have fl : 2*p.s ≤ t*⌊p.s⌋₊ := by simpa only [eq] using (floorLevels h1 a b).2 high
  apply twoDonors (s := p.s) high _ r0 _ p.count (by linarith [p.score])
  · nlinarith only [fl,sn,mul_nonneg (show 0≤3-t by linarith) r0]
  · nlinarith only [p.totals]

/-- Shared goods-to-outcome bookkeeping, including the deletion witnesses
that have to be supplied by the concrete transfer construction. -/
def moveOK (t : ℝ) (v : I → G → ℝ) (O F : G → I) :=
  fair v F ∧ ∀ g, O g≠F g → v (O g) g=t ∧ v (F g) g=1

def moved (O F : G → I) := (univ.filter (fun g => O g≠F g)).card

def oneEvidence (t : ℝ) (v : I → G → ℝ) (O : G → I) := ∃ F : G → I,
  moveOK t v O F ∧ (Nonempty (Solo t (∑ i, own v O i) (moved O F)) ∨
    Nonempty (DoubleDonor t (∑ i, own v O i) (moved O F)))

def twoEvidence (t : ℝ) (v : I → G → ℝ) (O : G → I) := ∃ (F : G → I)
  (s : H → ℝ) (J : ℝ) (w : H → G → Bool) (P Q : Finset G) (L : Bags G),
  moveOK t v O F ∧ GrantRun s w P Q L ∧ moved O F=(L 0).length+(L 1).length ∧
  (∑ i, own v O i)=J+(s 0+s 1) ∧ t*P.card≤J ∧ J≤s 0+s 1+P.card ∧
  (∀ h, s h+1 < P.card) ∧ ∀ h, ∃ a b : ℕ, s h=t*a+b

theorem middleFromTransfers {t : ℝ} (lo : 3<2*t) (hi : t<3) (v : I → G → ℝ)
    (D : instanceData t 1 v)
    (one : ∀ O, balanced v O → (angry v O).card=1 → oneEvidence t v O)
    (two : ∀ O, balanced v O → (angry v O).card=2 → twoEvidence t v O) : goal v := by
  classical
  have nn i g : 0≤v i g := by rcases D.1 i g with e|e|e <;> linarith
  obtain ⟨O,b⟩ := balancedExists v
  have n := angryBound b.1 nn
  by_cases none : (angry v O).card=0
  · apply zeroEdgeGoal b.1 nn
    intro i j e
    have ina : i ∈ angry v O := mem_filter.mpr ⟨mem_univ _,⟨j,e⟩⟩
    rw [card_eq_zero.mp none] at ina
    simp at ina
  by_cases just : (angry v O).card=1
  · obtain ⟨F,⟨ef,move⟩,single|double⟩ := one O b just
    · exact transferGoal O F b.1 ef move (soloCharge lo.le hi single.some)
    · exact transferGoal O F b.1 ef move (doubleCharge lo.le hi double.some)
  · obtain ⟨F,s,J,w,P,Q,L,⟨ef,move⟩,run,count,score,Jlo,Jhi,cap,levels⟩ := two O b (by omega)
    apply transferGoal O F b.1 ef move
    change 6*(t-1)*(moved O F)≤_
    rw [count,score,Nat.cast_add]
    exact grantCharge run lo.le Jlo Jhi cap levels

/-- Exactly three written constructions remain at the all-ratio entry point. -/
theorem allFromConstructions
    (eating : ∀ (X : Type) [Fintype X] [DecidableEq X], 2≤Fintype.card X →
      ∀ (t:ℝ), 1<t → 2*t≤3 → ∀ v : I → X → ℝ, instanceData t 1 v → Nonempty (PSData v t))
    (one : ∀ (X : Type) [Fintype X] [DecidableEq X], 2≤Fintype.card X →
      ∀ (t:ℝ), 3<2*t → t<3 → ∀ v : I → X → ℝ, instanceData t 1 v →
      ∀ O, balanced v O → (angry v O).card=1 → oneEvidence t v O)
    (two : ∀ (X : Type) [Fintype X] [DecidableEq X], 2≤Fintype.card X →
      ∀ (t:ℝ), 3<2*t → t<3 → ∀ v : I → X → ℝ, instanceData t 1 v →
      ∀ O, balanced v O → (angry v O).card=2 → twoEvidence t v O) : All892 := by
  apply reduceAll eating
  intro X _ _ sz t lo hi v D
  exact middleFromTransfers lo hi v D (one X sz t lo hi v D) (two X sz t lo hi v D)

end

section

open Price892
variable {G : Type} [DecidableEq G]

/-- Per-good conservation, unique grant ownership, and the grant's unit value. -/
theorem grantGoods {s : H → ℝ} {w : H → G → Bool} {P Q : Finset G} {L : Bags G}
    (run : GrantRun s w P Q L) :
    (∀ g, (if g∈Q then 1 else 0) + (L 0).count g + (L 1).count g =
      if g∈P then 1 else 0) ∧ (∀ h g, g∈L h → w h g=true) := by
  induction run with
  | start => simp
  | @give R B h y prev hy wy _ _ ih =>
    obtain ⟨count,seen⟩ := ih
    constructor
    · intro g
      specialize count g
      by_cases eq : g=y
      · subst g
        fin_cases h <;> simp [grant,List.count_cons_self,hy] at count ⊢ <;> omega
      · fin_cases h <;> simpa [grant,List.count_cons,eq,Ne.symm eq] using count
    · intro a g hg
      by_cases eq : a=h
      · subst a
        rcases (by simpa [grant] using hg : g=y ∨ g∈B h) with e|e
        · simpa [e] using wy
        · exact seen _ _ e
      · exact seen _ _ (by simpa [grant,eq] using hg)

def install (O : G → I) (L : Bags G) (g : G) : I :=
  if g∈L 0 then 0 else if g∈L 1 then 1 else O g

/-- Install the two grant lists as an actual complete allocation. The
identities identify the changed goods with the depleted part of the pool. -/
theorem installGrants [Fintype G] {s : H → ℝ} {w : H → G → Bool} {P Q : Finset G}
    {L : Bags G} (run : GrantRun s w P Q L) (O : G → I) (v : I → G → ℝ) (t : ℝ)
    (pool : ∀ g ∈ P, O g=2 ∧ v 2 g=t)
    (unit : ∀ h : H, ∀ g ∈ P, w h g=true → v h.castSucc g=1) :
    moved O (install O L)=(L 0).length+(L 1).length ∧
    ∀ g, O g≠install O L g → v (O g) g=t ∧ v (install O L g) g=1 := by
  classical
  obtain ⟨count,wanted⟩ := grantGoods run
  have part (g : G) : g∈P ↔ g∈Q ∨ g∈L 0 ∨ g∈L 1 := by
    have c := count g
    have a : g∈L 0 ↔ 0<(L 0).count g := List.count_pos_iff.symm
    have b : g∈L 1 ↔ 0<(L 1).count g := List.count_pos_iff.symm
    by_cases p : g∈P <;> by_cases z : g∈Q <;> simp [p,z] at c ⊢ <;> simp only [a,b] <;> omega
  have ex (g : G) (hg : g∈Q) : g∉L 0 ∧ g∉L 1 := by
    have hp := (part g).2 (Or.inl hg)
    have c := count g
    simp [hp,hg] at c
    have a : g∈L 0 ↔ 0<(L 0).count g := List.count_pos_iff.symm
    have b : g∈L 1 ↔ 0<(L 1).count g := List.count_pos_iff.symm
    simp only [a,b]
    omega
  have changeSet : (univ.filter (fun g => O g ≠ install O L g)) = P \ Q := by
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    by_cases g0 : g∈L 0
    · have p := (part g).2 (Or.inr (Or.inl g0))
      have z : g∉Q := fun e => (ex g e).1 g0
      simp [install,g0,p,z,(pool g p).1]
    · by_cases g1 : g∈L 1
      · have p := (part g).2 (Or.inr (Or.inr g1))
        have z : g∉Q := fun e => (ex g e).2 g1
        simp [install,g0,g1,p,z,(pool g p).1]
      · simp [install,g0,g1]
        intro gp
        simpa [g0,g1] using (part g).1 gp
  have sub : Q ⊆ P := fun g h => (part g).2 (Or.inl h)
  constructor
  · unfold moved
    rw [changeSet,card_sdiff sub]
    have c := (grantLimits run).2.2
    omega
  · intro g ne
    by_cases a : g∈L 0
    · have p := (part g).2 (by simp [a])
      have u := unit 0 g p (wanted _ _ a)
      have z := pool g p
      simpa [z.1,install,a] using And.intro z.2 u
    · by_cases b : g∈L 1
      · have p := (part g).2 (by simp [b])
        have u := unit 1 g p (wanted _ _ b)
        have z := pool g p
        simpa [z.1,install,a,b] using And.intro z.2 u
      · exact False.elim (ne (by simp [install,a,b]))

end

section

open Price892
def sixN (i : I) (g : Fin 6) : ℕ :=
  if i=2 then 1 else if (i=0 ∧ g.val<3) ∨ (i=1 ∧ 3≤g.val) then 2 else 0
def sixV (i : I) (g : Fin 6) : ℝ := sixN i g
def sixTop (g : Fin 6) : I := if g.val < 3 then 0 else 1
def sixFair (g : Fin 6) : I := if g=2 ∨ g=5 then 2 else sixTop g

private theorem sixData :
    (∀ i, ∑ g, sixN i g = 6) ∧
    (∀ i g, sixN i g = 0 ∨ sixN i g = 1 ∨ sixN i g = 2) ∧
    (∀ g, sixN (sixTop g) g = 2) ∧
    (∑ g, sixN (sixFair g) g = 10) ∧
    (∀ i j, (bundle sixFair j).Nonempty → ∃ g ∈ bundle sixFair j,
      ∑ x ∈ (bundle sixFair j).erase g, sixN i x ≤ ∑ x ∈ bundle sixFair i, sixN i x) := by
  decide

theorem sixHypotheses : (∀ i g, sixV i g=0 ∨ sixV i g=1 ∨ sixV i g=2) ∧
    (∀ i j, Price892.val sixV i univ = Price892.val sixV j univ) ∧
    (∀ g, ∃ i, 0<sixV i g) := by
  obtain ⟨tot,levels,top,_,_⟩ := sixData
  refine ⟨fun i g => ?_,fun i j => ?_,fun g => ?_⟩
  · rcases levels i g with h|h|h <;> simp [sixV,h]
  · unfold Price892.val sixV
    exact_mod_cast (tot i).trans (tot j).symm
  · exact ⟨sixTop g,by simp [sixV,top]⟩

theorem sixAttained : (∑ i, own sixV sixTop i)=12 ∧
    fair sixV sixFair ∧ (∑ i, own sixV sixFair i)=10 := by
  obtain ⟨_,_,top,value,E⟩ := sixData
  refine ⟨?_,?_,?_⟩
  · rw [welfareSum]; norm_num [sixV,top]
  · intro i j h
    obtain ⟨g,hg,eq⟩ := E i j h
    refine ⟨g,hg,?_⟩
    unfold own Price892.val sixV
    exact_mod_cast eq
  · rw [welfareSum]
    unfold sixV
    exact_mod_cast value

theorem sixCaps (f : Fin 6 → I) : (∑ i, own sixV f i) ≤ 12 ∧
    (fair sixV f → (∑ i, own sixV f i) ≤ 10) := by
  classical
  have bound g : sixV (f g) g + (if f g=2 then (1:ℝ) else 0) ≤ 2 := by
    simp only [sixV,sixN]; split_ifs <;> norm_num
  have tot := sum_le_sum (s := (univ : Finset (Fin 6))) (fun g _ => bound g)
  rw [sum_add_distrib,sum_boole] at tot
  change (∑ g, sixV (f g) g) + ((bundle f 2).card : ℝ) ≤ _ at tot
  norm_num at tot
  rw [welfareSum]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (bundle f 2).card],?_⟩
  intro E
  have cap (j : I) : (bundle f j).card ≤ (bundle f 2).card + 1 := by
    by_cases ne : (bundle f j).Nonempty
    · obtain ⟨g,hg,h⟩ := E 2 j ne
      have v2 (x : Fin 6) : sixV 2 x=1 := by simp [sixV,sixN]
      simp only [own,Price892.val,v2,sum_const,
        nsmul_eq_mul,mul_one] at h
      have hp : ((bundle f j).erase g).card ≤ (bundle f 2).card := by exact_mod_cast h
      have he := card_erase_add_one hg
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  have counts := sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 6))) (t := (univ : Finset I))
    (g := f) (fun g _ => mem_univ (f g)) (fun _ => (1:ℕ))
  change (∑ i, ∑ _g ∈ bundle f i, (1:ℕ)) = _ at counts
  simp [Fin.sum_univ_three] at counts
  have h0 := cap 0
  have h1 := cap 1
  have h2 : 2 ≤ (bundle f 2).card := by omega
  have hr : (2:ℝ) ≤ (bundle f 2).card := by exact_mod_cast h2
  linarith


end

end Audit892

#print axioms Audit892.splitSlots
#print axioms Audit892.bestSlot
#print axioms Audit892.roundPS
#print axioms Audit892.balancedExists
#print axioms Audit892.fairIffNoEdge
#print axioms Audit892.domination
#print axioms Audit892.edgeInfo
#print axioms Audit892.chainSize
#print axioms Audit892.bestIsOpt
#print axioms Audit892.zeroEdgeGoal
#print axioms Audit892.bigGoal
#print axioms Audit892.transferGoal
#print axioms Audit892.smallGoal
#print axioms Audit892.reduceAll
#print axioms Audit892.donorCounts
#print axioms Audit892.cheapest
#print axioms Audit892.floorLevels
#print axioms Audit892.grantLimits
#print axioms Audit892.finishGrants
#print axioms Audit892.stopComparison
#print axioms Audit892.preservePair
#print axioms Audit892.repairChain
#print axioms Audit892.donorFairBounds
#print axioms Audit892.observerNoTie
#print axioms Audit892.grantCharge
#print axioms Audit892.recipientDonorFair
#print axioms Audit892.nonrecipientDonorFair
#print axioms Audit892.angryBound
#print axioms Audit892.soloCharge
#print axioms Audit892.doubleCharge
#print axioms Audit892.middleFromTransfers
#print axioms Audit892.allFromConstructions
#print axioms Audit892.grantGoods
#print axioms Audit892.installGrants
#print axioms Audit892.sixHypotheses
#print axioms Audit892.sixAttained
#print axioms Audit892.sixCaps
#print axioms Price892Attempt2.eating
#print axioms Price892Attempt2.singleLow
#print axioms Price892Attempt2.singleUntied
#print axioms Price892Attempt2.singleTied
#print axioms Price892Attempt2.twoDonors
#print axioms Price892Attempt2.twoDonorsLow
#print axioms Price892Attempt2.recipientsHigh
#print axioms Price892Attempt2.recipientsLow
