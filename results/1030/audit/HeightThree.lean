import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
/-!
# Height-three ball and water sorting

The last declaration, `Water.height_three_negative`, proves that for every number of
initially empty bins there exists an unsortable balanced opening. Each color has three
copies. Both ball moves and maximal water pours are included.

The proof constructs finite covers of the incidence graph K₃,₃. A coordinate indexed
by a short word's permutation assignment detects a return in that word. The separate
linear lower bound in the accompanying report uses `Layout.seven_quarters_obstruction`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Water
open Finset
open scoped BigOperators
variable {I C D : Type}
abbrev Board (I C : Type) := I → List C
def Pure (l : List C) : Prop := ∀ x ∈ l, ∀ y ∈ l, x = y
def Fits (x : C) (l : List C) : Prop := l = [] ∨ ∃ t, l = x :: t

theorem pure_nil : Pure ([] : List C) := by simp [Pure]
theorem pure_single (x : C) : Pure [x] := by simp [Pure]
theorem pure_tail {x : C} {l : List C} (h : Pure (x :: l)) : Pure l :=
  fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
theorem pure_push {x : C} {l : List C} (h : Pure l) (f : Fits x l) :
    Pure (x :: l) := by
  rcases f with rfl | ⟨t, rfl⟩
  · exact pure_single _
  · intro a ha b hb
    apply h
    · simpa using ha
    · simpa using hb

structure Move (S T : Board I C) where
  src : I
  dst : I
  distinct : src ≠ dst
  ball : C
  tail : List C
  fromEq : S src = ball :: tail
  toEq : T src = tail
  addEq : T dst = ball :: S dst
  fits : Fits ball (S dst)
  room : (S dst).length < 3
  other : ∀ i, i ≠ src → i ≠ dst → T i = S i

inductive Reach (S : Board I C) : Board I C → Prop
  | refl : Reach S S
  | step {U V} : Reach S U → Move U V → Reach S V

def Sorted (S : Board I C) : Prop := ∀ i, S i = [] ∨ ∃ x, S i = [x,x,x]

theorem sorted_pure {S : Board I C} (h : Sorted S) (i : I) : Pure (S i) := by
  rcases h i with z | ⟨x,z⟩ <;> simp [z,Pure]

variable [Fintype I] [DecidableEq I]
def mass [DecidableEq C] (S : Board I C) (q : C) := ∑ i, (S i).count q

theorem move_mass [DecidableEq C] {S T : Board I C} (m : Move S T) (q : C) :
    mass S q = mass T q := by
  classical
  let s : Finset I := univ.erase m.src
  have hd : m.dst ∈ s := mem_erase.mpr ⟨Ne.symm m.distinct, mem_univ _⟩
  have rem : ∑ i ∈ s.erase m.dst, (S i).count q =
      ∑ i ∈ s.erase m.dst, (T i).count q := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    rw [m.other i (mem_erase.mp h₂).1 h₁]
  have h₁ := sum_erase_add univ (fun i => (S i).count q) (mem_univ m.src)
  have h₂ := sum_erase_add univ (fun i => (T i).count q) (mem_univ m.src)
  have h₃ := sum_erase_add s (fun i => (S i).count q) hd
  have h₄ := sum_erase_add s (fun i => (T i).count q) hd
  change (∑ i ∈ s, (S i).count q) + _ = mass S q at h₁
  change (∑ i ∈ s, (T i).count q) + _ = mass T q at h₂
  dsimp only at h₁ h₂ h₃ h₄
  rw [m.fromEq, List.count_cons] at h₁
  rw [m.toEq] at h₂
  rw [m.addEq, List.count_cons] at h₄
  omega

theorem reach_mass [DecidableEq C] {S T : Board I C} (p : Reach S T) (q : C) :
    mass S q = mass T q := by
  induction p with
  | refl => rfl
  | step _ m ih => exact ih.trans (move_mass m q)

theorem gain_of_loss [DecidableEq C] {S T : Board I C} (p : Reach S T)
    {q : C} {i : I} (loss : (T i).count q < (S i).count q) :
    ∃ j, (S j).count q < (T j).count q := by
  by_contra! hn
  exact (Finset.sum_lt_sum (fun j _ => hn j) ⟨i, mem_univ i, loss⟩).ne
    (reach_mass p q).symm

noncomputable def pureIn (X : Finset I) (S : Board I C) : Finset I :=
  by classical exact X.filter (fun i => Pure (S i))

@[simp] theorem mem_pureIn {X : Finset I} {S : Board I C} {i : I} :
    i ∈ pureIn X S ↔ i ∈ X ∧ Pure (S i) := by classical simp [pureIn]

theorem move_pure_count {S T : Board I C} (m : Move S T) (X : Finset I) :
    (pureIn X T).card ≤ (pureIn X S).card + 1 := by
  classical
  have sub : pureIn X T ⊆ insert m.src (pureIn X S) := by
    intro i hi
    rcases mem_pureIn.mp hi with ⟨hx, h⟩
    by_cases e : i = m.src
    · simp [e]
    apply mem_insert_of_mem
    apply mem_pureIn.mpr ⟨hx, ?_⟩
    by_cases d : i = m.dst
    · subst i
      rw [m.addEq] at h
      exact pure_tail h
    · rwa [m.other i e d] at h
  exact (card_le_card sub).trans (card_insert_le ..)

theorem crossing {S T : Board I C} (p : Reach S T) (X : Finset I) (r : ℕ)
    (lo : (pureIn X S).card ≤ r) (hi : r ≤ (pureIn X T).card) :
    ∃ U, Reach S U ∧ (pureIn X U).card = r := by
  induction p with
  | refl => exact ⟨_, .refl, Nat.le_antisymm lo hi⟩
  | @step U V before m ih =>
    by_cases h : r ≤ (pureIn X U).card
    · exact ih h
    · have := move_pure_count m X
      exact ⟨_, .step before m, by omega⟩

inductive Hue (D : Type) where
  | A (d : D) | B (d : D) | Cc (d : D)
  deriving DecidableEq

structure Layout (I D : Type) where
  full : Finset I
  a : I → D
  b : I → D
  c : I → D
namespace Layout
variable (L : Layout I D)
def first (i : I) := Hue.A (L.a i)
def middle (i : I) := Hue.B (L.b i)
def bottom (i : I) := Hue.Cc (L.c i)
def initial (i : I) := if i ∈ L.full then [L.first i,L.middle i,L.bottom i] else []
def Opened (T : Board I (Hue D)) (i : I) :=
  T i = [L.middle i,L.bottom i] ∨ T i = [L.middle i,L.middle i,L.bottom i]
def Shape (T : Board I (Hue D)) (i : I) := Pure (T i) ∨
  i ∈ L.full ∧ (T i = [L.first i,L.middle i,L.bottom i] ∨ L.Opened T i)

theorem shape_orig (i : I) : L.Shape L.initial i := by
  by_cases h : i ∈ L.full
  · exact Or.inr ⟨h, Or.inl (by simp [initial,h])⟩
  · exact Or.inl (by simp [initial,h,pure_nil])

theorem shape_move {S T : Board I (Hue D)} (m : Move S T) (i : I)
    (h : L.Shape S i) : L.Shape T i := by
  by_cases hs : i = m.src
  · subst i
    obtain p | ⟨hf,hf' | ho | hd⟩ := h
    · exact Or.inl (m.toEq ▸ pure_tail (m.fromEq ▸ p))
    · rw [m.fromEq] at hf'
      exact Or.inr ⟨hf, Or.inr (Or.inl (m.toEq.trans (List.cons.inj hf').2))⟩
    · rw [m.fromEq] at ho
      exact Or.inl (by rw [m.toEq, (List.cons.inj ho).2]; exact pure_single _)
    · rw [m.fromEq] at hd
      exact Or.inr ⟨hf, Or.inr (Or.inl (m.toEq.trans (List.cons.inj hd).2))⟩
  by_cases hd : i = m.dst
  · subst i
    obtain p | ⟨hf,hf' | ho | he⟩ := h
    · exact Or.inl (m.addEq ▸ pure_push p m.fits)
    · have rr := m.room
      simp [hf'] at rr
    · have f := m.fits
      obtain z | ⟨t,z⟩ := f
      · simp [ho] at z
      · rw [ho] at z
        exact Or.inr ⟨hf, Or.inr (Or.inr (by rw [m.addEq,ho,← (List.cons.inj z).1]))⟩
    · have rr := m.room
      simp [he] at rr
  rcases h with h | ⟨hf,h | h | h⟩
  · exact Or.inl (m.other i hs hd ▸ h)
  · exact Or.inr ⟨hf, Or.inl ((m.other i hs hd).trans h)⟩
  · exact Or.inr ⟨hf, Or.inr (Or.inl ((m.other i hs hd).trans h))⟩
  · exact Or.inr ⟨hf, Or.inr (Or.inr ((m.other i hs hd).trans h))⟩

theorem shape_reach {T} (p : Reach L.initial T) (i : I) : L.Shape T i := by
  induction p with
  | refl => exact L.shape_orig i
  | step _ m ih => exact L.shape_move m i ih
variable [DecidableEq D]

noncomputable def palette (T : Board I (Hue D)) :=
  (pureIn univ T).biUnion fun i => (T i).toFinset

theorem mem_palette {T : Board I (Hue D)} {q : Hue D} :
    q ∈ palette T ↔ ∃ i, Pure (T i) ∧ q ∈ T i := by
  classical simp [palette]

theorem palette_bound (T : Board I (Hue D)) :
    (palette T).card ≤ (L.fullᶜ : Finset I).card + (pureIn L.full T).card := by
  classical
  have one : ∀ i ∈ pureIn univ T, (T i).toFinset.card ≤ 1 := by
    intro i hi
    apply card_le_one.mpr
    simpa using (mem_pureIn.mp hi).2
  have sub : pureIn univ T ⊆ L.fullᶜ ∪ pureIn L.full T := by
    intro i hi
    by_cases h : i ∈ L.full
    · exact mem_union_right _ (mem_pureIn.mpr ⟨h, (mem_pureIn.mp hi).2⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  calc
    _ ≤ ∑ i ∈ pureIn univ T, (T i).toFinset.card := card_biUnion_le
    _ ≤ ∑ _i ∈ pureIn univ T, 1 := sum_le_sum one
    _ = (pureIn univ T).card := by simp
    _ ≤ _ := (card_le_card sub).trans (card_union_le ..)

/-- A lost color absent from pure bins can gain a copy only at a doubled middle. -/
theorem charged {T : Board I (Hue D)} (p : Reach L.initial T) {q : Hue D} {i : I}
    (lost : (T i).count q < (L.initial i).count q) (away : q ∉ palette T) :
    ∃ j ∈ L.full, T j = [L.middle j,L.middle j,L.bottom j] ∧ L.middle j = q := by
  obtain ⟨j,hj⟩ := gain_of_loss p lost
  rcases L.shape_reach p j with hp | ⟨hf, h | h | h⟩
  · exact False.elim (away (mem_palette.mpr ⟨j,hp,List.count_pos_iff.mp (by omega)⟩))
  · simp [initial,hf,h] at hj
  · simp [initial,hf,h,List.count_cons] at hj
  · refine ⟨j,hf,h,?_⟩
    by_contra hn
    simp [initial,hf,h,List.count_cons,hn] at hj

theorem pure_loss {T : Board I (Hue D)} {i : I} {q : Hue D}
    (hp : Pure (T i)) (hm : q ∈ L.initial i) (hn : q ∉ palette T) :
    (T i).count q < (L.initial i).count q := by
  have h : q ∉ T i := fun x => hn (mem_palette.mpr ⟨i,hp,x⟩)
  rw [List.count_eq_zero_of_not_mem h]
  exact List.count_pos_iff.mpr hm

theorem first_forced {T} (p : Reach L.initial T) {i : I} (hf : i ∈ L.full)
    (touched : Pure (T i) ∨ L.Opened T i) : L.first i ∈ palette T := by
  by_contra hn
  have pos : L.first i ∈ L.initial i := by simp [initial,hf]
  have loss : (T i).count (L.first i) < (L.initial i).count (L.first i) := by
    rcases touched with hp | h | h
    · exact L.pure_loss hp pos hn
    · simp [initial,hf,h,first,middle,bottom,List.count_cons]
    · simp [initial,hf,h,first,middle,bottom,List.count_cons]
  obtain ⟨j,_,_,e⟩ := L.charged p loss hn
  cases e

theorem bottom_forced {T} (p : Reach L.initial T) {i : I} (hf : i ∈ pureIn L.full T) :
    L.bottom i ∈ palette T := by
  obtain ⟨hi,hp⟩ := mem_pureIn.mp hf
  by_contra hn
  have pos : L.bottom i ∈ L.initial i := by simp [initial,hi]
  obtain ⟨j,_,_,e⟩ := L.charged p (L.pure_loss hp pos hn) hn
  cases e

theorem double_mixed {T : Board I (Hue D)} {j : I}
    (hd : T j = [L.middle j,L.middle j,L.bottom j]) : ¬ Pure (T j) := by
  intro h
  rw [hd] at h
  have e := h (L.middle j) (by simp) (L.bottom j) (by simp)
  cases e

def neighbors (U : Finset I) := (U.image L.first ∪ U.image L.middle) ∪ U.image L.bottom

/-- Each purified set has a companion set of still-mixed bins.
    Only bins actually holding a *second* middle ball need be selected. -/
theorem bottleneck {T} (p : Reach L.initial T) :
    ∃ H : Finset I, H ⊆ L.full ∧ Disjoint (pureIn L.full T) H ∧
      H.card ≤ (pureIn L.full T).card ∧
      (L.neighbors (pureIn L.full T ∪ H)).card ≤
        (L.fullᶜ : Finset I).card + (pureIn L.full T).card + 2 * H.card := by
  classical
  let F := pureIn L.full T
  let M := (F.image L.middle) \ palette T
  have pick (q : {q // q ∈ M}) : ∃ j ∈ L.full,
      T j = [L.middle j,L.middle j,L.bottom j] ∧ L.middle j = q.val := by
    obtain ⟨h,away⟩ := mem_sdiff.mp q.property
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    obtain ⟨hfull,hpure⟩ := mem_pureIn.mp hi
    have pos : q.val ∈ L.initial i := by rw [← eq]; simp [initial,hfull]
    exact L.charged p (L.pure_loss hpure pos away) away
  let sel := fun q => Classical.choose (pick q)
  have sel_ok (q) : sel q ∈ L.full ∧
      T (sel q) = [L.middle (sel q),L.middle (sel q),L.bottom (sel q)] ∧
      L.middle (sel q) = q.val := Classical.choose_spec (pick q)
  let H := M.attach.image sel
  have info (i) (hi : i ∈ H) : i ∈ L.full ∧ T i = [L.middle i,L.middle i,L.bottom i] := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hi
    exact ⟨(sel_ok q).1,(sel_ok q).2.1⟩
  have small : H.card ≤ F.card := calc
    H.card ≤ M.attach.card := card_image_le
    _ = M.card := card_attach
    _ ≤ (F.image L.middle).card := card_le_card sdiff_subset
    _ ≤ F.card := card_image_le
  refine ⟨H, fun i hi => (info i hi).1, disjoint_left.mpr ?_, small, ?_⟩
  · intro i hi hj
    exact L.double_mixed (info i hj).2 (mem_pureIn.mp hi).2
  have sub : L.neighbors (F ∪ H) ⊆ (palette T ∪ H.image L.middle) ∪ H.image L.bottom := by
    intro q h
    obtain h | h := mem_union.mp h
    · obtain a | b := mem_union.mp h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
        apply mem_union_left _ ∘ mem_union_left _
        obtain t | t := mem_union.mp hi
        · exact L.first_forced p (mem_pureIn.mp t).1 (Or.inl (mem_pureIn.mp t).2)
        · exact L.first_forced p (info i t).1 (Or.inr (Or.inr (info i t).2))
      · obtain ⟨i,hi,eq⟩ := mem_image.mp b
        apply mem_union_left
        by_cases inP : q ∈ palette T
        · exact mem_union_left _ inP
        apply mem_union_right
        obtain u | u := mem_union.mp hi
        · let w : {q // q ∈ M} := ⟨q,mem_sdiff.mpr ⟨mem_image.mpr ⟨i,u,eq⟩,inP⟩⟩
          exact mem_image.mpr ⟨sel w,mem_image.mpr ⟨w,mem_attach _ _,rfl⟩,(sel_ok w).2.2⟩
        · exact mem_image.mpr ⟨i,u,eq⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain t | t := mem_union.mp hi
      · exact mem_union_left _ (mem_union_left _ (L.bottom_forced p t))
      · exact mem_union_right _ (mem_image_of_mem _ t)
  have all := (card_le_card sub).trans (card_union_le ..)
  have pair := card_union_le (palette T) (H.image L.middle)
  have bm : (H.image L.middle).card ≤ H.card := card_image_le
  have bc : (H.image L.bottom).card ≤ H.card := card_image_le
  have bp := L.palette_bound T
  change (L.neighbors (F ∪ H)).card ≤ (L.fullᶜ : Finset I).card + F.card + 2 * H.card
  change (palette T).card ≤ (L.fullᶜ : Finset I).card + F.card at bp
  omega
theorem no_sorted_of_expansion {r : ℕ} (hr : r ≤ L.full.card)
    (expand : ∀ U ⊆ L.full, r ≤ U.card → U.card ≤ 2*r →
      (L.fullᶜ : Finset I).card + 2*U.card < (L.neighbors U).card + r)
    {T} (p : Reach L.initial T) : ¬ Sorted T := by
  intro ht
  have zero : pureIn L.full L.initial = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨h,pure⟩ := mem_pureIn.mp hi
    rw [initial, if_pos h] at pure
    have bad := pure (L.first i) (by simp) (L.middle i) (by simp)
    cases bad
  have en : pureIn L.full T = L.full := by ext i; simp [sorted_pure ht i]
  obtain ⟨S,hs,eq⟩ := crossing p L.full r (by simp [zero]) (by simpa [en] using hr)
  obtain ⟨H,sub,dis,sm,bnd⟩ := L.bottleneck hs
  let F := pureIn L.full S
  have size : (F ∪ H).card = F.card + H.card := card_union_of_disjoint dis
  have fu : F ∪ H ⊆ L.full := union_subset (fun i h => (mem_pureIn.mp h).1) sub
  change F.card = r at eq
  change H.card ≤ F.card at sm
  have large := expand _ fu (by omega) (by omega)
  change (L.neighbors (F ∪ H)).card ≤ (L.fullᶜ : Finset I).card + F.card + 2 * H.card at bnd
  omega

/-- Full-neighborhood forest bound suffices at a single scale. -/
theorem forest_obstruction {r : ℕ} (hr : r ≤ L.full.card)
    (spares : (L.fullᶜ : Finset I).card ≤ r)
    (forest : ∀ U ⊆ L.full, r ≤ U.card → U.card ≤ 2*r → 2*U.card < (L.neighbors U).card)
    {T} (p : Reach L.initial T) : ¬ Sorted T :=
  L.no_sorted_of_expansion hr (fun u hu lo hi => by have := forest u hu lo hi; omega) p

/-- Strict expansion by seven quarters suffices if the target level is twice the spares. -/
theorem seven_quarters_obstruction {r : ℕ} (hr : r ≤ L.full.card)
    (spares : 2 * (L.fullᶜ : Finset I).card ≤ r)
    (expn : ∀ U ⊆ L.full, r ≤ U.card → U.card ≤ 2*r →
      7*U.card < 4*(L.neighbors U).card)
    {T} (p : Reach L.initial T) : ¬ Sorted T :=
  L.no_sorted_of_expansion hr (fun u hu lo hi => by have := expn u hu lo hi; omega) p

/-- Local form of the leaf-removal argument for forests.
    Every small nonempty bin set permits removal of a bin with two private neighbors. -/
def Peels (limit : ℕ) : Prop := ∀ U ⊆ L.full, U.Nonempty → U.card ≤ limit →
  ∃ i ∈ U, 2 ≤ ((L.neighbors U) \ (L.neighbors (U.erase i))).card

theorem expand_of_peels {limit : ℕ} (pp : L.Peels limit) (U : Finset I)
    (sub : U ⊆ L.full) (ne : U.Nonempty) (bound : U.card ≤ limit) :
    2 * U.card < (L.neighbors U).card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨i,hi,priv⟩ := pp U sub ne bound
    have er := card_erase_of_mem hi
    have small : U.erase i ⊂ U := erase_ssubset hi
    by_cases non : (U.erase i).Nonempty
    · have erSub : U.erase i ⊆ U := erase_subset _ _
      have inc : L.neighbors (U.erase i) ⊆ L.neighbors U := by
        unfold neighbors
        exact union_subset_union (union_subset_union (image_subset_image erSub)
          (image_subset_image erSub)) (image_subset_image erSub)
      have add := card_sdiff_add_card_eq_card inc
      have prev := ih _ small (erSub.trans sub) non (by omega)
      omega
    · have hzero : U.erase i = ∅ := not_nonempty_iff_eq_empty.mp non
      have singleton : U = {i} := by
        rw [← insert_erase hi, hzero, insert_empty]
      rw [singleton]
      simp [neighbors,first,middle,bottom]

theorem obstruction_of_peels {r : ℕ} (positive : 0 < r) (hr : r ≤ L.full.card)
    (spares : (L.fullᶜ : Finset I).card ≤ r) (pp : L.Peels (2*r))
    {T} (p : Reach L.initial T) : ¬ Sorted T :=
  L.forest_obstruction hr spares (fun U sub lo hi =>
    L.expand_of_peels pp U sub (card_pos.mp (by omega)) hi) p

theorem mem_neighbors {U : Finset I} {q : Hue D} :
    q ∈ L.neighbors U ↔ ∃ i ∈ U, q ∈ L.neighbors {i} := by
  constructor
  · intro h
    obtain (a|b)|c := mem_union.mp h |>.imp_left mem_union.mp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      exact ⟨i,hi,by simp [neighbors]⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp b
      exact ⟨i,hi,by simp [neighbors]⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp c
      exact ⟨i,hi,by simp [neighbors]⟩
  · rintro ⟨i,hi,h⟩
    have inc : ({i} : Finset I) ⊆ U := singleton_subset_iff.mpr hi
    exact union_subset_union (union_subset_union (image_subset_image inc)
      (image_subset_image inc)) (image_subset_image inc) h

/-- Half-length of a closed incidence walk based at a bin. Internal immediate reversals
    are excluded, including a repeated consecutive bin. A reversal at the base is allowed. -/
def Return (limit : ℕ) : Prop := ∃ m, 0 < m ∧ m ≤ limit ∧
  ∃ (v : ℕ → I) (q : ℕ → Hue D), v 0 = v m ∧
    (∀ j < m, v j ∈ L.full ∧ v (j+1) ∈ L.full ∧ v j ≠ v (j+1) ∧
      q j ∈ L.neighbors {v j} ∧ q j ∈ L.neighbors {v (j+1)}) ∧
    ∀ j, j+1 < m → q j ≠ q (j+1)

theorem peels_of_no_return (limit : ℕ) (free : ¬ L.Return limit) : L.Peels limit := by
  classical
  intro U sub ne small
  by_contra! hn
  obtain ⟨i₀,h₀⟩ := ne
  let State := {i // i ∈ U} × Hue D
  have next (x : State) : ∃ y : State, x.1.val ≠ y.1.val ∧ x.2 ≠ y.2 ∧
      y.2 ∈ L.neighbors {x.1.val} ∧ y.2 ∈ L.neighbors {y.1.val} := by
    by_contra h
    let i := x.1.val
    let privateColors := L.neighbors U \ L.neighbors (U.erase i)
    have incl : L.neighbors {i} ⊆ privateColors ∪ {x.2} := by
      intro col hc
      by_cases eq : x.2 = col
      · exact mem_union_right _ (mem_singleton.mpr eq.symm)
      apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨L.mem_neighbors.mpr ⟨i,x.1.property,hc⟩,?_⟩
      intro hr
      obtain ⟨j,hj,hh⟩ := L.mem_neighbors.mp hr
      obtain ⟨dj,ju⟩ := mem_erase.mp hj
      exact h ⟨(⟨j,ju⟩,col), dj.symm, eq, hc, hh⟩
    have three : (L.neighbors {i}).card = 3 := by simp [neighbors,first,middle,bottom]
    have le := (card_le_card incl).trans (card_union_le ..)
    have lt : privateColors.card < 2 := hn i x.1.property
    simp only [card_singleton] at le
    omega
  let go := fun x => (next x).choose
  let walk (t : ℕ) := (go^[t]) ((⟨i₀,h₀⟩, L.first i₀) : State)
  have proceed (t) : (walk t).1.val ≠ (walk (t+1)).1.val ∧
      (walk t).2 ≠ (walk (t+1)).2 ∧
      (walk (t+1)).2 ∈ L.neighbors {(walk t).1.val} ∧
      (walk (t+1)).2 ∈ L.neighbors {(walk (t+1)).1.val} := by
    simpa only [walk, Function.iterate_succ_apply'] using (next (walk t)).choose_spec
  obtain ⟨a,ha,b,hb,neq,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (U.card+1)) (t := U) (f := fun j => (walk j).1.val)
    (by simp) (fun j _ => (walk j).1.property)
  have pair : ∃ u v, u < v ∧ v ≤ U.card ∧ (walk u).1.val = (walk v).1.val := by
    simp only [mem_range] at ha hb
    rcases lt_or_gt_of_ne neq with ab|ba
    · exact ⟨a,b,ab,by omega,same⟩
    · exact ⟨b,a,ba,by omega,same.symm⟩
  obtain ⟨u,v,uv,vu,close⟩ := pair
  apply free
  refine ⟨v-u,by omega,by omega,fun j => (walk (u+j)).1.val,
    fun j => (walk (u+j+1)).2,?_,?_,?_⟩
  · simpa [show u + (v-u) = v by omega] using close
  · intro j hj
    exact ⟨sub (walk _).1.property, sub (walk _).1.property, (proceed _).1,
      (proceed _).2.2.1,(proceed _).2.2.2⟩
  · intro j hj
    exact (proceed (u+j+1)).2.1

theorem no_sorted_of_no_return {r : ℕ} (hr : 0 < r) (size : r ≤ L.full.card)
    (spares : (L.fullᶜ : Finset I).card ≤ r) (free : ¬ L.Return (2*r))
    {T} (p : Reach L.initial T) : ¬ Sorted T :=
  L.obstruction_of_peels hr size spares (L.peels_of_no_return _ free) p

def triples : Prop := ∀ d, (L.full.filter (fun i => L.a i = d)).card = 3 ∧
  (L.full.filter (fun i => L.b i = d)).card = 3 ∧ (L.full.filter (fun i => L.c i = d)).card = 3

theorem balanced (tr : L.triples) (q : Hue D) : mass L.initial q = 3 := by
  classical
  have count_fiber (f : I → D) (d : D) :
      (∑ i : I, if i ∈ L.full ∧ f i = d then 1 else 0) =
        (L.full.filter (fun i => f i = d)).card := by
    rw [← sum_filter (s := univ) (fun i => i ∈ L.full ∧ f i = d) (fun _ => 1)]
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext i
    simp
  cases q with
  | A d =>
    rw [← (tr d).1, ← count_fiber]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ L.full <;> simp [initial,h,first,middle,bottom,List.count_cons]
  | B d =>
    rw [← (tr d).2.1, ← count_fiber]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ L.full <;> simp [initial,h,first,middle,bottom,List.count_cons]
  | Cc d =>
    rw [← (tr d).2.2, ← count_fiber]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ L.full <;> simp [initial,h,first,middle,bottom,List.count_cons]
end Layout
theorem reach_trans {S U V : Board I C} (h : Reach S U) (p : Reach U V) : Reach S V := by
  induction p with
  | refl => exact h
  | step _ m ih => exact .step ih m

/-- A homogeneous transfer. Maximality for the water rule is imposed in Pour. -/
theorem transfer {i j : I} (ne : i ≠ j) {x : C} (r : ℕ) {S T : Board I C} {a : List C}
    (src : S i = List.replicate r x ++ a) (dst : T j = List.replicate r x ++ S j)
    (tail : T i = a) (room : (S j).length + r ≤ 3) (fits : Fits x (S j))
    (oth : ∀ z, z ≠ i → z ≠ j → T z = S z) : Reach S T := by
  classical
  induction r generalizing S T with
  | zero =>
    have eq : T = S := by
      funext z
      by_cases hi : z = i
      · subst z; simpa [tail] using src.symm
      by_cases hj : z = j
      · subst z; simpa using dst
      exact oth z hi hj
    subst T
    exact .refl
  | succ r ih =>
    let b := List.replicate r x ++ a
    let U (z : I) := if z = i then b else if z = j then x :: S j else S z
    have ui : U i = b := by simp [U]
    have uj : U j = x :: S j := by simp [U,ne.symm]
    have uo (z : I) (hi : z ≠ i) (hj : z ≠ j) : U z = S z := by simp [U,hi,hj]
    have m : Move S U := ⟨i,j,ne,x,b,by simpa [List.replicate_succ,b] using src,
      ui,uj,fits,by omega,uo⟩
    apply reach_trans (.step .refl m)
    apply ih (S := U) (T := T) ui _ tail
    · rw [uj]; simp; omega
    · exact Or.inr ⟨_,uj⟩
    · intro z hi hj; rw [uo z hi hj]; exact oth z hi hj
    · simpa [uj,List.replicate_succ',List.append_assoc] using dst

structure Pour (S T : Board I C) where
  src : I
  dst : I
  distinct : src ≠ dst
  color : C
  amount : ℕ
  nonzero : 0 < amount
  tail : List C
  take : S src = List.replicate amount color ++ tail
  put : T dst = List.replicate amount color ++ S dst
  left : T src = tail
  room : (S dst).length + amount ≤ 3
  fits : Fits color (S dst)
  maximal : (T dst).length = 3 ∨ tail.head? ≠ some color
  other : ∀ z, z ≠ src → z ≠ dst → T z = S z

inductive WaterReach (S : Board I C) : Board I C → Prop
  | refl : WaterReach S S
  | step {U V} : WaterReach S U → Pour U V → WaterReach S V

theorem ball_of_water {S T : Board I C} (p : WaterReach S T) : Reach S T := by
  induction p with
  | refl => exact .refl
  | step _ m ih =>
    exact reach_trans ih (transfer m.distinct m.amount m.take m.put m.left m.room m.fits m.other)

def rename {E : Type} (f : C → E) (S : Board I C) : Board I E := fun i => (S i).map f

def move_rename {E : Type} (f : C → E) {S T : Board I C} (m : Move S T) :
    Move (rename f S) (rename f T) :=
  ⟨m.src,m.dst,m.distinct,f m.ball,m.tail.map f,by simp [rename,m.fromEq],
   by simp [rename,m.toEq],by simp [rename,m.addEq],by
     rcases m.fits with h | ⟨t,h⟩
     · exact Or.inl (by simp [rename,h])
     · exact Or.inr ⟨t.map f,by simp [rename,h]⟩,
   by simpa [rename] using m.room,fun i hs hd => by simp [rename,m.other i hs hd]⟩

theorem reach_rename {E : Type} (f : C → E) {S T : Board I C} (p : Reach S T) :
    Reach (rename f S) (rename f T) := by
  induction p with
  | refl => exact .refl
  | step _ m ih => exact .step ih (move_rename f m)

theorem sorted_rename {E : Type} (f : C → E) {T : Board I C} (h : Sorted T) :
    Sorted (rename f T) := by
  intro i
  rcases h i with hi | ⟨x,hi⟩
  · left; simp [rename,hi]
  · right; exact ⟨f x,by simp [rename,hi]⟩

def hueSum (D : Type) : Hue D ≃ D ⊕ (D ⊕ D) where
  toFun := fun | .A x => .inl x | .B x => .inr (.inl x) | .Cc x => .inr (.inr x)
  invFun := fun | .inl x => .A x | .inr (.inl x) => .B x | .inr (.inr x) => .Cc x
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

def hueFin (m : ℕ) : Hue (Fin m) ≃ Fin (m + (m+m)) :=
  (hueSum _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

def Opening {n k : ℕ} (S : Board (Fin (n+k)) (Fin n)) : Prop :=
  (∀ i : Fin (n+k), i.val < n → (S i).length = 3) ∧
  (∀ i : Fin (n+k), n ≤ i.val → S i = []) ∧ ∀ c, mass S c = 3

/-- Literal height-three target with the first n bins full and exactly three balls per color. -/
def HeightThreeNegative : Prop := ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧
  ∃ S : Board (Fin (n+k)) (Fin n), Opening S ∧
    ∀ T, (Reach S T ∨ WaterReach S T) → ¬ Sorted T

/-- Static incidence hypothesis. There are no puzzle moves in this input. -/
def Designs : Prop := ∀ k : ℕ, ∃ n m r : ℕ, ∃ L : Layout (Fin (n+k)) (Fin m),
  0 < n ∧ L.full.card = n ∧ (∀ i, i ∈ L.full ↔ i.val < n) ∧ L.triples ∧ r ≤ n ∧
  ∀ U ⊆ L.full, r ≤ U.card → U.card ≤ 2*r → k + 2*U.card < (L.neighbors U).card + r

theorem answer_from_designs (d : Designs) : HeightThreeNegative := by
  classical
  intro k
  obtain ⟨n,m,r,L,hn,sz,fullAt,tr,hr,hd⟩ := d k
  have comp : L.fullᶜ.card = k := by simp [card_compl,sz]
  have nc : L.full.card = ∑ _ : Fin m, 3 := calc
    _ = ∑ z : Fin m, (L.full.filter (fun i => L.a i = z)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ = _ := sum_congr rfl (fun z _ => (tr z).1)
  simp [sz,Nat.nsmul_eq_mul] at nc
  let e : Hue (Fin m) ≃ Fin n := (hueFin m).trans (finCongr (by omega))
  let S := rename e L.initial
  refine ⟨n,hn,S,⟨?_,?_,?_⟩,?_⟩
  · intro i hi; simp [S,rename,Layout.initial,(fullAt i).mpr hi]
  · intro i hi
    have neg : i ∉ L.full := fun h => (Nat.not_lt_of_ge hi) ((fullAt i).mp h)
    simp [S,rename,Layout.initial,neg]
  · intro q
    obtain ⟨c,rfl⟩ := e.surjective q
    calc
      mass S (e c) = mass L.initial c := sum_congr rfl (fun i _ =>
        List.count_map_of_injective (L.initial i) e e.injective c)
      _ = 3 := L.balanced tr c
  · intro T h sorted
    have p := reach_rename (I := Fin (n+k)) e.symm (h.elim id ball_of_water)
    have back : rename e.symm S = L.initial := by
      funext i
      simp [S,rename,List.map_map,Function.comp_def]
    rw [back] at p
    exact L.no_sorted_of_expansion (r := r) (by omega) (by simpa [comp] using hd)
      p (sorted_rename e.symm sorted)
namespace Cubic
abbrev Row := Fin 3
abbrev Port := Row × Row
variable (G : Type) [Fintype G] [Inhabited G]
abbrev Count (G : Type) [Fintype G] := 3 * Fintype.card G
abbrev Bin (G : Type) [Fintype G] (k : ℕ) := Fin (Count G + k)
noncomputable def number : Row × G ≃ Fin (Count G) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin G)).trans finProdFinEquiv
noncomputable def pack (k : ℕ) (z : Row × G) : Bin G k := ((number G) z).castAdd k
noncomputable def unpack {k : ℕ} (i : Bin G k) : Row × G :=
  if h : i.val < Count G then (number G).symm ⟨i.val,h⟩ else (0,default)
theorem unpack_pack (k : ℕ) (z : Row × G) : unpack G (pack G k z) = z := by
  have h : (pack G k z).val < Count G := ((number G) z).isLt
  simp [unpack,h,pack]
theorem pack_unpack {k : ℕ} {i : Bin G k} (h : i.val < Count G) :
    pack G k (unpack G i) = i := by
  apply Fin.ext
  simp [unpack,pack,h]
theorem pack_inj (k : ℕ) : Function.Injective (pack G k) :=
  fun x y h => by simpa only [unpack_pack] using congrArg (unpack G) h
noncomputable def full (k : ℕ) : Finset (Bin G k) := univ.image (pack G k)
theorem full_card (k : ℕ) : (full G k).card = Count G := by
  rw [full,card_image_of_injective _ (pack_inj G k)]
  simp [Count]
theorem full_spec {k : ℕ} (i : Bin G k) : i ∈ full G k ↔ i.val < Count G := by
  constructor
  · rintro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ((number G) z).isLt
  · intro h
    exact mem_image.mpr ⟨unpack G i, mem_univ _, pack_unpack G h⟩
variable (P : Port → Equiv.Perm G)
noncomputable def place {k : ℕ} (t : Row) (i : Bin G k) : Fin (Fintype.card G) :=
  let z := unpack G i
  (Fintype.equivFin G) (P (z.1,t) z.2)
noncomputable def layout (k : ℕ) : Layout (Bin G k) (Fin (Fintype.card G)) :=
  ⟨full G k,place G P 0,place G P 1,place G P 2⟩
theorem fiber (k : ℕ) (t : Row) (d : Fin (Fintype.card G)) :
    ((full G k).filter (fun i => place G P t i = d)).card = 3 := by
  classical
  let f (j : Row) := pack G k (j,(P (j,t)).symm ((Fintype.equivFin G).symm d))
  have fi : Function.Injective f := by
    intro a b e
    exact congrArg Prod.fst (pack_inj G k e)
  have eq : (full G k).filter (fun i => place G P t i = d) = univ.image f := by
    ext i
    constructor
    · intro h
      obtain ⟨inside,valeq⟩ := mem_filter.mp h
      obtain ⟨⟨row,g⟩,_,rfl⟩ := mem_image.mp inside
      simp only [place,unpack_pack] at valeq
      refine mem_image.mpr ⟨row,mem_univ _,?_⟩
      simp [f,← valeq]
    · rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),by simp [f,place,unpack_pack]⟩
  rw [eq,card_image_of_injective _ fi]
  simp [Row]
theorem triples (k : ℕ) : (layout G P k).triples :=
  fun d => ⟨fiber G P k 0 d,fiber G P k 1 d,fiber G P k 2 d⟩

def band {D : Type} : Hue D → Row | .A _ => 0 | .B _ => 1 | .Cc _ => 2
def value {D : Type} : Hue D → D | .A x | .B x | .Cc x => x
theorem hue_ext {D : Type} {q t : Hue D} (a : band q = band t) (b : value q = value t) :
    q = t := by
  cases q <;> cases t <;> simp_all [band,value]
theorem neighbor_port {k : ℕ} {i : Bin G k} {q : Hue (Fin (Fintype.card G))}
    (h : q ∈ (layout G P k).neighbors {i}) :
    value q = place G P (band q) i := by
  simp only [Layout.neighbors,image_singleton,mem_union,mem_singleton] at h
  rcases h with (rfl|rfl)|rfl <;> rfl
end Cubic
namespace WalkPerm
variable {E : Type} [DecidableEq E] {N len : ℕ}
variable (w : ℕ → E) (len_le : len ≤ N)

/-- An occurrence of e at position t exchanges t and t+1. Adjacent letters differ,
    so occurrences of a single letter define disjoint transpositions. -/
def flip (e : E) (x : Fin (N+1)) : Fin (N+1) :=
  if a : x.val < len ∧ w x.val = e then ⟨x.val+1,by omega⟩
  else if b : 0 < x.val ∧ x.val ≤ len ∧ w (x.val-1) = e then ⟨x.val-1,by omega⟩
  else x

theorem flip_forward (e : E) (x : Fin (N+1))
    (a : x.val < len ∧ w x.val = e) : (flip w len_le e x).val = x.val+1 := by
  simp [flip,a]

theorem flip_backward (adj : ∀ t, t+1 < len → w t ≠ w (t+1)) (e : E)
    (x : Fin (N+1)) (b : 0 < x.val ∧ x.val ≤ len ∧ w (x.val-1) = e) :
    (flip w len_le e x).val = x.val-1 := by
  have a : ¬ (x.val < len ∧ w x.val = e) := by
    rintro ⟨lt,h⟩
    have eq : x.val-1+1 = x.val := by omega
    have n := adj (x.val-1) (by omega)
    exact n (by rw [eq,h,b.2.2])
  simp [flip,a,b]

theorem flip_twice (adj : ∀ t, t+1 < len → w t ≠ w (t+1)) (e : E)
    (x : Fin (N+1)) : flip w len_le e (flip w len_le e x) = x := by
  apply Fin.ext
  by_cases a : x.val < len ∧ w x.val = e
  · have fwd := flip_forward w len_le e x a
    have back := flip_backward w len_le adj e (flip w len_le e x)
      (by rw [fwd]; exact ⟨by omega,by omega,by simpa using a.2⟩)
    omega
  by_cases b : 0 < x.val ∧ x.val ≤ len ∧ w (x.val-1) = e
  · have back := flip_backward w len_le adj e x b
    have fwd := flip_forward w len_le e (flip w len_le e x)
      (by rw [back]; exact ⟨by omega,b.2.2⟩)
    omega
  · have fixed : flip w len_le e x = x := by unfold flip; rw [dif_neg a,dif_neg b]
    rw [fixed,fixed]

def switch (adj : ∀ t, t+1 < len → w t ≠ w (t+1)) (e : E) : Equiv.Perm (Fin (N+1)) :=
  ⟨flip w len_le e,flip w len_le e,flip_twice w len_le adj e,flip_twice w len_le adj e⟩
end WalkPerm
namespace Voltage
open Cubic

abbrev Point (N : ℕ) := Fin (N+1)
abbrev Perm (N : ℕ) := Equiv.Perm (Point N)
abbrev Assignment (N : ℕ) := Port → Perm N
/-- One permutation for each possible assignment of permutations to the nine base edges. -/
abbrev Sheet (N : ℕ) := Assignment N → Perm N
def shift (N : ℕ) (e : Port) : Equiv.Perm (Sheet N) where
  toFun := fun g p => (g p).trans (p e)
  invFun := fun g p => (g p).trans (p e).symm
  left_inv := fun g => by funext p; ext x; simp
  right_inv := fun g => by funext p; ext x; simp

theorem many (N : ℕ) : N+1 ≤ Fintype.card (Sheet N) := by
  classical
  let f : Point N → Sheet N := fun x _ => Equiv.swap 0 x
  have inj : Function.Injective f := by
    intro x y h
    have h' := congrArg (fun g : Sheet N => (g (fun _ => Equiv.refl _)) 0) h
    simpa [f] using h'
  simpa [Point] using Fintype.card_le_of_injective f inj

/-- Every short reduced word is detected by a coordinate of this finite cover. -/
theorem no_return (N k l : ℕ) (bound : 2*l ≤ N) :
    ¬ (Cubic.layout (Sheet N) (shift N) k).Return l := by
  classical
  let G := Sheet N
  let L := Cubic.layout G (shift N) k
  rintro ⟨m,mp,ml,v,q,closed,path,unturn⟩
  let row (j : ℕ) := (unpack G (v j)).1
  let g (j : ℕ) := (unpack G (v j)).2
  let tag (j : ℕ) := band (q j)
  let dataAt (j : ℕ) := (Fintype.equivFin G).symm (value (q j))
  have endpoints (j : ℕ) (hj : j < m) :
      dataAt j = shift N (row j,tag j) (g j) ∧
      dataAt j = shift N (row (j+1),tag j) (g (j+1)) := by
    obtain ⟨_,_,_,ha,hb⟩ := path j hj
    constructor
    · apply (Fintype.equivFin G).injective
      simpa [dataAt,place,row,tag,g] using neighbor_port G (shift N) ha
    · apply (Fintype.equivFin G).injective
      simpa [dataAt,place,row,tag,g] using neighbor_port G (shift N) hb
  have distinct_rows (j : ℕ) (hj : j < m) : row j ≠ row (j+1) := by
    intro same
    obtain ⟨left,right⟩ := endpoints j hj
    rw [same] at left
    have eq : g j = g (j+1) := (shift N (row (j+1),tag j)).injective (left.symm.trans right)
    have cells : unpack G (v j) = unpack G (v (j+1)) := Prod.ext same eq
    obtain ⟨hi,hj',diff,_,_⟩ := path j hj
    apply diff
    have z := congrArg (pack G k) cells
    simpa only [pack_unpack G ((full_spec G _).mp hi),
      pack_unpack G ((full_spec G _).mp hj')] using z
  have distinct_tags (j : ℕ) (hj : j+1 < m) : tag j ≠ tag (j+1) := by
    intro same
    have e₁ := (endpoints j (by omega)).2
    have e₂ := (endpoints (j+1) hj).1
    rw [same] at e₁
    apply unturn j hj
    exact hue_ext same ((Fintype.equivFin G).symm.injective (e₁.trans e₂.symm))
  let word (t : ℕ) : Port :=
    (if t % 2 = 0 then row (t/2) else row (t/2+1), tag (t/2))
  have even_w (j : ℕ) : word (2*j) = (row j,tag j) := by simp [word]
  have odd_w (j : ℕ) : word (2*j+1) = (row (j+1),tag j) := by
    have a : (2*j+1)%2 = 1 := by omega
    have b : (2*j+1)/2 = j := by omega
    simp [word,a,b]
  have adjacent (t : ℕ) (ht : t+1 < 2*m) : word t ≠ word (t+1) := by
    let j := t/2
    by_cases even : t%2=0
    · have eq : t=2*j := by dsimp [j]; omega
      rw [eq,even_w,odd_w]
      exact fun h => distinct_rows j (by omega) (congrArg (fun z : Port => z.1) h)
    · have eq : t=2*j+1 := by dsimp [j]; omega
      rw [eq,odd_w,show 2*j+1+1=2*(j+1) by omega,even_w]
      exact fun h => distinct_tags j (by omega) (congrArg (fun z : Port => z.2) h)
  have cap : 2*m ≤ N := by omega
  let p : Assignment N := WalkPerm.switch word cap adjacent
  let start := ((g 0) p).symm 0
  let atBin (j : ℕ) := g j p start
  let atColor (j : ℕ) := dataAt j p start
  have progresses (j : ℕ) (hj : j ≤ m) : (atBin j).val = 2*j := by
    induction j with
    | zero => simp [atBin,start]
    | succ j ih =>
      have eq := ih (by omega)
      obtain ⟨one,two⟩ := endpoints j (by omega)
      have s₁ : atColor j = p (word (2*j)) (atBin j) := by
        rw [even_w]
        exact congrArg (fun z : G => z p start) one
      have s₂ : atColor j = p (word (2*j+1)) (atBin (j+1)) := by
        rw [odd_w]
        exact congrArg (fun z : G => z p start) two
      have a : (atColor j).val = 2*j+1 := by
        rw [s₁]
        change (WalkPerm.flip word cap (word (2*j)) (atBin j)).val = _
        rw [WalkPerm.flip_forward word cap _ _ (by rw [eq]; exact ⟨by omega,rfl⟩),eq]
      have b : atBin (j+1) = (p (word (2*j+1))).symm (atColor j) := by
        rw [s₂,Equiv.symm_apply_apply]
      rw [b]
      change (WalkPerm.flip word cap (word (2*j+1)) (atColor j)).val = _
      rw [WalkPerm.flip_forward word cap _ _ (by rw [a]; exact ⟨by omega,rfl⟩),a]
      omega
  have c : atBin 0 = atBin m := by dsimp [atBin,g]; rw [closed]
  have endpos := progresses m (by omega)
  have startpos := progresses 0 (by omega)
  rw [c] at startpos
  omega
end Voltage
/-- With r=k+1, the constructed board must cross r pure original bins before sorting. -/
theorem finite_designs : Designs := by
  classical
  intro k
  let r := k+1
  let N := 4*r
  let G := Voltage.Sheet N
  let n := Cubic.Count G
  let m := Fintype.card G
  let L := Cubic.layout G (Voltage.shift N) k
  have size : N+1 ≤ m := Voltage.many N
  have n_eq : n = 3*m := rfl
  have rpos : 0 < r := by dsimp [r]; omega
  have rn : r ≤ n := by dsimp [N] at size; omega
  have free : ¬ L.Return (2*r) := Voltage.no_return N k (2*r) (by dsimp [N]; omega)
  refine ⟨n,m,r,L,by omega,Cubic.full_card G k,Cubic.full_spec G,
    Cubic.triples G (Voltage.shift N) k,rn,?_⟩
  intro U sub lo hi
  have grow := L.expand_of_peels (L.peels_of_no_return _ free) U sub
    (card_pos.mp (by omega)) hi
  dsimp [r] at grow ⊢
  omega

/-- No uniform number of spares sorts all height-three openings, for either move rule. -/
theorem height_three_negative : HeightThreeNegative := answer_from_designs finite_designs

def DivisibleOpening {n k : ℕ} (S : Board (Fin (n+k)) (Fin n)) : Prop :=
  (∀ i : Fin (n+k), i.val < n → (S i).length = 3) ∧
  (∀ i : Fin (n+k), n ≤ i.val → S i = []) ∧ ∀ c, 3 ∣ mass S c

/-- Literal negation even when colors may have arbitrary multiplicities divisible by three.
    Unused names in the finite palette have multiplicity zero. -/
theorem no_uniform_spares :
    ¬ ∃ k : ℕ, ∀ n : ℕ, 0 < n → ∀ S : Board (Fin (n+k)) (Fin n), DivisibleOpening S →
      ∃ T, (Reach S T ∨ WaterReach S T) ∧ Sorted T := by
  rintro ⟨k,h⟩
  obtain ⟨n,hn,S,⟨hf,he,hc⟩,bad⟩ := height_three_negative k
  have good : DivisibleOpening S := ⟨hf,he,fun c => by simp [hc c]⟩
  obtain ⟨T,p,sorted⟩ := h n hn S good
  exact bad T p sorted

#print axioms Layout.bottleneck
#print axioms Layout.seven_quarters_obstruction
#print axioms Voltage.no_return
#print axioms finite_designs
#print axioms height_three_negative
#print axioms no_uniform_spares
end Water
