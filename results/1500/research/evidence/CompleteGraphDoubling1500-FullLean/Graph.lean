import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace Doubled1500
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℕ
def deg (m : Matrix n) (i : Fin n) := ∑ j, m i j
def Local (m : Matrix n) : Prop := ∀ i j, 0 < m i j → deg m i ≠ deg m j
structure Graph (n : ℕ) where
  r : Matrix n
  b : Matrix n
  rsym : ∀ i j, r i j = r j i
  bsym : ∀ i j, b i j = b j i
  rdiag : ∀ i, r i i = 0
  bdiag : ∀ i, b i i = 0
  rlocal : Local r
  blocal : Local b

def pair (a b i j : Fin n) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
instance (a b i j : Fin n) : Decidable (pair a b i j) := by unfold pair; infer_instance
def totalBound (d : Fin n → Fin n → Prop) [DecidableRel d] (i j : Fin n) :=
  if i = j then 0 else if d i j then 2 else 1
def NoDoubling (g : Graph n) : Prop := ∀ i j, g.r i j + g.b i j =
  totalBound (fun _ _ => False) i j
def OneDoubling (g : Graph n) (a b : Fin n) : Prop := ∀ i j, g.r i j + g.b i j =
  totalBound (pair a b) i j

def reindex (g : Graph n) (e : Fin n ≃ Fin n) : Graph n where
  r i j := g.r (e i) (e j)
  b i j := g.b (e i) (e j)
  rsym i j := g.rsym _ _
  bsym i j := g.bsym _ _
  rdiag i := g.rdiag _
  bdiag i := g.bdiag _
  rlocal := by
    intro i j h
    unfold deg
    rw [Equiv.sum_comp e, Equiv.sum_comp e]
    exact g.rlocal _ _ h
  blocal := by
    intro i j h
    unfold deg
    rw [Equiv.sum_comp e, Equiv.sum_comp e]
    exact g.blocal _ _ h

def flip (g : Graph n) : Graph n :=
  ⟨g.b, g.r, g.bsym, g.rsym, g.bdiag, g.rdiag, g.blocal, g.rlocal⟩

theorem reindex_r (g : Graph n) (e : Fin n ≃ Fin n) (i : Fin n) :
    deg (reindex g e).r i = deg g.r (e i) := by
  unfold deg reindex
  exact Equiv.sum_comp e _

theorem reindex_b (g : Graph n) (e : Fin n ≃ Fin n) (i : Fin n) :
    deg (reindex g e).b i = deg g.b (e i) := by
  unfold deg reindex
  exact Equiv.sum_comp e _

theorem degree_total_none (g : Graph n) (h : NoDoubling g) (i : Fin n) :
    deg g.r i + deg g.b i = n-1 := by
  classical
  unfold deg
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => h i j)]
  simp only [totalBound, if_false]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Ne.symm (Finset.mem_erase.mp hj).1))]
  simp

theorem degree_total_one (g : Graph n) {a b : Fin n} (hab : a ≠ b) (h : OneDoubling g a b)
    (i : Fin n) : deg g.r i + deg g.b i = n-1 + if i = a ∨ i = b then 1 else 0 := by
  classical
  have hsplit (j : Fin n) : g.r i j + g.b i j =
      (if i = j then 0 else 1) + (if pair a b i j then 1 else 0) := by
    rw [h]
    unfold totalBound
    by_cases he : i = j
    · subst j
      have hn : ¬ pair a b i i := by unfold pair; aesop
      simp [hn]
    · simp only [he, if_false]
      split <;> rfl
  unfold deg
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    rw [Finset.sum_congr rfl (fun j hj => if_neg (Ne.symm (Finset.mem_erase.mp hj).1))]
    simp
  · by_cases ha : i = a
    · subst i
      simp [pair, hab]
    · by_cases hb : i = b
      · subst i
        simp [pair, hab, ha]
      · simp [pair, ha, hb]

theorem red_distinct (g : Graph n) (i j : Fin n)
    (hpos : 0 < g.r i j + g.b i j)
    (htot : deg g.r i + deg g.b i = deg g.r j + deg g.b j) :
    deg g.r i ≠ deg g.r j := by
  intro he
  by_cases hr : 0 < g.r i j
  · exact g.rlocal _ _ hr he
  · have hb : 0 < g.b i j := by omega
    exact g.blocal _ _ hb (by omega)

noncomputable def keySet {α : Type*} [Fintype α] (f : α → ℕ) := Finset.univ.image f

theorem card_keys {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) :
    (keySet f).card = Fintype.card α := by
  unfold keySet
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ]

noncomputable def keyEquiv {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) :
    α ≃ ↥(keySet f) := by
  classical
  exact Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)
      ⟨fun _ _ h => hf (congrArg Subtype.val h), by
        intro z
        have hz := z.property
        change z.val ∈ Finset.univ.image f at hz
        rw [Finset.mem_image] at hz
        obtain ⟨p, _, hp⟩ := hz
        exact ⟨p, Subtype.ext hp⟩⟩

noncomputable def sorted {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    {k : ℕ} (hk : Fintype.card α = k) : Fin k ≃ α :=
  ((keySet f).orderIsoOfFin ((card_keys f hf).trans hk)).toEquiv.trans (keyEquiv f hf).symm

theorem sorted_lt {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    {k : ℕ} (hk : Fintype.card α = k) : StrictMono (f ∘ sorted f hf hk) := by
  intro i j hij
  let o := (keySet f).orderIsoOfFin ((card_keys f hf).trans hk)
  have hv (z : ↥(keySet f)) : f ((keyEquiv f hf).symm z) = z.val :=
    congrArg Subtype.val ((keyEquiv f hf).apply_symm_apply z)
  change f ((keyEquiv f hf).symm (o i)) < f ((keyEquiv f hf).symm (o j))
  rw [hv, hv]
  exact o.strictMono hij

def special (a b i : Fin n) : Prop := i = a ∨ i = b
instance (a b : Fin n) : DecidablePred (special a b) := fun i => by unfold special; infer_instance

theorem card_special (a b : Fin n) (hab : a ≠ b) :
    Fintype.card {i // special a b i} = 2 := by
  classical
  have he : {i // special a b i} = ↥({a,b} : Finset (Fin n)) := by
    congr 1
    funext i
    simp [special]
  calc
    Fintype.card {i // special a b i} = Fintype.card ↥({a,b} : Finset (Fin n)) := Fintype.card_congr (Equiv.cast he)
    _ = 2 := by rw [Fintype.card_coe]; simp [hab]

theorem normalize_zero (g : Graph n) (h : NoDoubling g) :
    ∃ g' : Graph n, NoDoubling g' ∧ StrictMono (deg g'.r) := by
  have hi : Function.Injective (deg g.r) := by
    intro i j
    by_contra! he
    exact red_distinct g i j (by rw [h]; simp [totalBound, he.2]) (by
      rw [degree_total_none g h, degree_total_none g h]) he.1
  let e := sorted (deg g.r) hi (Fintype.card_fin n)
  refine ⟨reindex g e, ?_, ?_⟩
  · intro i j
    change g.r (e i) (e j) + g.b (e i) (e j) = _
    rw [h]
    simp [totalBound, e.injective.eq_iff]
  · intro i j hij
    rw [reindex_r, reindex_r]
    exact sorted_lt (deg g.r) hi (Fintype.card_fin n) hij

theorem pair_special (a b : Fin n) (hab : a ≠ b) (i j : Fin n) (hij : i ≠ j) :
    pair a b i j ↔ special a b i ∧ special a b j := by
  unfold pair special
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  · rintro ⟨rfl|rfl, rfl|rfl⟩ <;> aesop

theorem normalize_one (n : ℕ) (hn : 2 ≤ n) (g : Graph n) {a b : Fin n} (hab : a ≠ b)
    (h : OneDoubling g a b) :
    ∃ g' : Graph n,
      (∀ i j, g'.r i j + g'.b i j = totalBound (fun i j : Fin n => i.val < 2 ∧ j.val < 2) i j) ∧
      (∀ i j, i < j → (j.val < 2 ∨ 2 ≤ i.val) → deg g'.r i < deg g'.r j) ∧
      (∀ i j, i.val = 0 → j.val = 1 → g'.r i j = g.r a b) := by
  classical
  let p := special a b
  have eqGroup (i j : Fin n) (hij : i ≠ j) (hp : p i ↔ p j) : deg g.r i ≠ deg g.r j := by
    apply red_distinct
    · rw [h]
      simp only [totalBound, hij, if_false]
      split <;> decide
    · rw [degree_total_one g hab h, degree_total_one g hab h]
      have hh : (i = a ∨ i = b) ↔ (j = a ∨ j = b) := hp
      rw [if_congr hh rfl rfl]
  have hp : Function.Injective (fun i : {i // p i} => deg g.r i.val) := by
    intro i j he
    apply Subtype.ext
    by_cases heq : i.val = j.val
    · exact heq
    · exfalso
      exact eqGroup i.val j.val heq ⟨fun _ => j.property, fun _ => i.property⟩ he
  have hq : Function.Injective (fun i : {i // ¬p i} => deg g.r i.val) := by
    intro i j he
    apply Subtype.ext
    by_cases heq : i.val = j.val
    · exact heq
    · exfalso
      exact eqGroup i.val j.val heq ⟨fun hi => (i.property hi).elim, fun hj => (j.property hj).elim⟩ he
  have hpc : Fintype.card {i // p i} = 2 := card_special a b hab
  have hqc : Fintype.card {i // ¬p i} = n-2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hpc]
  let es := sorted _ hp hpc
  let er := sorted _ hq hqc
  let M : Fin 2 ⊕ Fin (n-2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  let e := M.symm.trans ((es.sumCongr er).trans (Equiv.sumCompl p))
  have emain (i : Fin 2) : e (M (.inl i)) = (es i).val := by simp [e]
  have eother (i : Fin (n-2)) : e (M (.inr i)) = (er i).val := by simp [e]
  have ml (i : Fin 2) : (M (.inl i)).val = i.val := rfl
  have mr (i : Fin (n-2)) : (M (.inr i)).val = 2 + i.val := rfl
  have especial (i : Fin n) : p (e i) ↔ i.val < 2 := by
    obtain ⟨i, rfl⟩ := M.surjective i
    cases i with
    | inl i => rw [emain, ml]; exact ⟨fun _ => i.isLt, fun _ => (es i).property⟩
    | inr i => rw [eother, mr]; exact ⟨fun h => ((er i).property h).elim, fun h => by omega⟩
  refine ⟨reindex g e, ?_, ?_, ?_⟩
  · intro i j
    change g.r (e i) (e j) + g.b (e i) (e j) = _
    rw [h]
    unfold totalBound
    by_cases he : i = j
    · subst j; simp
    · simp only [e.injective.eq_iff, he, if_false]
      apply if_congr ((pair_special a b hab _ _ (e.injective.ne he)).trans ?_) rfl rfl
      exact and_congr (especial i) (especial j)
  · intro i j hij hj
    rw [reindex_r, reindex_r]
    obtain ⟨i, rfl⟩ := M.surjective i
    obtain ⟨j, rfl⟩ := M.surjective j
    cases i <;> cases j
    · rw [emain, emain]
      exact sorted_lt _ hp hpc hij
    · simp only [ml, mr, Fin.lt_def] at hj hij
      omega
    · simp only [ml, mr, Fin.lt_def] at hj hij
      omega
    · rw [eother, eother]
      apply sorted_lt _ hq hqc
      simp only [mr, Fin.lt_def] at hij ⊢
      omega

  · intro i j hi hj
    have hne : i ≠ j := by
      intro h
      rw [h] at hi
      omega
    have hpair : pair a b (e i) (e j) :=
      (pair_special a b hab _ _ (e.injective.ne hne)).2
        ⟨(especial i).2 (by omega), (especial j).2 (by omega)⟩
    change g.r (e i) (e j) = g.r a b
    rcases hpair with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [hi,hj]
    · rw [hi,hj,g.rsym]

theorem total_blue_bitvec {t r b : ℕ} (h : r+b=t) :
    BitVec.ofNat 4 t - BitVec.ofNat 4 r = BitVec.ofNat 4 b := by
  rw [← h, Nat.add_comm r b, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem deg_lt_bv (g : Graph n) {i j : Fin n} (hi : deg g.r i < 16) (hj : deg g.r j < 16)
    (h : deg g.r i < deg g.r j) :
    BitVec.ofNat 4 (deg g.r i) < BitVec.ofNat 4 (deg g.r j) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by simpa using hi), Nat.mod_eq_of_lt (by simpa using hj)]
  exact h

theorem ofNat4_ne {x y : ℕ} (hx : x < 16) (hy : y < 16) (h : x ≠ y) :
    BitVec.ofNat 4 x ≠ BitVec.ofNat 4 y := by
  intro he
  apply h
  have he' := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hx : x < 2^4),
    Nat.mod_eq_of_lt (by simpa using hy : y < 2^4)] at he'
  exact he'

theorem bv_if (c : Bool) :
    BitVec.ofNat 4 (if c then 1 else 0) = (if c then 1 else 0) := by
  cases c <;> rfl

end Doubled1500
