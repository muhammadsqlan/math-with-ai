import Init

namespace Floridian1063

abbrev Piles := List Nat

def separated (x : Piles) : Prop :=
  ∀ k, k ∈ x → k + 1 ∉ x

def positiveSeparated (x : Piles) : Prop :=
  0 ∉ x ∧ separated x

def lowerOne : Nat → Option Nat
  | k+2 => some (k+1)
  | _ => none

abbrev lower (x : Piles) := x.filterMap lowerOne

def Forced (x y : Piles) : Prop :=
  y.Perm (x.length :: lower x)

def Selection (x y : Piles) (s : Nat) : Prop :=
  ∃ picked kept : Piles, x.Perm (picked ++ kept) ∧ s = picked.length ∧
    y.Perm (s :: (lower picked ++ kept))

def Alpha (x y : Piles) : Prop :=
  ∃ s, 0 < s ∧ ¬ x.Perm y ∧ Selection x y s

private theorem lower_mem {x : Piles} {k : Nat} :
    k ∈ lower x ↔ 0 < k ∧ k+1 ∈ x := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    match a with
    | 0 | 1 => simp [lowerOne] at h
    | b+2 =>
      simp [lowerOne] at h
      subst k
      exact ⟨by omega, ha⟩
  · rintro ⟨hk, hx⟩
    cases k with
    | zero => omega
    | succ k => exact ⟨k+2, hx, rfl⟩

private theorem lower_short {x : Piles} (h : 1 ∈ x) :
    (lower x).length < x.length := by
  exact List.length_filterMap_lt_length_iff_exists.mpr ⟨1, h, rfl⟩

private theorem forced_length {x y : Piles} (f : Forced x y) :
    y.length ≤ x.length+1 := by
  have h := f.length_eq
  simp only [List.length_cons] at h
  have := List.length_filterMap_le lowerOne x
  dsimp [lower] at h
  omega

private theorem forced_growth {x y : Piles} (f : Forced x y)
    (g : y.length = x.length+1) : 1 ∉ x := by
  intro h
  have e := f.length_eq
  simp only [List.length_cons] at e
  have := lower_short h
  omega

private theorem born {x y : Piles} (f : Forced x y) : x.length ∈ y :=
  f.mem_iff.mpr List.mem_cons_self

private theorem earlier {x y : Piles} (f : Forced x y) {k : Nat} (hy : k ∈ y) :
    k = x.length ∨ k+1 ∈ x := by
  rcases List.mem_cons.mp (f.mem_iff.mp hy) with hk | hk
  · exact Or.inl hk
  · exact Or.inr (lower_mem.mp hk).2

private theorem survives {x y : Piles} (f : Forced x y) {k : Nat}
    (hk : 0 < k) (hin : k+1 ∈ x) : k ∈ y :=
  f.mem_iff.mpr (List.mem_cons_of_mem _ (lower_mem.mpr ⟨hk, hin⟩))

private theorem selection_lengths {x y : Piles} {s : Nat} (a : Selection x y s) :
    s ≤ x.length ∧ y.length ≤ x.length+1 := by
  obtain ⟨u,v,h,rfl,j⟩ := a
  have e := h.length_eq
  have f := j.length_eq
  simp only [List.length_append, List.length_cons] at e f
  have := List.length_filterMap_le lowerOne u
  dsimp [lower] at f
  omega

private theorem selection_full {x y : Piles} {s : Nat} (a : Selection x y s)
    (e : s = x.length) : Forced x y := by
  obtain ⟨u,v,h,rfl,j⟩ := a
  have eqLen := h.length_eq
  simp only [List.length_append] at eqLen
  have vz : v.length = 0 := by omega
  have : v = [] := List.length_eq_zero_iff.mp vz
  subst v
  simp at h j
  unfold Forced
  rw [← e]
  exact j.trans ((h.symm.filterMap lowerOne).cons _)

private theorem selection_growth {x y : Piles} {s : Nat} (a : Selection x y s)
    (g : y.length = x.length+1) (hin : 1 ∈ x) : 1 ∈ y := by
  obtain ⟨u,v,h,rfl,j⟩ := a
  rcases List.mem_append.mp (h.mem_iff.mp hin) with hu | hv
  · have e := h.length_eq
    have f := j.length_eq
    simp only [List.length_append, List.length_cons] at e f
    have := lower_short hu
    omega
  · exact j.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hv)))

private theorem selection_earlier {x y : Piles} {s k : Nat} (a : Selection x y s)
    (hy : k ∈ y) : k = s ∨ ∃ z, z ∈ x ∧ k ≤ z := by
  obtain ⟨u,v,h,_,j⟩ := a
  rcases List.mem_cons.mp (j.mem_iff.mp hy) with he | he
  · exact Or.inl he
  rcases List.mem_append.mp he with hu | hv
  · exact Or.inr ⟨k+1, h.mem_iff.mpr (List.mem_append.mpr (Or.inl (lower_mem.mp hu).2)), by omega⟩
  · exact Or.inr ⟨k, h.mem_iff.mpr (List.mem_append.mpr (Or.inr hv)), Nat.le_refl _⟩

private theorem selection_survives {x y : Piles} {s k : Nat} (a : Selection x y s)
    (hk : 0 < k) (hx : k+1 ∈ x) : k+1 ∈ y ∨ k ∈ y := by
  obtain ⟨u,v,h,_,j⟩ := a
  rcases List.mem_append.mp (h.mem_iff.mp hx) with hu | hv
  · exact Or.inr (j.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append.mpr
      (Or.inl (lower_mem.mpr ⟨hk,hu⟩)))))
  · exact Or.inl (j.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hv))))

private theorem topExists {x : Piles} {k : Nat} (hk : k ∈ x) :
    ∃ m, m ∈ x ∧ ∀ u, u ∈ x → u ≤ m := by
  cases h : x.max? with
  | none =>
    have : x = [] := List.max?_eq_none_iff.mp h
    simp_all
  | some m => exact ⟨m, List.max?_eq_some_iff.mp h⟩

private theorem no_gap_two {d : Piles} (zero : 0 ∉ d) (one : 1 ∉ d)
    (four : 4 ∉ d) (sep : separated d)
    (desc : ∀ j, j+5 ∈ d → j+2 ∈ d ∨ j+1 ∈ d) :
    ∀ k, k ∈ d → k+2 ∉ d := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hkk
    match k with
    | 0 => exact zero hk
    | 1 => exact one hk
    | 2 => exact four hkk
    | j+3 =>
      rcases desc j hkk with h | h
      · exact sep (j+2) h hk
      · exact ih (j+1) (by omega) h hk

private theorem one_largest {b c d a : Piles} {s t : Nat} (sc : separated c)
    (vd : positiveSeparated d) (sa : separated a)
    (bc : Forced b c) (cd : Selection c d t)
    (da : Forced d a) (ab : Selection a b s) :
    ∀ h, h ∈ c → h ≤ b.length := by
  intro h hc
  by_cases ok : h ≤ b.length
  · exact ok
  exfalso
  have freshB := born bc
  have notNext : h ≠ b.length+1 := by
    intro he
    exact sc _ freshB (he ▸ hc)
  rcases earlier bc hc with he | hb
  · omega
  obtain ⟨m,hm,top⟩ := topExists hb
  have high := top _ hb
  have lenBC := forced_length bc
  obtain ⟨tBound,lenCD⟩ := selection_lengths cd
  have lenDA := forced_length da
  obtain ⟨sBound,_⟩ := selection_lengths ab
  have isLast : m = s := by
    rcases selection_earlier ab hm with eq | ⟨u,hu,hmu⟩
    · exact eq
    rcases earlier da hu with eq | hd
    · omega
    rcases selection_earlier cd hd with eq | ⟨v,hv,huv⟩
    · omega
    rcases earlier bc hv with eq | hb'
    · omega
    have := top _ hb'
    omega
  have eqD : d.length = b.length+2 := by omega
  have growBC : c.length = b.length+1 := by omega
  have growCD : d.length = c.length+1 := by omega
  have growDA : a.length = d.length+1 := by omega
  have allAB : Forced a b := selection_full ab (by omega)
  have noOneD := forced_growth da growDA
  have noOneC : 1 ∉ c := fun hx => noOneD (selection_growth cd growCD hx)
  have posB : 0 < b.length := List.length_pos_of_mem hb
  have twoB : 2 ≤ b.length := by
    by_cases he : b.length = 1
    · exact False.elim (noOneC (he ▸ freshB))
    · omega
  have noFour : 4 ∉ d := by
    intro h4
    have h3 := survives da (k:=3) (by decide) h4
    have h2 := survives allAB (k:=2) (by decide) h3
    exact noOneC (survives bc (k:=1) (by decide) h2)
  have desc (j : Nat) (hx : j+5 ∈ d) : j+2 ∈ d ∨ j+1 ∈ d := by
    have u := survives da (k:=j+4) (by omega) hx
    have v := survives allAB (k:=j+3) (by omega) u
    have w := survives bc (k:=j+2) (by omega) v
    exact selection_survives cd (k:=j+1) (by omega) w
  let k := b.length-2
  have ek : b.length = k+2 := by dsimp [k]; omega
  have eqA : a.length = k+5 := by omega
  have eqQ : d.length = k+4 := by omega
  have tallA : k+4 ∈ a := eqQ ▸ born da
  have forbidD : k+4 ∉ d := fun hx => sa (k+3) (survives da (by omega) hx) tallA
  have tallB : k+5 ∈ b := eqA ▸ born allAB
  have tallC := survives bc (k:=k+4) (by omega) tallB
  have tallD : k+3 ∈ d :=
    (selection_survives cd (k:=k+3) (by omega) tallC).resolve_left forbidD
  have smallC : k+2 ∈ c := ek ▸ freshB
  have smallD : k+1 ∈ d :=
    (selection_survives cd (k:=k+1) (by omega) smallC).resolve_left
      (fun hx => vd.2 (k+2) hx tallD)
  exact no_gap_two vd.1 noOneD noFour vd.2 desc (k+1) smallD tallD

theorem fourMoveLargest {b c d a : Piles}
    (vb : positiveSeparated b) (vc : positiveSeparated c)
    (vd : positiveSeparated d) (va : positiveSeparated a)
    (bc : Forced b c) (cd : Alpha c d) (da : Forced d a) (ab : Alpha a b) :
    (b.length ∈ c ∧ ∀ h, h ∈ c → h ≤ b.length) ∧
    (d.length ∈ a ∧ ∀ h, h ∈ a → h ≤ d.length) := by
  obtain ⟨s,_,_,ab⟩ := ab
  obtain ⟨t,_,_,cd⟩ := cd
  exact ⟨⟨born bc, one_largest vc.2 vd va.2 bc cd da ab⟩,
         ⟨born da, one_largest va.2 vb vc.2 da ab bc cd⟩⟩

#print axioms fourMoveLargest
end Floridian1063
