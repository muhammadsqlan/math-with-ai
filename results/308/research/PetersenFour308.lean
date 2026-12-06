import Init

/-! A strong edge coloring with seven colors for every generalized Petersen graph P(n,4), n ≥ 9. -/
namespace PetersenFour

structure Column where
  outer : Fin 7
  inner : Fin 7
  spoke : Fin 7
  deriving DecidableEq

abbrev Word := Nat → Column

/-- The five edges at the endpoints of an outer edge, an inner edge, and a spoke.
    The three center indices are i+1, i+4, and i+4, respectively. -/
def Good (w : Word) (i : Nat) : Prop :=
  [(w i).outer, (w (i+1)).outer, (w (i+2)).outer, (w (i+1)).spoke, (w (i+2)).spoke].Nodup ∧
  [(w i).inner, (w (i+4)).inner, (w (i+8)).inner, (w (i+4)).spoke, (w (i+8)).spoke].Nodup ∧
  [(w (i+3)).outer, (w (i+4)).outer, (w i).inner, (w (i+4)).inner, (w (i+4)).spoke].Nodup

instance (w : Word) (i : Nat) : Decidable (Good w i) := by unfold Good; infer_instance

def period (i : Nat) : Column := ⟨Fin.ofNat 7 i, Fin.ofNat 7 (i+2), Fin.ofNat 7 (i+3)⟩

def Closed (n : Nat) (w : Word) : Prop :=
  (∀ i : Fin n, Good w i.val) ∧ ∀ j : Fin 8, w (n+j.val) = w j.val

def Header (w : Word) : Prop := ∀ j : Fin 8, w j.val = period j.val
instance (n : Nat) (w : Word) : Decidable (Closed n w) := by unfold Closed; infer_instance
instance (w : Word) : Decidable (Header w) := by unfold Header; infer_instance

theorem period_closed : Closed 7 period := by decide

private theorem transfer {f g : Word} {i j : Nat}
    (h : ∀ k, k ≤ 8 → f (i+k) = g (j+k)) (hgood : Good g j) : Good f i := by
  have h0 : f i = g j := by simpa using h 0 (by decide)
  unfold Good
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 8 (by decide)]
  exact hgood

def prepend (w : Word) (t : Nat) : Column :=
  if t < 7 then period t else w (t-7)

private theorem start_prepend {w : Word} (hw : Header w) {t : Nat} (ht : t < 15) :
    prepend w t = period t := by
  unfold prepend
  split
  · rfl
  · rename_i h
    let j : Fin 8 := ⟨t-7, by omega⟩
    have eqt : 7 + j.val = t := by dsimp [j]; omega
    exact (hw j).trans (eqt ▸ (period_closed.2 j).symm)

def Extendible (n : Nat) : Prop := ∃ w, Closed n w ∧ Header w

theorem add_seven {n : Nat} (hn : Extendible n) : Extendible (n+7) := by
  obtain ⟨w, h, hw⟩ := hn
  refine ⟨prepend w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i.val < 7
    · apply transfer (j := i.val) _ (period_closed.1 ⟨i.val,hi⟩)
      intro k hk
      exact start_prepend hw (by omega)
    · apply transfer (j := i.val-7) _ (h.1 ⟨i.val-7, by have := i.isLt; omega⟩)
      intro k hk
      have h1 : ¬ i.val + k < 7 := by omega
      have h2 : i.val + k - 7 = i.val - 7 + k := by omega
      simp [prepend, h1, h2]
  · intro j
    have h1 : ¬ n+7+j.val < 7 := by omega
    have h2 : n+7+j.val-7 = n+j.val := by omega
    rw [start_prepend hw (show j.val < 15 by have := j.isLt; omega)]
    simp only [prepend, h1, ↓reduceIte, h2]
    exact (h.2 j).trans (hw j)
  · intro j
    exact start_prepend hw (by have := j.isLt; omega)

private def fromRows (n : Nat) (a b s : List (Fin 7)) (i : Nat) : Column :=
  ⟨a.getD (i%n) 0, b.getD (i%n) 0, s.getD (i%n) 0⟩

/-- The two periodic base sizes 14 and 21 use the default branch. -/
private def witness : Nat → Word
  | 9 => fromRows 9 [0,1,2,5,0,3,5,6,4] [6,4,0,1,2,1,6,3,0] [5,3,4,6,4,2,1,2,3]
  | 10 => fromRows 10 [0,1,2,3,4,0,2,4,3,2] [1,2,3,5,2,1,5,6,0,4] [4,3,4,0,6,5,6,1,5,6]
  | 11 => fromRows 11 [0,1,2,3,4,0,6,1,2,5,4] [2,2,5,5,5,1,3,3,4,0,6] [6,3,4,0,1,5,2,4,0,3,1]
  | 12 => fromRows 12 [0,1,2,0,1,3,4,1,3,6,5,4] [3,6,5,5,5,0,1,0,6,5,3,6] [2,3,4,3,4,2,0,2,0,4,2,1]
  | 13 => fromRows 13 [0,1,2,0,1,2,5,1,4,5,6,3,4] [5,5,3,4,3,0,1,2,2,1,4,5,5] [2,3,4,3,4,6,0,6,0,3,2,0,1]
  | 15 => fromRows 15 [0,1,2,0,1,2,6,1,4,5,6,4,0,3,4] [5,4,5,4,3,0,1,0,2,2,0,1,6,6,6] [2,3,4,3,4,5,3,5,0,3,2,3,5,1,5]
  | 16 => fromRows 16 [0,1,2,3,4,5,6,0,1,3,4,5,3,4,5,6] [2,3,4,5,6,0,1,2,4,5,6,0,1,6,3,4] [3,4,5,6,0,1,2,3,5,2,0,6,0,1,2,1]
  | 17 => fromRows 17 [0,1,2,3,4,5,6,0,1,3,5,6,2,3,0,2,5] [2,3,4,5,6,0,1,2,5,6,6,1,3,1,2,3,1] [3,4,5,6,0,1,2,3,4,2,0,4,0,4,5,6,4]
  | 18 => fromRows 18 [0,1,2,3,4,5,6,0,1,2,5,0,1,2,6,3,4,5] [2,3,4,5,6,0,1,2,4,5,0,1,2,3,4,5,0,0] [3,4,5,6,0,1,2,3,5,6,3,6,3,4,5,0,1,2]
  | 19 => fromRows 19 [0,1,2,3,4,5,6,0,1,2,3,6,1,4,0,6,3,4,5] [2,3,4,5,6,0,1,2,3,5,6,4,0,2,3,1,2,6,0] [3,4,5,6,0,1,2,3,4,6,5,0,5,3,2,5,1,0,1]
  | 20 => fromRows 20 [0,1,2,3,4,5,6,0,2,4,3,1,2,4,0,2,4,3,6,5] [2,3,4,5,6,0,1,2,3,6,6,4,0,1,2,1,1,2,0,0] [3,4,5,6,0,1,2,3,1,5,0,6,5,3,5,3,6,0,1,2]
  | 22 => fromRows 22 [0,1,2,3,4,5,6,0,2,3,4,5,6,1,0,3,6,2,3,6,4,5] [2,3,4,5,6,0,1,2,3,4,6,6,4,3,4,5,2,1,1,2,3,0] [3,4,5,6,0,1,2,3,1,5,0,1,0,2,5,4,1,5,0,1,0,2]
  | _ => period

set_option maxRecDepth 10000 in
private theorem base_small : ∀ j : Fin 7, Closed (9+j.val) (witness (9+j.val)) := by decide

set_option maxRecDepth 10000 in
private theorem base_large : ∀ j : Fin 7,
    Closed (16+j.val) (witness (16+j.val)) ∧ Header (witness (16+j.val)) := by decide

theorem all_large (j : Nat) : Extendible (16+j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < 7
    · exact ⟨_, base_large ⟨j,h⟩⟩
    · have step := add_seven (ih (j-7) (by omega))
      have heq : 16+(j-7)+7 = 16+j := by omega
      exact heq ▸ step

theorem closed_word (n : Nat) (hn : 9 ≤ n) : ∃ w, Closed n w := by
  by_cases h : n < 16
  · let j : Fin 7 := ⟨n-9, by omega⟩
    have heq : 9+j.val = n := by dsimp [j]; omega
    exact heq ▸ (show ∃ w, Closed (9+j.val) w from ⟨_, base_small j⟩)
  · obtain ⟨w, cw, _⟩ := all_large (n-16)
    have heq : 16+(n-16) = n := by omega
    exact ⟨w, heq ▸ cw⟩

def cyclic (n : Nat) (w : Word) (i : Nat) : Column := w (i % n)

theorem cyclic_good {n : Nat} (hn : 9 ≤ n) {w : Word} (hw : Closed n w) (i : Nat) :
    Good (cyclic n w) i := by
  have hr : i % n < n := Nat.mod_lt _ (by omega)
  apply transfer (j := i % n) _ (hw.1 ⟨_, hr⟩)
  intro k hk
  unfold cyclic
  rw [← Nat.mod_add_mod]
  by_cases h : i % n + k < n
  · rw [Nat.mod_eq_of_lt h]
  · let j : Fin 8 := ⟨i % n + k - n, by omega⟩
    have heq : i % n + k = n + j.val := by dsimp [j]; omega
    have hj : j.val < n := by have := j.isLt; omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    exact (hw.2 j).symm

/-- Cylindrical positions and the two vertex rings and three edge types. -/
inductive Vertex (n : Nat) where
  | u (i : Fin n) | v (i : Fin n)
  deriving DecidableEq

inductive Edge (n : Nat) where
  | outer (i : Fin n) | inner (i : Fin n) | spoke (i : Fin n)
  deriving DecidableEq

def shift {n : Nat} (i : Fin n) (d : Nat) : Fin n :=
  ⟨(i.val+d) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def back {n : Nat} (i : Fin n) (d : Nat) : Fin n := shift i (n-d)

private theorem shift_add {n} (i : Fin n) (a b : Nat) :
    shift (shift i a) b = shift i (a+b) := by
  apply Fin.ext
  simp only [shift, Nat.mod_add_mod, Nat.add_assoc]

private theorem shift_n {n} (i : Fin n) : shift i n = i := by
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

private theorem shift_back {n} (i : Fin n) (d : Nat) (hd : d ≤ n) :
    shift (back i d) d = i := by
  simp only [back, shift_add, Nat.sub_add_cancel hd, shift_n]

private theorem back_shift {n} (i : Fin n) (d : Nat) (hd : d ≤ n) :
    back (shift i d) d = i := by
  unfold back
  rw [shift_add, show d+(n-d)=n by omega, shift_n]

private theorem shift_injective {n d} (hd : d ≤ n) (a b : Fin n) :
    shift a d = shift b d ↔ a = b := by
  constructor
  · intro h
    simpa only [back_shift _ _ hd] using congrArg (fun t => back t d) h
  · rintro rfl
    rfl

private theorem shift_to_back {n d} (hd : d ≤ n) (a b : Fin n) :
    shift a d = b → a = back b d := by
  rintro rfl
  exact (back_shift _ _ hd).symm

def ends {n : Nat} : Edge n → Vertex n × Vertex n
  | .outer i => (.u i, .u (shift i 1))
  | .inner i => (.v i, .v (shift i 4))
  | .spoke i => (.u i, .v i)

/-- Two edges meet when they have a common endpoint. -/
def Meet {n : Nat} (e f : Edge n) : Prop :=
  (ends e).1 = (ends f).1 ∨ (ends e).2 = (ends f).1 ∨
  (ends e).1 = (ends f).2 ∨ (ends e).2 = (ends f).2

/-- The edges incident with at least one endpoint of the middle edge. -/
def neighborhood {n : Nat} : Edge n → List (Edge n)
  | .outer i => [.outer (back i 1), .outer i, .outer (shift i 1), .spoke i, .spoke (shift i 1)]
  | .inner i => [.inner (back i 4), .inner i, .inner (shift i 4), .spoke i, .spoke (shift i 4)]
  | .spoke i => [.outer (back i 1), .outer i, .inner (back i 4), .inner i, .spoke i]

private theorem member_of_meet {n} (hn : 9 ≤ n) (e mid : Edge n) :
    Meet e mid → e ∈ neighborhood mid := by
  have h1 : 1 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  cases e <;> cases mid <;> simp [Meet, ends, neighborhood, shift_injective h1,
    shift_injective h4] <;> grind [shift_to_back h1, shift_to_back h4]

private theorem separate {A B : Type} {c : A → B} {xs : List A} {a b : A}
    (nd : (xs.map c).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : c a ≠ c b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    simp only [List.mem_cons] at ha hb
    rcases ha with hax | has <;> rcases hb with hbx | hbs
    · exact False.elim (hab (hax.trans hbx.symm))
    · subst a
      intro heq
      exact hh.1 (heq ▸ List.mem_map_of_mem hbs)
    · subst b
      intro heq
      exact hh.1 (heq ▸ List.mem_map_of_mem has)
    · exact ih hh.2 has hbs

def color {n : Nat} (w : Word) : Edge n → Fin 7
  | .outer i => (w i.val).outer
  | .inner i => (w i.val).inner
  | .spoke i => (w i.val).spoke

private theorem distinct_near {n : Nat} (hn : 9 ≤ n) {w : Word}
    (h : ∀ i, Good (cyclic n w) i) (mid : Edge n) :
    ((neighborhood mid).map (color w)).Nodup := by
  have h1 : 1 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  cases mid with
  | outer i =>
    let r := back i 1
    have eh : shift r 1 = i := shift_back _ _ h1
    have eh2 : shift r 2 = shift i 1 :=
      calc shift r 2 = shift (shift r 1) 1 := (shift_add r 1 1).symm
           _ = shift i 1 := congrArg (fun t => shift t 1) eh
    have p := (h r.val).1
    change [(w r.val).outer, (w i.val).outer, (w (shift i 1).val).outer,
            (w i.val).spoke, (w (shift i 1).val).spoke].Nodup
    rw [← eh2, ← eh]
    simpa only [cyclic, Nat.mod_eq_of_lt r.isLt, shift] using p
  | inner i =>
    let r := back i 4
    have eh : shift r 4 = i := shift_back _ _ h4
    have eh8 : shift r 8 = shift i 4 :=
      calc shift r 8 = shift (shift r 4) 4 := (shift_add r 4 4).symm
           _ = shift i 4 := congrArg (fun t => shift t 4) eh
    have p := (h r.val).2.1
    change [(w r.val).inner, (w i.val).inner, (w (shift i 4).val).inner,
            (w i.val).spoke, (w (shift i 4).val).spoke].Nodup
    rw [← eh8, ← eh]
    simpa only [cyclic, Nat.mod_eq_of_lt r.isLt, shift] using p
  | spoke i =>
    let r := back i 4
    have eh : shift r 4 = i := shift_back _ _ h4
    have eh3 : shift r 3 = back i 1 := by
      apply shift_to_back h1
      rw [shift_add]
      exact eh
    have p := (h r.val).2.2
    change [(w (back i 1).val).outer, (w i.val).outer, (w r.val).inner,
            (w i.val).inner, (w i.val).spoke].Nodup
    rw [← eh3, ← eh]
    simpa only [cyclic, Nat.mod_eq_of_lt r.isLt, shift] using p

/-- Any two distinct edges meeting a common middle edge have different colors.
    Taking the middle edge to be one of them includes pairs sharing a vertex. -/
def Strong {n : Nat} (c : Edge n → Fin 7) : Prop :=
  ∀ mid e f, e ≠ f → Meet e mid → Meet f mid → c e ≠ c f

theorem seven_strong (n : Nat) (hn : 9 ≤ n) : ∃ c : Edge n → Fin 7, Strong c := by
  obtain ⟨w, hw⟩ := closed_word n hn
  refine ⟨color w, ?_⟩
  intro mid e f hef hem hfm
  exact separate (distinct_near hn (cyclic_good hn hw) mid)
    (member_of_meet hn e mid hem) (member_of_meet hn f mid hfm) hef

#print axioms seven_strong

end PetersenFour
