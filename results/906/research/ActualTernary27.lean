import Init

/-!
# Open Math Chat 906 — the exact ternary chip-firing maximum

Lean 4.36.0, core library only. The main theorem is
ActualTernary27.exact_terminal_maximum. It quantifies over terminal words on
the infinite ordered ternary tree. The chronological firing rule, arbitrary
interleavings, absence of a legal move, leaf order, full permutation, explicit
27-step witness, and upper bound are all expressed below.

The auxiliary theorem table_correspondence gives both directions for whole
leaf words. Each local table has three strictly increasing chip rows with
strictly increasing columns. The order-preserving conversion between labels
and their 1-based ranks in a nine-chip branch is branch_rank_table together
with branch_rank_order. The formal proof of the maximum uses the actual
histories directly. The final axiom reports identify the Lean foundations used.

The report at the end records the independent priority and scope checks.
-/

/- Legal histories on the infinite ordered ternary tree. Labels 0..26 are the
   published labels 1..27 shifted by one. A vertex address is recorded backwards,
   so the d-th child of v has address d :: v. -/
namespace ActualTernary27

abbrev Dir := Fin 3
abbrev Chip := Fin 27
abbrev Vertex := List Dir
structure Triple where
  lo : Chip
  mid : Chip
  hi : Chip
  deriving DecidableEq, Repr

def Triple.pick (t : Triple) (d : Dir) : Chip :=
  if d = 0 then t.lo else if d = 1 then t.mid else t.hi

def Triple.chips (t : Triple) : List Chip := [t.lo, t.mid, t.hi]
def Triple.Ordered (t : Triple) : Prop := t.lo < t.mid ∧ t.mid < t.hi

private theorem three (i : Dir) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ d : Dir, d = 0 ∨ d = 1 ∨ d = 2) i

theorem Triple.pick_mem (t : Triple) (d : Dir) : t.pick d ∈ t.chips := by
  rcases three d with rfl | rfl | rfl <;> simp [pick, chips]

theorem Triple.strict {t : Triple} (h : t.Ordered) {a b : Dir}
    (hab : a < b) : t.pick a < t.pick b := by
  obtain ⟨hm,hn⟩ := h
  rcases three a with rfl | rfl | rfl <;> rcases three b with rfl | rfl | rfl <;>
    simp_all [pick] <;> exact Nat.lt_trans hm hn

abbrev History := Vertex → List Triple
def empty : History := fun _ => []
def spent (h : History) (v : Vertex) := (h v).flatMap Triple.chips
def incoming (h : History) : Vertex → List Chip
  | [] => List.finRange 27
  | b :: v => (h v).map (fun t => t.pick b)
def record (h : History) (v : Vertex) (t : Triple) : History := fun w =>
  if w = v then t :: h w else h w

/-- The selected chips are sorted, have arrived, and are distinct from every
    chip already spent at the vertex. The log starts with no repeated labels. -/
def Allowed (h : History) (v : Vertex) (t : Triple) : Prop :=
  t.Ordered ∧ (t.chips ++ spent h v).Nodup ∧ ∀ x ∈ t.chips, x ∈ incoming h v
instance {h v t} : Decidable (Allowed h v t) := by
  unfold Allowed Triple.Ordered
  infer_instance

inductive Reach : History → Prop where
  | start : Reach empty
  | fire {h v t} : Reach h → Allowed h v t → Reach (record h v t)

def At (h : History) (v : Vertex) (x : Chip) := x ∈ incoming h v ∧ x ∉ spent h v
def Stable (h : History) := ∀ v t, ¬ Allowed h v t

theorem input_grows (h : History) (v : Vertex) (t : Triple) (w : Vertex) :
    incoming h w ⊆ incoming (record h v t) w := by
  cases w with
  | nil => exact fun _ hx => hx
  | cons d p =>
    by_cases he : p = v
    · subst p
      simp [incoming, record]
    · simp [incoming, record, he]

theorem history_invariant {h : History} (hr : Reach h) (w : Vertex) :
    (spent h w).Nodup ∧ spent h w ⊆ incoming h w ∧
      ∀ t ∈ h w, t.Ordered := by
  induction hr generalizing w with
  | start => simp [spent, empty]
  | @fire h v t reachable ha ih =>
    obtain ⟨hd, hs, ho⟩ := ih w
    obtain ⟨ht, hnew, has⟩ := ha
    have grows := input_grows h v t w
    by_cases hw : w = v
    · subst w
      simp only [spent, record, ite_true, List.flatMap_cons] at *
      refine ⟨hnew, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact grows (has x hx)
        · exact grows (hs hx)
      · intro a ha
        rcases List.mem_cons.mp ha with hx | hx
        · exact hx ▸ ht
        · exact ho a hx
    · simp only [spent, record, ite_eq_right hw] at *
      exact ⟨hd, fun {_} hx => grows (hs hx), ho⟩

theorem received {h : History} (hr : Reach h) {v t}
    (ht : t ∈ h v) (d : Dir) : t.pick d ∈ incoming h v :=
  (history_invariant hr v).2.1 (List.mem_flatMap.mpr ⟨t, ht, t.pick_mem d⟩)

theorem spent_length (h : History) (v : Vertex) :
    (spent h v).length = 3 * (h v).length := by
  unfold spent
  induction h v with
  | nil => rfl
  | cons t ts ih => simp [Triple.chips, ih, Nat.mul_succ]

theorem capacity {h : History} (hr : Reach h) (v : Vertex) :
    3 * (h v).length ≤ (incoming h v).length := by
  rw [← spent_length]
  have ok := history_invariant hr v
  exact ok.1.length_le_of_subset ok.2.1

def cap : Vertex → Nat
  | [] => 9
  | [_] => 3
  | [_,_] => 1
  | _ => 0

theorem cap_bound {h : History} (hr : Reach h) (v : Vertex) :
    (h v).length ≤ cap v := by
  induction v with
  | nil =>
    have hc := capacity hr []
    simp [incoming] at hc
    change _ ≤ 9
    omega
  | cons d p ih =>
    have hc := capacity hr (d :: p)
    simp only [incoming, List.length_map] at hc
    cases p with
    | nil => change _ ≤ 3; change _ ≤ 9 at ih; omega
    | cons e q =>
      cases q with
      | nil => change _ ≤ 1; change _ ≤ 3 at ih; omega
      | cons f z =>
        cases z <;> simp only [cap] at ih ⊢ <;> omega

/-- Counting a threshold after a legal dispersion is the child's local rank.
    Both this comparison and the membership witness use the actual fired triples. -/
def childRank (h : History) (v : Vertex) (b : Dir) (x : Chip) :=
  (h v).countP (fun t => decide (t.pick b ≤ x))

private theorem count_strict {α} (xs : List α) {p q : α → Bool}
    (incl : ∀ a ∈ xs, p a = true → q a = true)
    (extra : ∃ a ∈ xs, p a = false ∧ q a = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at extra
  | cons a xs ih =>
    have itail : ∀ b ∈ xs, p b = true → q b = true :=
      fun b hb => incl b (List.mem_cons_of_mem _ hb)
    have ia := incl a (List.mem_cons_self ..)
    have le := List.countP_mono_left itail
    obtain ⟨b,hb,hp,hq⟩ := extra
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [hp, hq] <;> omega
    · have hlt := ih itail ⟨b, hb, hp, hq⟩
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

theorem rank_falls {h : History} (hr : Reach h) {v b d x y}
    (hbd : b ≤ d) (hyx : y < x) (memx : x ∈ incoming h (b :: v)) :
    childRank h v d y < childRank h v b x := by
  have cmp (t : Triple) (ht : t ∈ h v) : (t.pick b).val ≤ (t.pick d).val := by
    by_cases he : b = d
    · simp [he]
    · exact Nat.le_of_lt (t.strict ((history_invariant hr v).2.2 t ht)
        (Nat.lt_of_le_of_ne hbd (fun hval => he (Fin.ext hval))))
  apply count_strict
  · intro t ht hp
    simp only [decide_eq_true_eq] at hp ⊢
    exact Nat.le_trans (cmp t ht) (Nat.le_trans hp (Nat.le_of_lt hyx))
  · obtain ⟨t, ht, hs⟩ := List.mem_map.mp memx
    refine ⟨t, ht, ?_, ?_⟩
    · simp only [decide_eq_false_iff_not]
      have c := cmp t ht
      rw [hs] at c
      exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le hyx c)
    · simp [hs]

theorem rank_pos {h : History} {v b x} (memx : x ∈ incoming h (b :: v)) :
    0 < childRank h v b x := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp memx
  exact List.countP_pos_iff.mpr ⟨t, ht, by simp [he]⟩

structure Cell where
  b : Dir
  r : Dir
  c : Dir
  deriving DecidableEq

def Cell.group (p : Cell) := 3*p.b.val + p.r.val
def Cell.pos (p : Cell) := 3*p.group + p.c.val
def Cell.vertex (p : Cell) : Vertex := [p.c, p.r, p.b]

theorem routed {h : History} (hr : Reach h) {p : Cell} {x : Chip}
    (hx : At h p.vertex x) : ∃ t ∈ h [p.b], t.pick p.r = x := by
  obtain ⟨s, hs, hsc⟩ := List.mem_map.mp hx.1
  obtain ⟨t, ht, htr⟩ := List.mem_map.mp (received hr hs p.c)
  exact ⟨t, ht, htr.trans hsc⟩

theorem in_branch {h : History} (hr : Reach h) {p : Cell} {x : Chip}
    (hx : At h p.vertex x) : x ∈ incoming h [p.b] := by
  obtain ⟨t, ht, he⟩ := routed hr hx
  exact he ▸ received hr ht p.r

private theorem eq_of_one {α} {xs : List α} (hl : xs.length ≤ 1)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  have hp := List.length_pos_of_mem ha
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
  simp_all

theorem descend {h : History} (hr : Reach h) {p q : Cell} {x y : Chip}
    (hx : At h p.vertex x) (hy : At h q.vertex y)
    (hpq : p.pos < q.pos) (hyx : y < x) :
    p.group < q.group ∧ childRank h [] q.b y < childRank h [] p.b x := by
  unfold Cell.pos Cell.group at hpq
  have hb : p.b.val ≤ q.b.val := by omega
  refine ⟨?_, rank_falls hr hb hyx (in_branch hr hx)⟩
  by_cases hg : p.group < q.group
  · exact hg
  · unfold Cell.group at hg
    have eb : p.b = q.b := Fin.ext (by omega)
    have er : p.r = q.r := Fin.ext (by omega)
    have ec : p.c.val < q.c.val := by omega
    obtain ⟨s, hs, hsc⟩ := List.mem_map.mp hx.1
    obtain ⟨t, ht, htc⟩ := List.mem_map.mp hy.1
    change s ∈ h [p.r,p.b] at hs
    change t ∈ h [q.r,q.b] at ht
    rw [← eb, ← er] at ht
    have lim : (h [p.r,p.b]).length ≤ 1 := cap_bound hr _
    have est : s = t := eq_of_one lim hs ht
    subst t
    have ord := s.strict ((history_invariant hr _).2.2 _ hs) ec
    change s.pick p.c = x at hsc
    change s.pick q.c = y at htc
    rw [hsc, htc] at ord
    exact False.elim ((Nat.lt_asymm ord) hyx)

theorem early_rank {h : History} (hr : Reach h) {p : Cell} {x}
    (hx : At h p.vertex x) (r : p.r < 2) : childRank h [] p.b x ≤ 8 := by
  obtain ⟨t, ht, he⟩ := routed hr hx
  have higher := t.strict ((history_invariant hr _).2.2 _ ht) r
  rw [he] at higher
  have hlt := rank_falls hr (Nat.le_refl p.b.val) higher (received hr ht 2)
  have le : childRank h [] p.b (t.pick 2) ≤ (h []).length := List.countP_le_length
  have bound : (h []).length ≤ 9 := cap_bound hr []
  omega

theorem late_rank {h : History} (hr : Reach h) {p : Cell} {x}
    (hx : At h p.vertex x) (r : 0 < p.r) : 2 ≤ childRank h [] p.b x := by
  obtain ⟨t, ht, he⟩ := routed hr hx
  have lower := t.strict ((history_invariant hr _).2.2 _ ht) r
  rw [he] at lower
  have hlt := rank_falls hr (Nat.le_refl p.b.val) lower (in_branch hr hx)
  have hp := rank_pos (received hr ht 0)
  omega

def Chain {n : Nat} (h : History) (p : Fin n → Cell) (x : Fin n → Chip) :=
  (∀ i, At h (p i).vertex (x i)) ∧
    ∀ i j, i < j → (p i).pos < (p j).pos ∧ x j < x i

def HasDrop (n : Nat) := ∃ h, Reach h ∧ Stable h ∧
  ∃ (p : Fin n → Cell) (x : Fin n → Chip), Chain h p x

theorem noEight {h : History} (hr : Reach h)
    {p : Fin 8 → Cell} {x : Fin 8 → Chip} (hc : Chain h p x) : False := by
  have step (i j : Fin 8) (lt : i < j) :=
    descend hr (hc.1 i) (hc.1 j) (hc.2 i j lt).1 (hc.2 i j lt).2
  obtain ⟨g01,h01⟩ := step 0 1 (by decide)
  obtain ⟨g12,h12⟩ := step 1 2 (by decide)
  obtain ⟨g23,h23⟩ := step 2 3 (by decide)
  obtain ⟨g34,h34⟩ := step 3 4 (by decide)
  obtain ⟨g45,h45⟩ := step 4 5 (by decide)
  obtain ⟨g56,h56⟩ := step 5 6 (by decide)
  obtain ⟨g67,h67⟩ := step 6 7 (by decide)
  have gMax : (p 7).group ≤ 8 := by unfold Cell.group; omega
  have g1 : (p 1).group ≤ 2 := by omega
  have g6 : 6 ≤ (p 6).group := by omega
  unfold Cell.group at g01 g67 g1 g6
  have r0 : (p 0).r.val < 2 := by omega
  have r7 : 0 < (p 7).r.val := by omega
  have first := early_rank hr (hc.1 0) r0
  have last := late_rank hr (hc.1 7) r7
  omega

theorem upper {n : Nat} (hd : HasDrop n) : n ≤ 7 := by
  by_cases hn : n ≤ 7
  · exact hn
  · obtain ⟨h,hr,_,p,x,hc⟩ := hd
    let e (i : Fin 8) : Fin n := ⟨i.val, by omega⟩
    exact False.elim (noEight hr (p := fun i => p (e i)) (x := fun i => x (e i))
      ⟨fun i => hc.1 (e i), fun i j lt => hc.2 (e i) (e j) lt⟩)

abbrev Event := Vertex × Triple
def replay (h : History) : List Event → History
  | [] => h
  | (v,t) :: rest => replay (record h v t) rest
def checkRun (h : History) : List Event → Bool
  | [] => true
  | (v,t) :: rest => decide (Allowed h v t) && checkRun (record h v t) rest

theorem run_reachable {h : History} (hr : Reach h) (events : List Event)
    (ok : checkRun h events = true) : Reach (replay h events) := by
  induction events generalizing h with
  | nil => exact hr
  | cons e es ih =>
    rcases e with ⟨v,t⟩
    simp only [checkRun, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (hr.fire ok.1) ok.2

def Saturated (h : History) := (h []).length = 9 ∧
  (∀ b : Dir, (h [b]).length = 3) ∧ (∀ r b : Dir, (h [r,b]).length = 1)

theorem saturated_stable {h : History} (hr : Reach h) (full : Saturated h) :
    Stable h := by
  intro v t ha
  have cs := cap_bound (hr.fire ha) v
  simp only [record, ite_true, List.length_cons] at cs
  rcases v with _ | ⟨d,p⟩
  · have hd := full.1
    change _ ≤ 9 at cs
    omega
  · rcases p with _ | ⟨e,q⟩
    · have hd := full.2.1 d
      change _ ≤ 3 at cs
      omega
    · rcases q with _ | ⟨f,z⟩
      · have hd := full.2.2 d e
        change _ ≤ 1 at cs
        omega
      · change _ ≤ 0 at cs
        omega

theorem allowed_iff {h : History} (hr : Reach h) {v t} :
    Allowed h v t ↔ t.Ordered ∧ ∀ x ∈ t.chips, At h v x := by
  constructor
  · rintro ⟨order, disjoint, arrived⟩
    have diff := (List.nodup_append.mp disjoint).2.2
    exact ⟨order, fun x hx => ⟨arrived x hx, fun used => diff x hx x used rfl⟩⟩
  · rintro ⟨order, here⟩
    have distinct : t.chips.Nodup := by
      obtain ⟨hm,mh⟩ := order
      have lh := Nat.lt_trans hm mh
      simp [Triple.chips, Fin.ne_of_lt hm, Fin.ne_of_lt mh, Fin.ne_of_lt lh]
    exact ⟨order, List.nodup_append.mpr ⟨distinct, (history_invariant hr v).1,
      fun a ha b hb hab => (here a ha).2 (hab ▸ hb)⟩, fun x hx => (here x hx).1⟩

def pile (h : History) (v : Vertex) := (incoming h v).filter (fun x => decide (x ∉ spent h v))

theorem pile_mem {h v x} : x ∈ pile h v ↔ At h v x := by simp [pile, At]

theorem input_nodup {h : History} (hr : Reach h) (v : Vertex) : (incoming h v).Nodup := by
  cases v with
  | nil => exact List.nodup_finRange _
  | cons d w =>
    have sub (ts : List Triple) : (ts.map (fun t => t.pick d)).Sublist
        (ts.flatMap Triple.chips) := by
      induction ts with
      | nil => exact .slnil
      | cons t ts ih => exact (List.singleton_sublist.mpr (t.pick_mem d)).append ih
    exact (history_invariant hr w).1.sublist (sub (h w))

theorem pile_balance {h : History} (hr : Reach h) (v : Vertex) :
    (pile h v).length + 3 * (h v).length = (incoming h v).length := by
  let paid := (incoming h v).filter (fun x => decide (x ∈ spent h v))
  have perm : paid.Perm (spent h v) := by
    apply (List.perm_ext_iff_of_nodup ((input_nodup hr v).sublist List.filter_sublist)
      (history_invariant hr v).1).mpr
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨(history_invariant hr v).2.1 hx, hx⟩⟩
  have balance := List.length_eq_countP_add_countP (l := incoming h v)
    (fun x => decide (x ∈ spent h v))
  simp only [List.countP_eq_length_filter, decide_not, decide_eq_true_eq] at balance
  have hp := perm.length_eq
  change ((incoming h v).filter _).length = _ at hp
  unfold pile
  rw [← spent_length]
  simp only [decide_not]
  omega

/-- Sorting a set of labels by scanning the whole finite ordered label set. -/
def ascend (xs : List Chip) := (List.finRange 27).filter (fun x => decide (x ∈ xs))
theorem ascend_mem {xs : List Chip} {x : Chip} : x ∈ ascend xs ↔ x ∈ xs := by
  simp [ascend, List.mem_finRange]
theorem ascend_strict (xs : List Chip) : (ascend xs).Pairwise (· < ·) :=
  List.Pairwise.filter _ (by decide : (List.finRange 27).Pairwise (· < ·))
theorem ascend_perm {xs : List Chip} (hd : xs.Nodup) : (ascend xs).Perm xs :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).sublist List.filter_sublist) hd).mpr
    (fun _ => ascend_mem)

theorem stable_pile {h : History} (hr : Reach h) (st : Stable h) (v : Vertex) :
    (pile h v).length < 3 := by
  let ys := ascend (pile h v)
  have len : ys.length = (pile h v).length :=
    (ascend_perm ((input_nodup hr v).sublist List.filter_sublist)).length_eq
  by_cases short : (pile h v).length < 3
  · exact short
  · have hi (i : Nat) (lt : i < 3) : i < ys.length := by omega
    have located (i : Nat) (lt : i < 3) : At h v (ys[i]'(hi i lt)) :=
      pile_mem.mp (ascend_mem.mp (List.getElem_mem (hi i lt)))
    have sorted := List.pairwise_iff_getElem.mp (ascend_strict (pile h v))
    let t : Triple := ⟨ys[0]'(hi 0 (by decide)), ys[1]'(hi 1 (by decide)), ys[2]'(hi 2 (by decide))⟩
    apply False.elim (st v t ?_)
    apply (allowed_iff hr).mpr
    refine ⟨⟨sorted 0 1 _ _ (by decide), sorted 1 2 _ _ (by decide)⟩, ?_⟩
    intro x hx
    simp only [t, Triple.chips, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h0 | h1 | h2
    · exact h0 ▸ located 0 (by decide)
    · exact h1 ▸ located 1 (by decide)
    · exact h2 ▸ located 2 (by decide)

theorem stable_saturated {h : History} (hr : Reach h) (st : Stable h) : Saturated h := by
  have root := pile_balance hr []
  have small := stable_pile hr st []
  simp only [incoming, List.length_finRange] at root
  have n : (h []).length = 9 := by omega
  have branch (b : Dir) : (h [b]).length = 3 := by
    have eqn := pile_balance hr [b]
    have bound := stable_pile hr st [b]
    simp only [incoming, List.length_map, n] at eqn
    omega
  refine ⟨n, branch, fun r b => ?_⟩
  have eqn := pile_balance hr [r,b]
  have bound := stable_pile hr st [r,b]
  simp only [incoming, List.length_map, branch] at eqn
  omega

theorem terminal_shape {h : History} (hr : Reach h) (st : Stable h) (v : Vertex) :
    (pile h v).length = if v.length = 3 then 1 else 0 := by
  have full := stable_saturated hr st
  have eqn := pile_balance hr v
  cases v with
  | nil => simp [incoming, full.1] at eqn; simp; omega
  | cons d p =>
    simp only [incoming, List.length_map] at eqn
    cases p with
    | nil => simp [full.1, full.2.1] at eqn; simp; omega
    | cons e q =>
      cases q with
      | nil => simp [full.2.1,full.2.2] at eqn; simp; omega
      | cons f z =>
        cases z with
        | nil =>
          have zero : (h [d,e,f]).length ≤ 0 := cap_bound hr _
          simp [full.2.2] at eqn
          simp
          omega
        | cons g w =>
          have zero : (h (e::f::g::w)).length ≤ 0 := cap_bound hr _
          rw [ite_eq_right (by simp <;> omega)]
          omega

/-- The computed cumulative rank is the ordinary one-based position in the
    increasing list of labels which have arrived at a child. -/
private theorem sorted_count (xs : List Chip) (hs : xs.Pairwise (· < ·))
    (i : Nat) (hi : i < xs.length) :
    (xs.countP (fun x => decide (x ≤ xs[i]))) = i+1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have ho := List.pairwise_cons.mp hs
    cases i with
    | zero =>
      have none : xs.countP (fun y => decide (y ≤ x)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        exact Nat.not_le_of_lt (ho.1 y hy)
      simp [none]
    | succ i =>
      have hx : i < xs.length := by simpa using hi
      have hlt := ho.1 _ (List.getElem_mem hx)
      have le : x ≤ xs[i] := Nat.le_of_lt hlt
      simpa [le] using (ih ho.2 i hx)

def sortedChild (h : History) (v : Vertex) (d : Dir) := ascend (incoming h (d :: v))

theorem rank_index {h : History} (hr : Reach h) (v : Vertex) (b : Dir)
    (i : Nat) (hi : i < (sortedChild h v b).length) :
    childRank h v b ((sortedChild h v b)[i]) = i+1 := by
  let x := (sortedChild h v b)[i]
  have eqn := (ascend_perm (input_nodup hr (b::v))).countP_eq (fun c => decide (c ≤ x))
  have count := sorted_count (sortedChild h v b) (ascend_strict _) i hi
  change _ = (incoming h (b::v)).countP (fun c => decide (c ≤ x)) at eqn
  simp only [incoming, List.countP_map] at eqn
  change (h v).countP _ = _
  exact eqn.symm.trans count

/-- Corresponding order statistics in two distinct child rows strictly increase. -/
theorem sorted_columns {h : History} (hr : Reach h) (v : Vertex) {b d : Dir}
    (bd : b < d) (i : Nat)
    (hb : i < (sortedChild h v b).length) (hd : i < (sortedChild h v d).length) :
    (sortedChild h v b)[i] < (sortedChild h v d)[i] := by
  let x := (sortedChild h v b)[i]
  let y := (sortedChild h v d)[i]
  have hx : x ∈ incoming h (b::v) := ascend_mem.mp (List.getElem_mem hb)
  have ix : childRank h v b x = i+1 := rank_index hr v b i hb
  have iy : childRank h v d y = i+1 := rank_index hr v d i hd
  by_cases lt : x.val < y.val
  · exact lt
  · have le : y.val ≤ x.val := by omega
    have eq : childRank h v d y < childRank h v b x := by
      apply count_strict
      · intro t ht hp
        simp only [decide_eq_true_eq] at hp ⊢
        have cmp := t.strict ((history_invariant hr v).2.2 _ ht) bd
        exact Nat.le_trans (Nat.le_of_lt cmp) (Nat.le_trans hp le)
      · obtain ⟨t,ht,he⟩ := List.mem_map.mp hx
        have cmp := t.strict ((history_invariant hr v).2.2 _ ht) bd
        rw [he] at cmp
        exact ⟨t,ht,by simp only [decide_eq_false_iff_not]; exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt le cmp), by simp [he]⟩
    omega

/-- Conversely, a proposed set of ordered columns can be fired at one vertex
    in any specified order, provided its labels are distinct and present there. -/
theorem play_columns {h : History} (hr : Reach h) (v : Vertex) (ts : List Triple)
    (ord : ∀ t ∈ ts, t.Ordered) (nd : (ts.flatMap Triple.chips).Nodup)
    (here : ∀ x ∈ ts.flatMap Triple.chips, At h v x) :
    checkRun h (ts.map (fun t => (v,t))) = true := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih =>
    have split := List.nodup_append.mp nd
    have ha : Allowed h v t := (allowed_iff hr).mpr
      ⟨ord t (by simp), fun x hx => here x (List.mem_append_left _ hx)⟩
    simp only [List.map_cons, checkRun, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨ha, ih (hr.fire ha) (fun s hs => ord s (List.mem_cons_of_mem _ hs)) split.2.1 ?_⟩
    intro x hx
    have old := here x (List.mem_append_right _ hx)
    refine ⟨input_grows h v t v old.1, ?_⟩
    simp only [spent, record, ite_true, List.flatMap_cons, List.mem_append, not_or]
    exact ⟨fun used => split.2.2 x used x hx rfl, old.2⟩

/-- A table at a vertex is a list of columns, one sorted triple per column.
    Coherence checks only the unordered local data and imposes no execution order. -/
def Coherent (h : History) :=
  ∀ v, (spent h v).Nodup ∧ spent h v ⊆ incoming h v ∧ ∀ t ∈ h v, t.Ordered
def Sized (h : History) := ∀ v, (h v).length = cap v
def RowSorted (h : History) := ∀ v d, (incoming h (d::v)).Pairwise (· < ·)

def put (h : History) (v : Vertex) (ts : List Triple) : History := fun w =>
  if w = v then ts else h w

private theorem put_self_inputs (h : History) (v : Vertex) (ts : List Triple) :
    incoming (put h v ts) v = incoming h v := by
  cases v with
  | nil => rfl
  | cons d p =>
    have hp : p ≠ d :: p := by
      intro he
      have eq := congrArg List.length he
      simp at eq
    simp [incoming, put, hp]

private theorem put_reachable {h : History} (hr : Reach h) (v : Vertex)
    (start : h v = []) (ts : List Triple) (ord : ∀ t ∈ ts, t.Ordered)
    (nd : (ts.flatMap Triple.chips).Nodup) (mems : ts.flatMap Triple.chips ⊆ incoming h v) :
    Reach (put h v ts) := by
  induction ts with
  | nil =>
    have eq : put h v [] = h := by funext u; by_cases hu : u=v <;> simp_all [put]
    rwa [eq]
  | cons t ts ih =>
    have ds := List.nodup_append.mp nd
    have tail : Reach (put h v ts) := ih (fun s hs => ord s (by simp [hs])) ds.2.1
      (fun {_} hx => mems (List.mem_append_right _ hx))
    have allow : Allowed (put h v ts) v t := by
      refine ⟨ord t (by simp), ?_, ?_⟩
      · simpa only [spent, put, ite_true, List.flatMap_cons] using nd
      · intro x hx
        rw [put_self_inputs]
        exact mems (List.mem_append_left _ hx)
    have next := tail.fire allow
    have eq : record (put h v ts) v t = put h v (t::ts) := by
      funext w
      by_cases hv : w=v <;> simp_all [put, record]
    rwa [eq] at next

def fill (h goal : History) (vs : List Vertex) : History := fun v =>
  if v ∈ vs then goal v else h v

private theorem fill_reachable {h plan : History} (hr : Reach h) (good : Coherent plan)
    (vs : List Vertex) (nd : vs.Nodup) (start : ∀ v ∈ vs, h v = [])
    (supply : ∀ v ∈ vs, spent plan v ⊆ incoming h v) : Reach (fill h plan vs) := by
  induction vs with
  | nil =>
    have eq : fill h plan [] = h := by funext u; simp [fill]
    rwa [eq]
  | cons v vs ih =>
    have ns := List.nodup_cons.mp nd
    have pre := ih ns.2 (fun w hw => start w (by simp [hw]))
      (fun w hw => supply w (by simp [hw]))
    have grows (p : Vertex) : incoming h p ⊆ incoming (fill h plan vs) p := by
      cases p with
      | nil => exact fun _ hx => hx
      | cons d w =>
        by_cases hw : w ∈ vs
        · simp [incoming, fill, hw, start w (by simp [hw])]
        · simp [incoming, fill, hw]
    have old : (fill h plan vs) v = [] := by simp [fill, ns.1, start v (by simp)]
    have next := put_reachable pre v old (plan v) (good v).2.2 (good v).1
      (fun {_} hx => grows v (supply v (by simp) hx))
    have eq : put (fill h plan vs) v (plan v) = fill h plan (v::vs) := by
      funext u
      by_cases huv : u=v <;> simp_all [put, fill]
    rwa [eq] at next

/-- The vertices of each level. Addresses still list the last edge first. -/
def level : Nat → List Vertex
  | 0 => [[]]
  | n+1 => (level n).flatMap (fun v => (List.finRange 3).map (· :: v))

theorem mem_level (v : Vertex) (n : Nat) : v ∈ level n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [level]
  | succ n ih =>
    cases v with
    | nil => simp [level]
    | cons d p => simp [level, List.mem_flatMap, List.mem_map, List.mem_finRange, ih]

def through (plan : History) (n : Nat) : History := fun v =>
  if v.length < n then plan v else []

private theorem extend_level {plan} (ok : Coherent plan) (n : Nat) (nd : (level n).Nodup)
    (hr : Reach (through plan n)) : Reach (through plan (n+1)) := by
  have hnext : Reach (fill (through plan n) plan (level n)) := by
    apply fill_reachable hr ok _ nd
    · intro v hv
      simp [through, (mem_level _ _).mp hv]
    · intro v hv
      have ev := (mem_level _ _).mp hv
      have eq : incoming (through plan n) v = incoming plan v := by
        cases v with
        | nil => rfl
        | cons d w =>
          have lt : w.length < n := by simpa using ev ▸ Nat.lt_succ_self w.length
          simp [incoming, through, lt]
      rw [eq]
      exact (ok v).2.1
  have eq : fill (through plan n) plan (level n) = through plan (n+1) := by
    funext v
    simp only [fill, through, mem_level]
    by_cases eq : v.length = n
    · simp [eq]
    · by_cases lt : v.length < n
      · simp [eq,lt,show v.length < n+1 by omega]
      · simp [eq,lt,show ¬ v.length < n+1 by omega]
  rwa [eq] at hnext

/-- Every coherent complete collection of these local firing tables admits an
    actual chronological realization, by playing the three internal levels. -/
theorem realize {plan : History} (ok : Coherent plan) (size : Sized plan) : Reach plan := by
  have hz : through plan 0 = empty := by funext v; simp [through, empty]
  have r0 : Reach (through plan 0) := hz ▸ Reach.start
  have r1 := extend_level ok 0 (by decide) r0
  have r2 := extend_level ok 1 (by decide) r1
  have r3 := extend_level ok 2 (by decide) r2
  have eq : through plan 3 = plan := by
    funext v
    cases v with
    | nil => simp [through]
    | cons d p =>
      cases p with
      | nil => simp [through]
      | cons e q =>
        cases q with
        | nil => simp [through]
        | cons f w =>
          have s := size (d::e::f::w)
          change _ = 0 at s
          have none := List.length_eq_zero_iff.mp s
          simp [through, none]
  rwa [eq] at r3

theorem stable_sized {h : History} (hr : Reach h) (st : Stable h) : Sized h := by
  have n := stable_saturated hr st
  intro v
  rcases v with _ | ⟨d,p⟩
  · exact n.1
  · rcases p with _ | ⟨e,q⟩
    · exact n.2.1 d
    · rcases q with _ | ⟨f,w⟩
      · exact n.2.2 d e
      · exact Nat.eq_zero_of_le_zero (cap_bound hr _)

theorem sortedChild_length {h : History} (hr : Reach h) (v : Vertex) (d : Dir) :
    (sortedChild h v d).length = (h v).length := by
  have a := (ascend_perm (input_nodup hr (d::v))).length_eq
  simpa [sortedChild, incoming] using a

def entry {h : History} (hr : Reach h) (v : Vertex) (d : Dir) (i : Fin (h v).length) : Chip :=
  (sortedChild h v d)[i.val]'(by rw [sortedChild_length hr]; exact i.isLt)

def normalize (h : History) (hr : Reach h) : History := fun v =>
  (List.finRange (h v).length).map (fun i =>
    ⟨entry hr v 0 i, entry hr v 1 i, entry hr v 2 i⟩)

theorem rows_normalize {h : History} (hr : Reach h) (v : Vertex) (d : Dir) :
    incoming (normalize h hr) (d :: v) = sortedChild h v d := by
  apply List.ext_getElem
  · simp [incoming, normalize, sortedChild_length hr]
  · intro i h₁ h₂
    rcases three d with rfl | rfl | rfl <;> simp [incoming, normalize, Triple.pick, entry]

theorem input_normalize {h : History} (hr : Reach h) (v : Vertex) :
    (incoming (normalize h hr) v).Perm (incoming h v) := by
  cases v with
  | nil => exact .refl _
  | cons d w => rw [rows_normalize]; exact ascend_perm (input_nodup hr _)

private theorem flatten_rows (ts : List Triple) :
    (ts.flatMap Triple.chips).Perm ((ts.map (fun t => t.pick 0)) ++
       (ts.map (fun t => t.pick 1)) ++ (ts.map (fun t => t.pick 2))) := by
  apply List.perm_iff_count.mpr
  intro x
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.count_append] at ih
    simp [Triple.chips, List.count_cons, Triple.pick, ih] <;> omega

theorem spent_normalize {h : History} (hr : Reach h) (v : Vertex) :
    (spent (normalize h hr) v).Perm (spent h v) := by
  have perm := ((input_normalize hr (0::v)).append (input_normalize hr (1::v))).append
    (input_normalize hr (2::v))
  exact (flatten_rows _).trans (perm.trans (flatten_rows _).symm)

theorem normal_coherent {h : History} (hr : Reach h) : Coherent (normalize h hr) := by
  intro v
  have eqs := spent_normalize hr v
  have eqi := input_normalize hr v
  have inv := history_invariant hr v
  refine ⟨eqs.nodup_iff.mpr inv.1, fun {_} hx => eqi.mem_iff.mpr
    (inv.2.1 (eqs.mem_iff.mp hx)), ?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨sorted_columns hr v (b:=0) (d:=1) (by decide) i.val _ _,
         sorted_columns hr v (b:=1) (d:=2) (by decide) i.val _ _⟩

def Reads (h : History) (word : Cell → Chip) := ∀ p, At h p.vertex (word p)
def TerminalWord (word : Cell → Chip) := ∃ h, Reach h ∧ Stable h ∧ Reads h word
def ChartWord (word : Cell → Chip) := ∃ chart,
  Sized chart ∧ Coherent chart ∧ RowSorted chart ∧ Reads chart word

/-- Equivalence for the entire leaf word. The right side is finite local
    data: 9,3,1 columns per vertex on the three internal levels, distinct
    used labels partitioning the arrivals, and increasing rows and columns.
    The one-column tables at depth two force the final sorted triples. -/
theorem table_correspondence (word : Cell → Chip) : TerminalWord word ↔ ChartWord word := by
  constructor
  · rintro ⟨h,hr,st,reads⟩
    refine ⟨normalize h hr, ?_, normal_coherent hr, ?_, ?_⟩
    · intro v
      simpa [normalize] using stable_sized hr st v
    · intro v d
      rw [rows_normalize]
      exact ascend_strict _
    · intro p
      obtain ⟨arr,unspent⟩ := reads p
      exact ⟨(input_normalize hr _).mem_iff.mpr arr, fun hx =>
        unspent ((spent_normalize hr _).mem_iff.mp hx)⟩
  · rintro ⟨t,size,localOK,_,reads⟩
    have reach := realize localOK size
    exact ⟨t,reach,saturated_stable reach ⟨size [], fun b => size [b], fun r b => size [r,b]⟩,reads⟩

/-- The original local ranks 1,...,9 in a complete root dispersion identify
    its labels individually, with the same comparison in either representation. -/
theorem branch_rank_order {h : History} (hr : Reach h) {b : Dir} {x y : Chip}
    (hx : x ∈ incoming h [b]) (hy : y ∈ incoming h [b]) :
    childRank h [] b x < childRank h [] b y ↔ x < y := by
  constructor
  · intro lt
    by_cases a : x.val < y.val
    · exact a
    · by_cases eq : x = y
      · subst y; exact False.elim ((Nat.lt_irrefl _) lt)
      · have rev : y.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt a)
          (fun v => eq (Fin.ext v.symm))
        exact False.elim ((Nat.lt_asymm lt) (rank_falls hr (Nat.le_refl b.val) rev hx))
  · exact fun lt => rank_falls hr (Nat.le_refl b.val) lt hy

theorem branch_rank_table {h : History} (hr : Reach h) (st : Stable h) (b : Dir) (x : Chip) :
    x ∈ incoming h [b] ↔ ∃ i : Fin 9, ∃ hi : i.val < (sortedChild h [] b).length,
       (sortedChild h [] b)[i.val] = x ∧ childRank h [] b x = i.val+1 := by
  have sz : (sortedChild h [] b).length = 9 :=
    (sortedChild_length hr [] b).trans (stable_saturated hr st).1
  constructor
  · intro hx
    have hs : x ∈ sortedChild h [] b := ascend_mem.mpr hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨i,by omega⟩,hi,he,he ▸ rank_index hr [] b i hi⟩
  · rintro ⟨i,hi,he,_⟩
    exact he ▸ ascend_mem.mp (List.getElem_mem hi)

def readChip (h : History) (p : Cell) : Chip := (pile h p.vertex).headD 0

theorem read_unique {h : History} (hr : Reach h) (st : Stable h) (p : Cell) (x : Chip) :
    At h p.vertex x ↔ x = readChip h p := by
  have len := terminal_shape hr st p.vertex
  simp only [Cell.vertex, List.length_cons, List.length_nil] at len
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (show (pile h p.vertex).length = 1 from len)
  rw [← pile_mem]
  simp [readChip,hz]

def WordDrop (word : Cell → Chip) (n : Nat) :=
  ∃ p : Fin n → Cell, ∀ i j, i < j → (p i).pos < (p j).pos ∧ word (p j) < word (p i)

theorem drop_iff_word {n : Nat} : HasDrop n ↔
    ∃ word, TerminalWord word ∧ WordDrop word n := by
  constructor
  · rintro ⟨h,hr,st,p,x,loc,chain⟩
    have eqx i := (read_unique hr st (p i) (x i)).mp (loc i)
    refine ⟨readChip h,⟨h,hr,st,fun q => (read_unique hr st q _).mpr rfl⟩,p,?_⟩
    intro i j hij
    simpa only [← eqx] using chain i j hij
  · rintro ⟨word,⟨h,hr,st,reads⟩,p,hp⟩
    exact ⟨h,hr,st,p,fun i => word (p i),fun i => reads (p i),hp⟩

private theorem split_inputs {h : History} (hr : Reach h) (st : Stable h)
    (v : Vertex) (small : v.length < 3) :
    (incoming h (0::v) ++ incoming h (1::v) ++ incoming h (2::v)).Perm (incoming h v) := by
  apply (flatten_rows (h v)).symm.trans
  apply (List.perm_ext_iff_of_nodup (history_invariant hr v).1 (input_nodup hr v)).mpr
  intro x
  constructor
  · exact fun hx => (history_invariant hr v).2.1 hx
  · intro hx
    by_cases hu : x ∈ spent h v
    · exact hu
    · have hm := pile_mem.mpr (show At h v x from ⟨hx, hu⟩)
      have len := List.length_pos_of_mem hm
      have hy := terminal_shape hr st v
      rw [ite_eq_right (by omega)] at hy
      omega

private def frontier (h : History) (v : Vertex) : Nat → List Chip
  | 0 => incoming h v
  | k+1 => frontier h (0::v) k ++ frontier h (1::v) k ++ frontier h (2::v) k

private theorem frontier_perm {h : History} (hr : Reach h) (st : Stable h)
    (v : Vertex) (k : Nat) (lim : v.length+k ≤ 3) : (frontier h v k).Perm (incoming h v) := by
  induction k generalizing v with
  | zero => exact .refl _
  | succ k ih =>
    have ok (d : Dir) : (d::v).length+k ≤ 3 := by simp; omega
    exact (((ih _ (ok 0)).append (ih _ (ok 1))).append (ih _ (ok 2))).trans
      (split_inputs hr st v (by omega))

def leafList (word : Cell → Chip) : List Chip :=
  (List.finRange 3).flatMap (fun b => (List.finRange 3).flatMap
    (fun r => (List.finRange 3).map (fun c => word ⟨b,r,c⟩)))

theorem leaf_permutation {word : Cell → Chip} (hw : TerminalWord word) :
    (leafList word).Perm (List.finRange 27) := by
  obtain ⟨h,hr,st,reads⟩ := hw
  have singleton (b r c : Dir) : incoming h [c,r,b] = [word ⟨b,r,c⟩] := by
    have n := (stable_saturated hr st).2.2 r b
    have len : (incoming h [c,r,b]).length = 1 := by simpa [incoming] using n
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp len
    have mem := (reads ⟨b,r,c⟩).1
    change word ⟨b,r,c⟩ ∈ incoming h [c,r,b] at mem
    rw [ha] at mem
    simpa [List.mem_singleton.mp mem] using ha
  have dirs : List.finRange 3 = ([0,1,2] : List Dir) := by decide
  have eq : frontier h [] 3 = leafList word := by simp [frontier, leafList, dirs, singleton]
  rw [← eq]
  exact frontier_perm hr st [] 3 (by decide)

theorem leaf_lookup (word : Cell → Chip) (p : Cell) :
    (leafList word)[p.pos]? = some (word p) := by
  rcases p with ⟨b,r,c⟩
  rcases three b with rfl | rfl | rfl <;>
    rcases three r with rfl | rfl | rfl <;>
      rcases three c with rfl | rfl | rfl <;> rfl

/-- A chronological certificate, with all vertices and three selected labels
    specified at every step. Numeric chip labels in this file start at zero. -/
def certificate : List Event :=
  [([], ⟨0,1,2⟩),
   ([], ⟨3,4,5⟩),
   ([], ⟨6,7,8⟩),
   ([], ⟨9,10,11⟩),
   ([], ⟨12,13,14⟩),
   ([], ⟨15,16,17⟩),
   ([], ⟨18,19,20⟩),
   ([], ⟨21,22,23⟩),
   ([], ⟨24,25,26⟩),
   ([0], ⟨0,9,15⟩),
   ([0], ⟨3,12,18⟩),
   ([0], ⟨6,21,24⟩),
   ([1], ⟨1,7,10⟩),
   ([1], ⟨4,13,22⟩),
   ([1], ⟨16,19,25⟩),
   ([2], ⟨2,5,20⟩),
   ([2], ⟨8,14,23⟩),
   ([2], ⟨11,17,26⟩),
   ([0,0], ⟨0,3,6⟩),
   ([1,0], ⟨9,12,21⟩),
   ([2,0], ⟨15,18,24⟩),
   ([0,1], ⟨1,4,16⟩),
   ([1,1], ⟨7,13,19⟩),
   ([2,1], ⟨10,22,25⟩),
   ([0,2], ⟨2,8,11⟩),
   ([1,2], ⟨5,14,17⟩),
   ([2,2], ⟨20,23,26⟩)]

def witness := replay empty certificate
def places (i : Fin 7) : Cell :=
  ([⟨0,1,2⟩,⟨0,2,1⟩,⟨1,0,2⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨2,0,1⟩,⟨2,1,0⟩] :
    List Cell).getD i.val ⟨0,0,0⟩
def labels (i : Fin 7) : Chip := ([21,18,16,13,10,8,5] : List Chip).getD i.val 0

set_option maxRecDepth 16000 in
theorem witness_reachable : Reach witness :=
  run_reachable .start certificate (by decide)

theorem witness_saturated : Saturated witness := by unfold Saturated; decide

theorem attained : HasDrop 7 := by
  refine ⟨witness, witness_reachable, saturated_stable witness_reachable witness_saturated,
    places, labels, ?_⟩
  unfold Chain At
  decide

theorem exact_maximum : HasDrop 7 ∧ ∀ n, HasDrop n → n ≤ 7 :=
  ⟨attained, fun _ hn => upper hn⟩

def endWord (p : Cell) : Chip :=
  ([0,3,6,9,12,21,15,18,24,1,4,16,7,13,19,10,22,25,2,8,11,5,14,17,20,23,26] :
    List Chip).getD p.pos 0

theorem full_witness : certificate.length = 27 ∧ TerminalWord endWord := by
  refine ⟨by decide,witness,witness_reachable,
    saturated_stable witness_reachable witness_saturated,?_⟩
  have all : ∀ b r c : Dir, At witness (Cell.vertex ⟨b,r,c⟩) (endWord ⟨b,r,c⟩) := by
    unfold At
    decide
  intro ⟨b,r,c⟩
  exact all b r c

theorem exact_terminal_maximum :
    (∃ word, TerminalWord word ∧ WordDrop word 7) ∧
    (∀ word n, TerminalWord word → WordDrop word n → n ≤ 7) :=
  ⟨drop_iff_word.mp attained, fun w _ h d => upper (drop_iff_word.mpr ⟨w,h,d⟩)⟩

#print axioms allowed_iff
#print axioms terminal_shape
#print axioms table_correspondence
#print axioms branch_rank_table
#print axioms branch_rank_order
#print axioms witness_reachable
#print axioms full_witness
#print axioms leaf_permutation
#print axioms exact_maximum
#print axioms exact_terminal_maximum
end ActualTernary27
