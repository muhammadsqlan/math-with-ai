import Init

namespace Coalescent

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def leaves : Tree → Nat
  | .leaf => 1
  | .fork a b => leaves a + leaves b

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb => simp only [leaves]; omega

def split (n : Nat) : Nat :=
  let p := 2 ^ (n / 2).log2
  if n ≤ 3*p then p else 2*p

theorem split_bounds (n : Nat) (hn : 2 ≤ n) :
    0 < split n ∧ split n < n := by
  have hn' : n/2 ≠ 0 := by omega
  have hp := Nat.log2_self_le hn'
  have hp' : 0 < 2 ^ (n / 2).log2 := Nat.pow_pos (by decide)
  unfold split
  dsimp only
  split <;> omega

def canonical (n : Nat) : Tree :=
  if _h : 2 ≤ n then .fork (canonical (split n)) (canonical (n-split n)) else .leaf
  termination_by n
  decreasing_by all_goals have := split_bounds n _h; omega

theorem canonical_size (n : Nat) (hn : 0 < n) : leaves (canonical n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [canonical]
    split
    next h =>
      have hd := split_bounds n h
      simp only [leaves]
      rw [ih _ hd.2 hd.1, ih _ (by omega) (by omega)]
      omega
    next h => simp only [leaves]; omega

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

theorem sum_mono {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) (n : Nat) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

def join (a b : Nat) (f g : Nat → Nat) (r : Nat) : Nat :=
  sumN a fun i => sumN b fun j => if r ≤ 1+i+j then f i * g j else 0

def count : Tree → Nat → Nat
  | .leaf, r => if r = 0 then 1 else 0
  | .fork a b, r => join (leaves a) (leaves b) (count a) (count b) r

theorem join_mono {f f' g g' : Nat → Nat}
    (hf : ∀ i, f i ≤ f' i) (hg : ∀ j, g j ≤ g' j) (a b r : Nat) :
    join a b f g r ≤ join a b f' g' r := by
  apply sum_mono
  intro i
  apply sum_mono
  intro j
  split
  · exact Nat.mul_le_mul (hf i) (hg j)
  · exact Nat.le_refl _

def Global : Prop := ∀ t r, count (canonical (leaves t)) r ≤ count t r

def SplitLaw : Prop := ∀ a b, 0 < a → 0 < b → ∀ r,
  count (canonical (a+b)) r ≤ count (.fork (canonical a) (canonical b)) r

theorem global_iff_splits : Global ↔ SplitLaw := by
  constructor
  · intro h a b ha hb r
    have h' := h (.fork (canonical a) (canonical b)) r
    simp only [leaves, canonical_size a ha, canonical_size b hb] at h'
    exact h'
  · intro h t
    induction t with
    | leaf =>
      have hc : canonical 1 = .leaf := by rw [canonical]; decide
      intro r
      simp only [leaves, hc, Nat.le_refl]
    | fork a b ia ib =>
      intro r
      have ha := leaves_pos a
      have hb := leaves_pos b
      have h' := h (leaves a) (leaves b) ha hb r
      apply Nat.le_trans h'
      simp only [count, canonical_size _ ha, canonical_size _ hb]
      exact join_mono ia ib _ _ r


def Labels : Tree → Type
  | .leaf => Unit
  | .fork a b => Nat × Labels a × Labels b

def mass : (t : Tree) → Labels t → Nat
  | .leaf, _ => 0
  | .fork a b, (x,u,v) => x + mass a u + mass b v

def legal : (t : Tree) → Labels t → Prop
  | .leaf, _ => True
  | .fork a b, (x,u,v) =>
    legal a u ∧ legal b v ∧ x + mass a u + mass b v < leaves a + leaves b

def fits (t : Tree) (r : Nat) (u : Labels t) : Prop :=
  legal t u ∧ mass t u + r + 1 = leaves t

def row {α β : Type} (xs : List α) (ys : List β) (r i j : Nat) :
    List (Nat × α × β) :=
  if r ≤ 1+i+j then xs.flatMap (fun x => ys.map (fun y => (1+i+j-r,x,y))) else []

theorem row_mem {α β : Type} {xs : List α} {ys : List β} {r i j w : Nat}
    {x : α} {y : β} :
    (w,x,y) ∈ row xs ys r i j ↔
      r ≤ 1+i+j ∧ w = 1+i+j-r ∧ x ∈ xs ∧ y ∈ ys := by
  unfold row
  split <;> rename_i h
  · simp [h, eq_comm, and_comm, and_left_comm, and_assoc]
  · simp [h]

def listings : (t : Tree) → Nat → List (Labels t)
  | .leaf, r => if r = 0 then [()] else []
  | .fork a b, r =>
    (List.range (leaves a)).flatMap fun i =>
      (List.range (leaves b)).flatMap fun j => row (listings a i) (listings b j) r i j

theorem legal_bound {t : Tree} {u : Labels t} (hu : legal t u) : mass t u < leaves t := by
  cases t with
  | leaf => exact Nat.zero_lt_succ 0
  | fork a b => exact hu.2.2

theorem listings_spec (t : Tree) (r : Nat) (u : Labels t) :
    u ∈ listings t r ↔ fits t r u := by
  induction t generalizing r with
  | leaf =>
    cases u
    change (() ∈ (if r = 0 then [()] else ([] : List Unit))) ↔ True ∧ 0+r+1=1
    split <;> simp_all
  | fork a b ha hb =>
    obtain ⟨w,x,y⟩ := u
    change (w,x,y) ∈ (List.range (leaves a)).flatMap (fun i =>
      (List.range (leaves b)).flatMap fun j => row (listings a i) (listings b j) r i j) ↔ _
    simp only [List.mem_flatMap, List.mem_range, row_mem, ha, hb]
    simp only [fits, legal, mass, leaves]
    constructor
    · rintro ⟨i, _, j, _, hr, hw, ⟨hx,hxi⟩, ⟨hy,hyj⟩⟩
      exact ⟨⟨hx,hy,by omega⟩,by omega⟩
    · rintro ⟨⟨hx,hy,_⟩,ht⟩
      have bx := legal_bound hx
      have by' := legal_bound hy
      refine ⟨leaves a - 1 - mass a x, by omega, leaves b - 1 - mass b y, by omega,
        by omega, by omega, ⟨hx,by omega⟩,⟨hy,by omega⟩⟩

theorem rows_length {α : Type} (n : Nat) (f : Nat → List α) :
    ((List.range n).flatMap f).length = sumN n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sumN, ih]

theorem row_length {α β : Type} (xs : List α) (ys : List β) (r i j : Nat) :
    (row xs ys r i j).length = if r ≤ 1+i+j then xs.length*ys.length else 0 := by
  unfold row
  split
  · induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.succ_mul]
      omega
  · rfl

theorem listings_length (t : Tree) : ∀ r, (listings t r).length = count t r := by
  induction t with
  | leaf => intro r; simp only [listings, count]; split <;> rfl
  | fork a b ha hb =>
    intro r
    change ((List.range (leaves a)).flatMap (fun i => (List.range (leaves b)).flatMap
      fun j => row (listings a i) (listings b j) r i j)).length = _
    rw [rows_length]
    apply congrArg (sumN (leaves a))
    funext i
    rw [rows_length]
    apply congrArg (sumN (leaves b))
    funext j
    rw [row_length, ha, hb]

theorem rows_nodup {α β : Type} (xs : List α) (f : α → List β) (key : β → α)
    (hx : xs.Nodup) (hf : ∀ i, (f i).Nodup)
    (hk : ∀ i v, v ∈ f i → key v = i) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have hx' := List.nodup_cons.mp hx
    refine ⟨hf a, ih hx'.2, ?_⟩
    intro x hxa y hys he
    subst y
    obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp hys
    have h : a = b := (hk a x hxa).symm.trans (hk b x hxb)
    exact hx'.1 (h ▸ hb)

theorem row_nodup {α β : Type} (xs : List α) (ys : List β) (r i j : Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) : (row xs ys r i j).Nodup := by
  unfold row
  split
  · let g (x : α) := ys.map fun y => (1+i+j-r,x,y)
    apply rows_nodup xs g (fun p => p.2.1) hx
    · intro x
      change (ys.map _).Nodup
      induction ys with
      | nil => exact List.Pairwise.nil
      | cons y ys ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.mk.injEq,
          true_and, exists_eq_right]
        exact ⟨(List.nodup_cons.mp hy).1, ih (List.nodup_cons.mp hy).2⟩
    · intro x v hv
      obtain ⟨_,_,h⟩ := List.mem_map.mp hv
      exact h ▸ rfl
  · exact List.Pairwise.nil

theorem listings_nodup (t : Tree) : ∀ r, (listings t r).Nodup := by
  induction t with
  | leaf =>
    intro r
    change (if r = 0 then [()] else ([] : List Unit)).Nodup
    split <;> simp
  | fork a b ha hb =>
    intro r
    let f i j := row (listings a i) (listings b j) r i j
    apply rows_nodup _ (fun i => (List.range (leaves b)).flatMap (f i))
        (fun p => leaves a - 1 - mass a p.2.1) List.nodup_range
    · intro i
      apply rows_nodup _ (f i) (fun p => leaves b - 1 - mass b p.2.2) List.nodup_range
      · intro j; exact row_nodup _ _ _ _ _ (ha i) (hb j)
      · rintro j ⟨w,x,y⟩ hp
        have he := ((listings_spec b j y).mp (row_mem.mp hp).2.2.2).2
        dsimp only
        omega
    · rintro i ⟨w,x,y⟩ hp
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
      have he := ((listings_spec a i x).mp (row_mem.mp hj).2.2.1).2
      dsimp only
      omega

def Registered : Prop := ∀ t, 2 ≤ leaves t →
  (listings (canonical (leaves t)) 0).length ≤ (listings t 0).length

theorem registered_of_global (h : Global) : Registered := by
  intro t _
  simpa only [listings_length] using h t 0


def table : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [1, 1]
  | 3 => [2, 2, 1]
  | 4 => [4, 4, 3, 1]
  | 5 => [10, 10, 8, 4, 1]
  | 6 => [24, 24, 20, 12, 5, 1]
  | 7 => [60, 60, 52, 36, 18, 6, 1]
  | 8 => [144, 144, 128, 96, 56, 24, 7, 1]
  | 9 => [396, 396, 356, 276, 174, 86, 32, 8, 1]
  | 10 => [1032, 1032, 936, 744, 496, 272, 120, 40, 9, 1]
  | 11 => [2796, 2796, 2556, 2076, 1448, 856, 424, 168, 50, 10, 1]
  | 12 => [7200, 7200, 6624, 5472, 3952, 2480, 1344, 608, 220, 60, 11, 1]
  | 13 => [19800, 19800, 18360, 15480, 11608, 7640, 4376, 2152, 882, 290, 72, 12, 1]
  | 14 => [51600, 51600, 48144, 41232, 31824, 21840, 13184, 6944, 3144, 1192, 364, 84, 13, 1]
  | 15 => [139800, 139800, 131160, 113880, 90072, 63960, 40408, 22552, 11012, 4628, 1628, 460, 98, 14, 1]
  | 16 => [360000, 360000, 339264, 297792, 240192, 175680, 115520, 67904, 35424, 16224, 6400, 2112, 560, 112, 15, 1]
  | _ => []

def val (n r : Nat) : Nat := if r < n then ((table n)[r]?).getD 0 else 0

def checkAt (n : Nat) : Bool :=
  (List.range (n-1)).all fun i =>
    let a := i+1
    (List.range n).all fun r =>
      let q := join a (n-a) (val a) (val (n-a)) r
      decide (val n r ≤ q ∧ (a = split n → val n r = q))

theorem row_sound {a n r : Nat} (hn : checkAt n = true) (ha : 0 < a) (hs : a < n)
    (hr : r < n) :
    val n r ≤ join a (n-a) (val a) (val (n-a)) r ∧
    (a = split n → val n r = join a (n-a) (val a) (val (n-a)) r) := by
  unfold checkAt at hn
  have hi := List.all_eq_true.mp hn (a-1) (List.mem_range.mpr (by omega))
  dsimp only at hi
  rw [show a-1+1=a by omega] at hi
  have h := List.all_eq_true.mp hi r (List.mem_range.mpr hr)
  exact of_decide_eq_true h


theorem zero_outside (t : Tree) (r : Nat) (h : leaves t ≤ r) : count t r = 0 := by
  rw [← listings_length]
  have hz : listings t r = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro u hu
    have he := ((listings_spec t r u).mp hu).2
    omega)
  simp [hz]

private theorem one_val (r : Nat) : val 1 r = count .leaf r := by
  cases r with
  | zero => rfl
  | succ r =>
    have h : ¬r+1 < 1 := by omega
    simp [val, count, h]

theorem lower_of_certificate {N : Nat} (cert : ∀ n, 2 ≤ n → n ≤ N → checkAt n = true)
    (t : Tree) (hn : leaves t ≤ N) : ∀ r, val (leaves t) r ≤ count t r := by
  induction t with
  | leaf => intro r; change val 1 r ≤ _; rw [one_val]; exact Nat.le_refl _
  | fork a b ha hb =>
    intro r
    have ap := leaves_pos a
    have bp := leaves_pos b
    change leaves a + leaves b ≤ N at hn
    change val (leaves a+leaves b) r ≤ _
    by_cases hr : r < leaves a+leaves b
    · have h := (row_sound (cert _ (by omega) hn) ap (by omega) hr).1
      rw [show leaves a + leaves b - leaves a = leaves b by omega] at h
      exact Nat.le_trans h (join_mono (ha (by omega)) (hb (by omega)) _ _ _)
    · simp [val, hr]

theorem attained_of_certificate {N : Nat} (cert : ∀ n, 2 ≤ n → n ≤ N → checkAt n = true)
    (n : Nat) (hp : 0 < n) (hn : n ≤ N) : ∀ r, count (canonical n) r = val n r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r
    by_cases big : 2 ≤ n
    · have hd := split_bounds n big
      by_cases hr : r < n
      · have h := (row_sound (cert _ big hn) hd.1 hd.2 hr).2 rfl
        have l := funext (ih _ hd.2 hd.1 (by omega))
        have rr := funext (ih (n-split n) (by omega) (by omega) (by omega))
        rw [canonical, dite_eq_left big, count, canonical_size _ hd.1,
          canonical_size _ (show 0 < n-split n by omega), l, rr]
        exact h.symm
      · rw [zero_outside _ r (by rw [canonical_size n hp]; omega)]
        simp [val, hr]
    · have h : n=1 := by omega
      subst n
      rw [one_val, canonical]
      rfl

private theorem check2 : checkAt 2 = true := by decide +kernel
private theorem check3 : checkAt 3 = true := by decide +kernel
private theorem check4 : checkAt 4 = true := by decide +kernel
private theorem check5 : checkAt 5 = true := by decide +kernel
private theorem check6 : checkAt 6 = true := by decide +kernel
private theorem check7 : checkAt 7 = true := by decide +kernel
private theorem check8 : checkAt 8 = true := by decide +kernel
private theorem check9 : checkAt 9 = true := by decide +kernel
private theorem check10 : checkAt 10 = true := by decide +kernel
private theorem check11 : checkAt 11 = true := by decide +kernel
private theorem check12 : checkAt 12 = true := by decide +kernel
private theorem check13 : checkAt 13 = true := by decide +kernel
private theorem check14 : checkAt 14 = true := by decide +kernel
private theorem check15 : checkAt 15 = true := by decide +kernel
private theorem check16 : checkAt 16 = true := by decide +kernel

private theorem checked (n : Nat) (hn : 2 ≤ n) (hn' : n ≤ 16) : checkAt n = true := by
  have eqs : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 := by omega
  rcases eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16

theorem throughSixteen (t : Tree) (hn : leaves t ≤ 16) (r : Nat) :
    count (canonical (leaves t)) r ≤ count t r := by
  rw [attained_of_certificate checked (leaves t) (leaves_pos t) hn]
  exact lower_of_certificate checked t hn r


structure Span where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Rad (p : Span) := p.hi - p.lo
def Mid (p : Span) := p.lo + p.hi
def Dominates (z : Int) (p q : Span) : Prop :=
  Mid q ≤ Mid p ∧ 2*z ≤ Mid p + Mid q ∧ Rad p ≤ Rad q

def Paired (z : Int) (P Q : Option Span) : Prop :=
  ∀ p, P = some p → ∃ q, Q = some q ∧ Dominates z p q

def layer (k : Int) (p q : Span) : Option Span :=
  if 0 ≤ k ∧ k ≤ Rad p ∧ k ≤ Rad q
  then some ⟨p.lo+q.lo+k, p.hi+q.hi-k⟩ else none

def clipTo (z : Int) (p : Span) : Option Span :=
  let l := max 0 p.lo
  let u := min z p.hi
  if l ≤ u then some ⟨l,u⟩ else none

def shift (d : Int) (p : Span) : Span := ⟨p.lo+d,p.hi+d⟩

theorem layer_pair {p q p' q' : Span} {s t : Int}
    (hp : Dominates s p q) (hp' : Dominates t p' q') (k : Int) :
    Paired (s+t) (layer k p p') (layer k q q') := by
  intro u hu
  unfold Dominates at hp hp'
  unfold layer at *
  split at hu
  next hk =>
    cases hu
    rw [ite_eq_left (show 0 ≤ k ∧ k ≤ Rad q ∧ k ≤ Rad q' from by omega)]
    refine ⟨_, rfl, ?_⟩
    simp only [Dominates, Mid, Rad] at *
    exact ⟨by omega, by omega, by omega⟩
  next => contradiction

theorem shift_pair {p q : Span} {s : Int} (hp : Dominates s p q) (a b : Int) :
    Dominates (s+a+b) (shift (max a b) p) (shift a q) := by
  simp only [Dominates, Mid, Rad, shift] at *
  exact ⟨by omega, by omega, by omega⟩

theorem clip_pair {p q : Span} {z : Int} (h : Dominates z p q) :
    Paired z (clipTo z p) (clipTo z q) := by
  intro u hu
  unfold clipTo at *
  dsimp only at *
  split at hu
  next hk =>
    cases hu
    simp only [Dominates, Mid, Rad] at h
    rw [ite_eq_left (show max 0 q.lo ≤ min z q.hi from by omega)]
    refine ⟨_, rfl, ?_⟩
    simp only [Dominates, Mid, Rad]
    exact ⟨by omega, by omega, by omega⟩
  next => contradiction

-- Count, at total t, the ways a first integer in [0,a] and a second
-- in [0,b] sum to t.  The right side counts the permitted layer indices k.
def ways (a b t : Int) := max 0 (min a t - max 0 (t-b) + 1)

theorem layer_identity (a b t : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ways a b t = max 0 (min (min a b) (min t (a+b-t)) + 1) := by
  unfold ways
  omega

def pref (p : Span) (k : Int) := max 0 (min k p.hi - p.lo + 1)

theorem prefix_pair {z : Int} {p q : Span} (hp : Dominates z p q) (k : Int) :
    pref p k ≤ pref q k := by
  simp only [Dominates, Mid, Rad, pref] at *
  omega

-- One decomposition term is specified by two convolution-layer indices per node.
inductive Trace where
  | tip
  | node (total first second : Nat) (k m : Nat) (left right : Trace)

def total : Trace → Int
  | .tip => 0
  | .node z _ _ _ _ _ _ => z

def room (z a b : Nat) (l r : Trace) : Int := (a:Int)+b+total l+total r-z

def term (aligned : Bool) : Trace → Option Span
  | .tip => some ⟨0,0⟩
  | .node z a b k m l r => do
    let e : Int := a
    let f : Int := b
    let h := room z a b l r
    if h < 0 then none else
      let x ← term aligned l
      let y ← term aligned r
      let u ← layer k x y
      let v ← layer m u ⟨-h,0⟩
      clipTo z (shift (if aligned then max e f else e) v)

theorem trace_pair (t : Trace) : Paired (total t) (term true t) (term false t) := by
  induction t with
  | tip =>
    intro u hu
    cases hu
    exact ⟨_, rfl, by simp [Dominates, total, Mid, Rad]⟩
  | node z a b k m l r hl hr =>
    change Paired (z:Int) _ _
    by_cases hn : room z a b l r < 0
    · simp only [term, ite_eq_left hn]
      exact fun _ he => by cases he
    · intro p hp
      simp only [term, ite_eq_right hn, ↓reduceIte, Bool.false_eq_true] at hp ⊢
      cases xl : term true l with
      | none => simp [xl] at hp
      | some x =>
        obtain ⟨x', xl', hx⟩ := hl _ xl
        cases yr : term true r with
        | none => simp [xl, yr] at hp
        | some y =>
          obtain ⟨y', yr', hy⟩ := hr _ yr
          cases ku : layer k x y with
          | none => simp [xl, yr, ku] at hp
          | some u =>
            obtain ⟨u', ku', hu⟩ := layer_pair hx hy k _ ku
            cases mv : layer m u ⟨-(room z a b l r),0⟩ with
            | none => simp [xl, yr, ku, mv] at hp
            | some v =>
              have ht : Dominates (-(room z a b l r)) ⟨-(room z a b l r),0⟩ ⟨-(room z a b l r),0⟩ := by
                simp only [Dominates, Mid, Rad]; exact ⟨by omega, by omega, by omega⟩
              obtain ⟨v', mv', hv⟩ := layer_pair hu ht m _ mv
              have hs := shift_pair hv (a:Int) b
              have he : total l + total r + -(room z a b l r) + ↑a + ↑b = (z:Int) := by dsimp [room]; omega
              rw [he] at hs
              simp [xl, yr, ku, mv, xl', yr', ku', mv'] at hp ⊢
              exact clip_pair hs _ hp

theorem helperWeight (s j i r : Int) (hi' : i ≤ s) (hj : 0 ≤ j) :
    max 0 (s-i+j+2 - max 0 (r-i-1)) =
      max 0 (s+j+3-r) - max 0 (i+1-r) := by omega

theorem strict_fiber (c : Int) (hc : 1 ≤ c) :
    ways (c+1) (c-1) c + 1 = ways c c c := by unfold ways; omega


-- Doubled distance to n/2, with the smaller dyadic value chosen in a tie.
def distance (n d : Nat) := (n-2*d) + (2*d-n)

theorem nearest (n e : Nat) (hn : 2 ≤ n) :
    distance n (split n) ≤ distance n (2^e) ∧
    (distance n (split n) = distance n (2^e) → split n ≤ 2^e) := by
  have hhalf : n/2 ≠ 0 := by omega
  have hlo := Nat.log2_self_le hhalf
  have hhi : n/2 < 2^((n/2).log2+1) := (Nat.log2_lt hhalf).mp (by omega)
  rw [Nat.pow_succ] at hhi
  by_cases he : e ≤ (n/2).log2
  · have hsmall := Nat.pow_le_pow_right (n := 2) (by decide) he
    simp only [split, distance]; split <;> omega
  · have hbig := Nat.pow_le_pow_right (n := 2) (i := (n/2).log2+1) (j := e)
        (by decide) (by omega)
    rw [Nat.pow_succ] at hbig
    simp only [split, distance]; split <;> omega

theorem split_band (k n : Nat) (hl : 2*2^k ≤ n) (hu : n < 4*2^k) :
    split n = if n ≤ 3*2^k then 2^k else 2*2^k := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have hlog := (Nat.log2_eq_iff (k := k) (show n/2 ≠ 0 by omega)).mpr
    (And.intro (by omega) (by rw [Nat.pow_succ]; omega))
  simp [split, hlog]

theorem deep_band (k n : Nat) (hl : 3*2^k < n) (hu : n ≤ 6*2^k) :
    split n = 2*2^k := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases hn : n < 4*2^k
  · rw [split_band k n (by omega) hn, ite_eq_right (by omega)]
  · have h := split_band (k+1) n
    rw [Nat.pow_succ] at h
    have he := h (by omega) (by omega)
    rw [ite_eq_left (by omega)] at he
    omega

theorem stop_sizes (k a b : Nat) (ha : 2^k ≤ a) (ha' : a < 2*2^k)
    (hb : 2*2^k < b) (h : max (split b) (b-split b) ≤ a) :
    b < 3*2^k ∧ split b = 2^k ∧ 0 < b-2*2^k ∧ b-2*2^k ≤ a-2^k := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have hb' : b < 4*2^k := by omega
  have hs := split_band k b (by omega) hb'
  split at hs <;> omega

-- Iterating an improving root split terminates because its smaller side grows.
def splitStep : Prop := ∀ a b, 0 < a → 0 < b →
  (∀ r, count (canonical (a+b)) r ≤ count (.fork (canonical a) (canonical b)) r) ∨
  ∃ c d, 0 < c ∧ 0 < d ∧ c+d=a+b ∧ min a b < min c d ∧
    ∀ r, count (.fork (canonical c) (canonical d)) r ≤ count (.fork (canonical a) (canonical b)) r

theorem splits_of_steps (h : splitStep) : SplitLaw := by
  intro a b ha hb
  generalize he : a+b-min a b = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    rcases h a b ha hb with stop | ⟨c,d,hc,hd,hs,hm,cmp⟩
    · exact stop
    · have w := ih (c+d-min c d) (by omega) c d hc hd rfl
      intro r
      rw [← hs]
      exact Nat.le_trans (w r) (cmp r)

def optPref (p : Option Span) (k : Int) : Int := (p.map (fun s => pref s k)).getD 0

theorem trace_prefix (t : Trace) (k : Int) :
    optPref (term true t) k ≤ optPref (term false t) k := by
  cases h : term true t with
  | none =>
    cases term false t with
    | none => exact Int.le_refl _
    | some q => change 0 ≤ max 0 _; omega
  | some p =>
    obtain ⟨q,hq,rel⟩ := trace_pair t p h
    rw [hq]
    exact prefix_pair rel k

theorem sum_trace_prefix (ts : List Trace) (k : Int) :
    (ts.map (fun t => optPref (term true t) k)).sum ≤
    (ts.map (fun t => optPref (term false t) k)).sum := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih => exact Int.add_le_add (trace_prefix t k) ih

def score (f : Nat → Nat) : Tree → Nat
  | .leaf => 0
  | .fork a b => f (leaves a + leaves b) + score f a + score f b

def cherry : Tree := .fork .leaf .leaf
def bal : Tree := .fork cherry cherry
def comb : Tree := .fork .leaf (.fork .leaf cherry)
def nine (a b : Tree) : Tree := .fork a (.fork .leaf b)

theorem size_multiset_example :
    (∀ f, score f (nine bal comb) = score f (nine comb bal)) ∧
    count (nine bal comb) 0 = 504 ∧ count (nine comb bal) 0 = 518 := by
  constructor
  · intro f; simp only [nine, score, bal, comb, cherry, leaves, Nat.reduceAdd]; omega
  · decide


-- Equivalence generated by changing the two child orders of a representative.
inductive Same : Tree → Tree → Prop
  | refl (t) : Same t t
  | both : Same a c → Same b d → Same (.fork a b) (.fork c d)
  | swap (a b) : Same (.fork a b) (.fork b a)
  | symm : Same a b → Same b a
  | trans : Same a b → Same b c → Same a c

def Unique : Prop := ∀ t, count (canonical (leaves t)) 0 = count t 0 →
  Same t (canonical (leaves t))

def RigidSplit : Prop := ∀ a b, 0 < a → 0 < b →
  count (canonical (a+b)) 0 = count (.fork (canonical a) (canonical b)) 0 →
  Same (.fork (canonical a) (canonical b)) (canonical (a+b))

def weight (t : Tree) := sumN (leaves t) (count t)

theorem pull_left (a n : Nat) (g : Nat → Nat) :
    sumN n (fun i => a * g i) = a * sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ n h => simp only [sumN, h, Nat.mul_add]

theorem pull_right (n b : Nat) (g : Nat → Nat) :
    sumN n (fun i => g i * b) = sumN n g * b := by
  induction n with
  | zero => simp [sumN]
  | succ n h => simp only [sumN, h, Nat.add_mul]

theorem fork_zero (a b : Tree) : count (.fork a b) 0 = weight a * weight b := by
  simp only [count, join, Nat.zero_le, ↓reduceIte, pull_left, pull_right, weight]

theorem sum_strict {f g : Nat → Nat} (cmp : ∀ i, f i ≤ g i) (lt : f 0 < g 0) :
    ∀ n, 0 < n → sumN n f < sumN n g := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    cases n with
    | zero => simpa [sumN] using lt
    | succ n =>
      have h := ih (Nat.zero_lt_succ n)
      exact Nat.add_lt_add_of_lt_of_le h (cmp _)

theorem le_sum_zero (f : Nat → Nat) (n : Nat) (hn : 0 < n) : f 0 ≤ sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [sumN]
    | succ n =>
      have h := ih (Nat.zero_lt_succ n)
      exact Nat.le_trans h (Nat.le_add_right _ _)

theorem weight_pos (t : Tree) : 0 < weight t := by
  apply Nat.lt_of_lt_of_le _ (le_sum_zero _ _ (leaves_pos t))
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    rw [fork_zero]
    exact Nat.mul_pos (Nat.lt_of_lt_of_le ha (le_sum_zero _ _ (leaves_pos a)))
      (Nat.lt_of_lt_of_le hb (le_sum_zero _ _ (leaves_pos b)))

theorem weight_lower (h : Global) (t : Tree) : weight (canonical (leaves t)) ≤ weight t := by
  unfold weight
  rw [canonical_size _ (leaves_pos t)]
  exact sum_mono (h t) _

theorem equal_root_of_weight (h : Global) (t : Tree) (hw : weight (canonical (leaves t)) = weight t) :
    count (canonical (leaves t)) 0 = count t 0 := by
  have le := h t 0
  unfold weight at hw
  rw [canonical_size _ (leaves_pos t)] at hw
  by_cases he : count (canonical (leaves t)) 0 = count t 0
  · exact he
  · have hlt := sum_strict (h t) (show count (canonical (leaves t)) 0 < count t 0 by omega)
        _ (leaves_pos t)
    omega

theorem equal_pair {a b c d : Nat} (ha : 0 < a) (hb : 0 < b) (ac : a ≤ c)
    (bd : b ≤ d) (hp : a*b = c*d) : a=c ∧ b=d := by
  constructor
  · by_cases he : a=c
    · exact he
    · have hlt := Nat.mul_lt_mul_of_pos_right (show a<c by omega) hb
      have hle := Nat.mul_le_mul_left c bd
      omega
  · by_cases he : b=d
    · exact he
    · have hlt := Nat.mul_lt_mul_of_pos_left (show b<d by omega) ha
      have hle := Nat.mul_le_mul_right d ac
      omega

theorem unique_of_local (h : Global) (rigid : RigidSplit) : Unique := by
  intro t
  induction t with
  | leaf =>
    intro _
    change Same .leaf (canonical 1)
    rw [canonical]
    exact Same.refl _
  | fork a b ha hb =>
    intro he
    have ap := leaves_pos a
    have bp := leaves_pos b
    have hs := global_iff_splits.mp h (leaves a) (leaves b) ap bp 0
    have cmp := Nat.mul_le_mul (weight_lower h a) (weight_lower h b)
    rw [← fork_zero, ← fork_zero] at cmp
    change count (canonical (leaves a + leaves b)) 0 = count (.fork a b) 0 at he
    have h1 := Nat.le_antisymm hs (by omega)
    have h2 := Nat.le_antisymm cmp (by omega)
    rw [fork_zero, fork_zero] at h2
    obtain ⟨ea,eb⟩ := equal_pair (weight_pos _) (weight_pos _) (weight_lower h a) (weight_lower h b) h2
    exact Same.trans (Same.both (ha (equal_root_of_weight h a ea)) (hb (equal_root_of_weight h b eb)))
      (rigid _ _ ap bp h1)


theorem sum_zeros (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ h => simp [sumN, h]

theorem sum_additive (f g : Nat → Nat) (n : Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n h => simp only [sumN, h]; omega

theorem sum_exchange (n m : Nat) (f : Nat → Nat → Nat) :
    sumN n (fun i => sumN m (f i)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumN, sum_zeros]
  | succ n h =>
    simp only [sumN, sum_additive, h]

theorem fork_comm (a b : Tree) (r : Nat) : count (.fork a b) r = count (.fork b a) r := by
  simp only [count, join]
  rw [sum_exchange]
  apply congrArg (sumN (leaves b))
  funext j
  apply congrArg (sumN (leaves a))
  funext i
  by_cases h : r ≤ 1+i+j
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.mul_comm]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem same_invariant {a b : Tree} (h : Same a b) :
    leaves a = leaves b ∧ ∀ r, count a r = count b r := by
  induction h with
  | refl t => exact ⟨rfl,fun _ => rfl⟩
  | both _ _ hl hr =>
    refine ⟨by simp only [leaves, hl.1, hr.1], fun r => ?_⟩
    simp only [count, hl.1, hr.1, funext hl.2, funext hr.2]
  | swap a b => exact ⟨Nat.add_comm _ _,fork_comm a b⟩
  | symm _ h => exact ⟨h.1.symm,fun r => (h.2 r).symm⟩
  | trans _ _ h k => exact ⟨h.1.trans k.1,fun r => (h.2 r).trans (k.2 r)⟩

theorem equality_iff_from_comparisons (h : splitStep) (q : RigidSplit) (t : Tree) :
    count (canonical (leaves t)) 0 = count t 0 ↔ Same t (canonical (leaves t)) :=
  ⟨unique_of_local (global_iff_splits.mpr (splits_of_steps h)) q t,
    fun h' => ((same_invariant h').2 0).symm⟩

#print axioms nearest
#print axioms canonical_size
#print axioms listings_spec
#print axioms listings_nodup
#print axioms listings_length
#print axioms layer_identity
#print axioms clip_pair
#print axioms helperWeight
#print axioms strict_fiber
#print axioms trace_pair
#print axioms sum_trace_prefix
#print axioms global_iff_splits
#print axioms splits_of_steps
#print axioms stop_sizes
#print axioms deep_band
#print axioms registered_of_global
#print axioms equality_iff_from_comparisons
#print axioms throughSixteen
#print axioms size_multiset_example
end Coalescent
