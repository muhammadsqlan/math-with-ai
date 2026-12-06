import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Find

/- Connected subtraction for L = {1,4,5}. Each position is an actual finite
   induced subgraph of the infinite tree with three rays. -/
namespace Subtraction386

inductive Arm | left | right | stem deriving DecidableEq
inductive V | hub | pt (i : Arm) (z : Nat) deriving DecidableEq
open V

def base (i : Arm) : Nat → V
  | 0 => hub
  | n+1 => pt i n

def Adj (x y : V) : Prop :=
  ∃ i t, (x = pt i t ∧ y = base i t) ∨ (y = pt i t ∧ x = base i t)

theorem adj_sym {x y} (h : Adj x y) : Adj y x := by
  obtain ⟨i,t,h⟩ := h
  exact ⟨i,t,h.symm⟩

/-- A walk in a finite induced subgraph, with both endpoints included. -/
inductive Walk (X : Finset V) (s : V) : V → Prop
  | start (h : s ∈ X) : Walk X s s
  | step {x y} (w : Walk X s x) (e : Adj x y) (h : y ∈ X) : Walk X s y

def Conn (X : Finset V) := ∀ s ∈ X, ∀ t ∈ X, Walk X s t

theorem Walk.last {X s t} (w : Walk X s t) : t ∈ X := by cases w <;> assumption

theorem Walk.join {X s t u} (w : Walk X s t) (z : Walk X t u) : Walk X s u := by
  induction z with
  | start => exact w
  | step _ e h ih => exact .step ih e h

theorem Walk.reverse {X s t} (w : Walk X s t) : Walk X t s := by
  induction w with
  | start h => exact .start h
  | step w e h ih => exact (.step (.start h) (adj_sym e) w.last : Walk _ _ _).join ih

theorem cross {X : Finset V} (c : Conn X) (P : V → Prop) {s t}
    (hs : s ∈ X) (ht : t ∈ X) (ps : P s) (pt' : ¬P t) :
    ∃ x ∈ X, ∃ y ∈ X, P x ∧ ¬ P y ∧ Adj x y := by
  classical
  have w := c s hs t ht
  induction w with
  | start => exact False.elim (pt' ps)
  | @step u v w e h ih =>
    by_cases pu : P u
    · exact ⟨u,w.last,v,h,pu,pt',e⟩
    · exact ih w.last pu

def Tail (i : Arm) (t : Nat) : V → Prop
  | hub => False
  | pt j z => i = j ∧ t ≤ z

instance (i t v) : Decidable (Tail i t v) := by cases v <;> unfold Tail <;> infer_instance

theorem boundary {i t x y} (e : Adj x y) (hx : Tail i t x) (hy : ¬ Tail i t y) :
    x = pt i t ∧ y = base i t := by
  obtain ⟨j,z, h | h⟩ := e
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,hz⟩ := hx
    cases z with
    | zero => have : t = 0 := by omega
              subst t; exact ⟨rfl,rfl⟩
    | succ n =>
      have hn : ¬ t ≤ n := fun hn => hy ⟨rfl,hn⟩
      have : t = n+1 := by omega
      subst t; exact ⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h
    cases z with
    | zero => exact False.elim hx
    | succ n => exact False.elim (hy ⟨hx.1,by have := hx.2; omega⟩)

theorem cannot_cross {X : Finset V} (c : Conn X) {i t s v}
    (hs : s ∈ X) (hv : v ∈ X) (a : Tail i t s) (b : ¬ Tail i t v) :
    pt i t ∈ X ∧ base i t ∈ X := by
  obtain ⟨x,hx,y,hy,px,py,e⟩ := cross c _ hs hv a b
  obtain ⟨rfl,rfl⟩ := boundary e px py
  exact ⟨hx,hy⟩

def splitAt (X : Finset V) (i : Arm) (t : Nat) := X.filter (Tail i t)

theorem oriented {X Y : Finset V} (sub : Y ⊆ X) (cy : Conn Y) (cz : Conn (X \ Y))
    {i t} (hp : pt i t ∈ Y) (hb : base i t ∈ X \ Y) :
    Y = splitAt X i t := by
  have p : Tail i t (pt i t) := ⟨rfl,le_rfl⟩
  have b : ¬Tail i t (base i t) := by cases t <;> simp [Tail,base]
  ext v
  constructor
  · intro hv
    apply Finset.mem_filter.mpr
    refine ⟨sub hv, ?_⟩
    by_contra fail
    exact (Finset.mem_sdiff.mp hb).2 (cannot_cross cy hp hv p fail).2
  · intro hv
    obtain ⟨vx,vt⟩ := Finset.mem_filter.mp hv
    by_contra vy
    have uz := (cannot_cross cz (Finset.mem_sdiff.mpr ⟨vx,vy⟩) hb vt b).1
    exact (Finset.mem_sdiff.mp uz).2 hp

/-- Both sides of a nontrivial connected bipartition are components of one edge cut. -/
theorem geometric_cut {X Y : Finset V} (cx : Conn X) (sub : Y ⊆ X)
    (cy : Conn Y) (cz : Conn (X \ Y)) (ny : Y.Nonempty) (nz : (X \ Y).Nonempty) :
    ∃ i t, pt i t ∈ X ∧ base i t ∈ X ∧
      (Y = splitAt X i t ∨ X \ Y = splitAt X i t) := by
  obtain ⟨s,hs⟩ := ny
  obtain ⟨u,hu⟩ := nz
  obtain ⟨x,hx,y,hy,xy,yy,e⟩ := cross cx (· ∈ Y) (sub hs) (Finset.mem_sdiff.mp hu).1 hs (Finset.mem_sdiff.mp hu).2
  have zz := Finset.mem_sdiff.mpr ⟨hy,yy⟩
  have dd : X \ (X \ Y) = Y := Finset.sdiff_sdiff_eq_self sub
  obtain ⟨i,t,h | h⟩ := e
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨i,t,hx,hy,.inl (oriented sub cy cz xy zz)⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨i,t,hy,hx,.inr (oriented Finset.sdiff_subset cz (by rwa [dd]) zz (by rwa [dd]))⟩


/-- Half-open interval of coordinates on one ray. Coordinate zero is next to the hub. -/
def seg (i : Arm) (o n : Nat) : Finset V := (Finset.range n).image (fun z => pt i (o+z))

@[simp] theorem hub_seg (i o n) : hub ∉ seg i o n := by simp [seg]

@[simp] theorem mem_seg (j z i o n) :
    pt j z ∈ seg i o n ↔ j = i ∧ o ≤ z ∧ z < o+n := by
  simp only [seg, Finset.mem_image,Finset.mem_range, V.pt.injEq]
  constructor
  · rintro ⟨w,hw, rfl,rfl⟩
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,hz,hn⟩
    exact ⟨z-o,by omega,rfl,by omega⟩

@[simp] theorem seg_zero (i o) : seg i o 0 = ∅ := by simp [seg]
@[simp] theorem seg_card (i o n) : (seg i o n).card = n := by
  rw [seg, Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  have := (V.pt.inj h).2
  omega

/-- The hub and three initial ray segments of the specified lengths. -/
def sp (r : Arm → Nat) :=
  insert hub ((seg .left 0 (r .left) ∪ seg .right 0 (r .right)) ∪ seg .stem 0 (r .stem))

@[simp] theorem hub_sp r : hub ∈ sp r := by simp [sp]
@[simp] theorem mem_sp (j z r) : pt j z ∈ sp r ↔ z < r j := by cases j <;> simp [sp]
def total (r : Arm → Nat) := 1+r .left+r .right+r .stem

@[simp] theorem sp_card (r) : (sp r).card = total r := by
  have ds {i j : Arm} (h : i ≠ j) (m n) : Disjoint (seg i 0 m) (seg j 0 n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    cases x with
    | hub => simp at hx
    | pt u v => exact h (((mem_seg ..).mp hx).1.symm.trans ((mem_seg ..).mp hy).1)
  simp [sp, Finset.card_union_of_disjoint, ds, Finset.disjoint_union_left, total, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def upd (r : Arm → Nat) (i : Arm) (t : Nat) (j : Arm) := if j=i then t else r j

theorem total_upd (r i t) (h : t ≤ r i) : total (upd r i t) = total r - (r i-t) := by
  cases i <;> simp [total,upd] <;> omega

theorem walk_seg (i o n z) (h : z < n) : Walk (seg i o n) (pt i o) (pt i (o+z)) := by
  induction z with
  | zero => simpa using (Walk.start (s := pt i o) (X := seg i o n) (by simp; omega))
  | succ z ih =>
    exact .step (ih (by omega)) ⟨i,o+z+1,Or.inr ⟨rfl,rfl⟩⟩ (by simp; omega)

theorem conn_seg (i o n) : Conn (seg i o n) := by
  have fromStart (v) (h : v ∈ seg i o n) : Walk (seg i o n) (pt i o) v := by
    cases v with
    | hub => exact False.elim (hub_seg i o n h)
    | pt j z =>
      obtain ⟨rfl,hz,hn⟩ := (mem_seg ..).mp h
      have w := walk_seg j o n (z-o) (by omega)
      rwa [show o+(z-o) = z by omega] at w
  exact fun x hx y hy => (fromStart x hx).reverse.join (fromStart y hy)

theorem walk_sp (r) (i) (t : Nat) (h : t < r i) : Walk (sp r) hub (pt i t) := by
  induction t with
  | zero => exact .step (.start (hub_sp _)) ⟨i,0,Or.inr ⟨rfl,rfl⟩⟩ (by simpa using h)
  | succ t ih => exact .step (ih (by omega)) ⟨i,t+1,Or.inr ⟨rfl,rfl⟩⟩ (by simpa using h)

theorem conn_sp (r) : Conn (sp r) := by
  have fromHub (v) (h : v ∈ sp r) : Walk (sp r) hub v := by
    cases v with
    | hub => exact .start h
    | pt i t => exact walk_sp r i t (by simpa using h)
  exact fun x hx y hy => (fromHub x hx).reverse.join (fromHub y hy)

theorem split_seg (i o n t) (h : t ≤ n) :
    splitAt (seg i o n) i (o+t) = seg i (o+t) (n-t) ∧
    seg i o n \ splitAt (seg i o n) i (o+t) = seg i o t := by
  constructor <;> ext v <;> cases v with
    | hub => simp [splitAt]
    | pt j z => by_cases hj : j=i
                · subst j; simp [splitAt,Tail]; omega
                · simp [splitAt,Tail,hj,Ne.symm hj]

theorem split_sp (r i t) (h : t ≤ r i) :
    splitAt (sp r) i t = seg i t (r i-t) ∧
    sp r \ splitAt (sp r) i t = sp (upd r i t) := by
  constructor <;> ext v <;> cases v with
    | hub => simp [splitAt,Tail]
    | pt j z =>
      by_cases hj : j=i
      · subst j; simp [splitAt,Tail,upd]; omega
      · simp [splitAt,Tail,upd,hj,Ne.symm hj]



def Part (X Y : Finset V) := Y ⊆ X ∧ Conn Y ∧ Conn (X \ Y)

theorem both_parts {X H R A : Finset V} (sub : A ⊆ X) (ha : A=H) (ra : X\A=R)
    (hc : Conn H) (rc : Conn R) : Part X H ∧ Part X R := by
  subst H; subst R
  exact ⟨⟨sub,hc,rc⟩,⟨Finset.sdiff_subset,rc,by rwa [Finset.sdiff_sdiff_eq_self sub]⟩⟩

theorem eq_remaining {X Y A : Finset V} (sub : Y ⊆ X) (h : X\Y = A) : Y = X\A := by
  rw [← h, Finset.sdiff_sdiff_eq_self sub]

theorem line_partition (i o n) (Y : Finset V) : Part (seg i o n) Y ↔
    ∃ t ≤ n, Y=seg i o t ∨ Y=seg i (o+t) (n-t) := by
  constructor
  · rintro ⟨sub,cy,cz⟩
    by_cases ny : Y.Nonempty
    · by_cases nz : (seg i o n \ Y).Nonempty
      · obtain ⟨j,z,hz,_,e⟩ := geometric_cut (conn_seg _ _ _) sub cy cz ny nz
        obtain ⟨rfl,ho,hn⟩ := (mem_seg ..).mp hz
        let t := z-o
        have he : z = o+t := by dsimp [t]; omega
        have ht : t ≤ n := by dsimp [t]; omega
        rw [he] at e
        obtain ⟨high,low⟩ := split_seg j o n t ht
        exact ⟨t,ht,e.elim (fun h => Or.inr (h.trans high)) (fun h => Or.inl ((eq_remaining sub h).trans low))⟩
      · have eq := Finset.not_nonempty_iff_eq_empty.mp nz
        exact ⟨n,le_rfl,Or.inl (Finset.Subset.antisymm sub (Finset.sdiff_eq_empty_iff_subset.mp eq))⟩
    · exact ⟨0,Nat.zero_le _,Or.inl (by simp [Finset.not_nonempty_iff_eq_empty.mp ny])⟩
  · rintro ⟨t,ht,h | h⟩ <;> subst Y
    all_goals
      obtain ⟨high,low⟩ := split_seg i o n t ht
      have pair := both_parts (Finset.filter_subset _ _) high low (conn_seg _ _ _) (conn_seg _ _ _)
      first | exact pair.2 | exact pair.1

theorem upd_self (r : Arm → Nat) (i) : upd r i (r i) = r := by
  funext j; by_cases h : j=i <;> simp [upd,h]

theorem star_partition (r) (Y : Finset V) : Part (sp r) Y ↔
    ∃ i t, t ≤ r i ∧ (Y=sp (upd r i t) ∨ Y=seg i t (r i-t)) := by
  constructor
  · rintro ⟨sub,cy,cz⟩
    by_cases ny : Y.Nonempty
    · by_cases nz : (sp r \ Y).Nonempty
      · obtain ⟨i,t,hp,_,e⟩ := geometric_cut (conn_sp r) sub cy cz ny nz
        have ht := Nat.le_of_lt ((mem_sp ..).mp hp)
        obtain ⟨high,low⟩ := split_sp r i t ht
        exact ⟨i,t,ht,e.elim (fun h => Or.inr (h.trans high)) (fun h => Or.inl ((eq_remaining sub h).trans low))⟩
      · have eq := Finset.not_nonempty_iff_eq_empty.mp nz
        exact ⟨.left,r .left,le_rfl,Or.inl (by rw [upd_self]; exact Finset.Subset.antisymm sub (Finset.sdiff_eq_empty_iff_subset.mp eq))⟩
    · exact ⟨.left,r .left,le_rfl,Or.inr (by simp [Finset.not_nonempty_iff_eq_empty.mp ny])⟩
  · rintro ⟨i,t,ht,h | h⟩ <;> subst Y
    all_goals
      obtain ⟨high,low⟩ := split_sp r i t ht
      have pair := both_parts (Finset.filter_subset _ _) high low (conn_seg _ _ _) (conn_sp _)
      first | exact pair.2 | exact pair.1

def ds : List Nat := [1,4,5]
/-- Both induced sides must be connected. The deleted side has an allowed cardinality. -/
def Move (X Y : Finset V) := Part X Y ∧ (X \ Y).card ∈ ds

theorem move_size (X Y : Finset V) : Move X Y ↔ Part X Y ∧ X.card-Y.card ∈ ds := by
  unfold Move
  constructor <;> rintro ⟨p,h⟩ <;> refine ⟨p,?_⟩
  · rwa [Finset.card_sdiff p.1] at h
  · rwa [Finset.card_sdiff p.1]

theorem line_moves (i o n Y) : Move (seg i o n) Y ↔
    ∃ d ∈ ds, d ≤ n ∧ (Y=seg i o (n-d) ∨ Y=seg i (o+d) (n-d)) := by
  rw [move_size, line_partition, seg_card]
  constructor
  · rintro ⟨⟨t,ht,hy | hy⟩,hd⟩ <;> subst Y <;> rw [seg_card] at hd
    · exact ⟨n-t,hd,by omega,Or.inl (by congr 1; omega)⟩
    · exact ⟨t,by rwa [show n-(n-t)=t by omega] at hd,ht,Or.inr rfl⟩
  · rintro ⟨d,hd,hn,hy | hy⟩ <;> subst Y
    · exact ⟨⟨n-d,by omega,Or.inl rfl⟩,by rw [seg_card,show n-(n-d)=d by omega]; exact hd⟩
    · exact ⟨⟨d,hn,Or.inr rfl⟩,by rw [seg_card,show n-(n-d)=d by omega]; exact hd⟩

theorem len_le_total (r i) : r i ≤ total r := by cases i <;> unfold total <;> omega

/-- The center survives a single tip trim, or the survivors are a suffix of one arm. -/
theorem star_moves (r Y) : Move (sp r) Y ↔ ∃ d ∈ ds,
    (∃ i, d ≤ r i ∧ Y=sp (upd r i (r i-d))) ∨
    (∃ i, d ≤ total r ∧ total r-d ≤ r i ∧ Y=seg i (r i-(total r-d)) (total r-d)) := by
  rw [move_size, star_partition, sp_card]
  constructor
  · rintro ⟨⟨i,t,ht,hy | hy⟩,hd⟩ <;> subst Y
    · rw [sp_card,total_upd _ _ _ ht] at hd
      have hi := len_le_total r i
      have h : total r-(total r-(r i-t))=r i-t := by omega
      exact ⟨r i-t,h ▸ hd,Or.inl ⟨i,by omega,by rw [show r i-(r i-t)=t by omega]⟩⟩
    · rw [seg_card] at hd
      have hi := len_le_total r i
      let d := total r-(r i-t)
      have h : total r-d=r i-t := by dsimp [d]; omega
      exact ⟨d,hd,Or.inr ⟨i,by dsimp [d]; omega,by omega,by rw [h,show r i-(r i-t)=t by omega]⟩⟩
  · rintro ⟨d,hd,⟨i,hi,h⟩ | ⟨i,hN,hi,h⟩⟩ <;> subst Y
    · refine ⟨⟨i,r i-d,by omega,Or.inl rfl⟩,?_⟩
      rw [sp_card,total_upd _ _ _ (by omega)]
      have h := len_le_total r i
      rwa [show total r-(total r-(r i-(r i-d)))=d by omega]
    · have he : r i-(r i-(total r-d))=total r-d := by omega
      exact ⟨⟨i,r i-(total r-d),by omega,Or.inr (by rw [he])⟩,by rw [seg_card,show total r-(total r-d)=d by omega]; exact hd⟩


def radii (a b k : Nat) : Arm → Nat
  | .left => a
  | .right => b
  | .stem => k

inductive Shape | path (n : Nat) | star (r : Arm → Nat)
/-- A path can occupy any translated ray segment. A star records the three ray lengths. -/
def Rep (X : Finset V) : Shape → Prop
  | .path n => ∃ i o, X=seg i o n
  | .star r => X=sp r

def oneIf (p : Prop) [Decidable p] (x : α) : List α := if p then [x] else []
@[simp] theorem mem_oneIf {p : Prop} [Decidable p] {x y : α} :
    y ∈ oneIf p x ↔ p ∧ y=x := by by_cases h : p <;> simp [oneIf,h]
@[simp] theorem map_oneIf {p : Prop} [Decidable p] (x : α) (f : α → β) :
    (oneIf p x).map f = oneIf p (f x) := by by_cases h : p <;> simp [oneIf,h]

def longest (r : Arm → Nat) := max (r .stem) (max (r .left) (r .right))

theorem can_fit (r : Arm → Nat) (m) : m ≤ longest r ↔ ∃ i, m ≤ r i := by
  simp only [longest,le_max_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨.stem,h⟩
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩
  · rintro ⟨i,h⟩
    cases i <;> tauto

def after (r : Arm → Nat) (d : Nat) : List Shape :=
  let trim := fun i => oneIf (d ≤ r i) (Shape.star (upd r i (r i-d)))
  trim .left ++ trim .right ++ trim .stem ++
  oneIf (d ≤ total r ∧ total r-d ≤ longest r) (.path (total r-d))

def next : Shape → List Shape
  | .path n => ds.flatMap fun d => oneIf (d ≤ n) (.path (n-d))
  | .star r => ds.flatMap (after r)

theorem after_mem (r d q) : q ∈ after r d ↔
    (∃ i, d ≤ r i ∧ q=Shape.star (upd r i (r i-d))) ∨
    (d ≤ total r ∧ (∃ i, total r-d ≤ r i) ∧ q=Shape.path (total r-d)) := by
  simp only [after,List.mem_append,mem_oneIf,can_fit]
  constructor
  · rintro (((h | h) | h) | ⟨⟨hn,h⟩,eq⟩)
    · exact Or.inl ⟨.left,h⟩
    · exact Or.inl ⟨.right,h⟩
    · exact Or.inl ⟨.stem,h⟩
    · exact Or.inr ⟨hn,h,eq⟩
  · rintro (⟨i,hi⟩ | ⟨hn,h,eq⟩)
    · cases i <;> tauto
    · exact Or.inr ⟨⟨hn,h⟩,eq⟩

theorem move_to_option {X Y q} (rep : Rep X q) (mv : Move X Y) :
    ∃ q' ∈ next q, Rep Y q' := by
  cases q with
  | path n =>
    obtain ⟨i,o,rfl⟩ := rep
    obtain ⟨d,hd,hn,h | h⟩ := (line_moves ..).mp mv
    all_goals
      refine ⟨.path (n-d),List.mem_flatMap.mpr ⟨d,hd,mem_oneIf.mpr ⟨hn,rfl⟩⟩,i,_,h⟩
  | star r =>
    change X = sp r at rep
    subst X
    obtain ⟨d,hd,⟨i,hi,h⟩ | ⟨i,hn,hi,h⟩⟩ := (star_moves ..).mp mv
    · exact ⟨_,List.mem_flatMap.mpr ⟨d,hd,(after_mem ..).mpr (Or.inl ⟨i,hi,rfl⟩)⟩,h⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨d,hd,(after_mem ..).mpr (Or.inr ⟨hn,⟨i,hi⟩,rfl⟩)⟩,i,_,h⟩

theorem option_to_move {X q q'} (rep : Rep X q) (mem : q' ∈ next q) :
    ∃ Y, Move X Y ∧ Rep Y q' := by
  cases q with
  | path n =>
    obtain ⟨i,o,rfl⟩ := rep
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨hn,rfl⟩ := mem_oneIf.mp h
    exact ⟨_,(line_moves ..).mpr ⟨d,hd,hn,Or.inl rfl⟩,i,o,rfl⟩
  | star r =>
    change X = sp r at rep
    subst X
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,hi,rfl⟩ | ⟨hn,⟨i,hi⟩,rfl⟩ := (after_mem ..).mp h
    · exact ⟨_,(star_moves ..).mpr ⟨d,hd,.inl ⟨i,hi,rfl⟩⟩,rfl⟩
    · exact ⟨_,(star_moves ..).mpr ⟨d,hd,.inr ⟨i,hn,hi,rfl⟩⟩,i,_,rfl⟩

def Small : Shape → Prop
  | .path _ => True
  | .star r => r .left ≤ 4 ∧ r .right ≤ 4

theorem small_next {q q'} (h : Small q) (m : q' ∈ next q) : Small q' := by
  cases q with
  | path n =>
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp m
    obtain ⟨_,rfl⟩ := mem_oneIf.mp hd
    trivial
  | star r =>
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp m
    obtain ⟨i,hi,rfl⟩ | ⟨_,_,rfl⟩ := (after_mem ..).mp hd
    · obtain ⟨hl,hr⟩ := h
      cases i <;> simp [Small,upd] <;> omega
    · trivial


def wp (z : Nat) := (#[0,1,0,1,2,3,2,3] : Array Nat).getD z 0
def w22 (z : Nat) := (#[3,2,1,0,1,0,3,2] : Array Nat).getD z 0
def w44 (z : Nat) := (#[1,0,1,2,0,2,3,0,1,3,1,2,3,2,0,4] : Array Nat).getD z 0
def pv (n : Nat) := wp (n%8)
def sv (a b k : Nat) :=
  if a=2 ∧ b=2 then w22 (k%8) else if a=4 ∧ b=4 then w44 (k%16) else pv (1+a+b+k)
def value : Shape → Nat
  | .path n => pv n
  | .star r => sv (r .left) (r .right) (r .stem)

def np (n : Nat) := ds.flatMap fun d => oneIf (d≤n) (pv (n-d))
def numsAfter (a b k d : Nat) :=
  oneIf (d≤a) (sv (a-d) b k) ++ oneIf (d≤b) (sv a (b-d) k) ++
  oneIf (d≤k) (sv a b (k-d)) ++
  oneIf (d≤1+a+b+k ∧ 1+a+b+k-d≤max k (max a b)) (pv (1+a+b+k-d))
def ns (a b k : Nat) := ds.flatMap (numsAfter a b k)

theorem numeric_path (n) : (next (.path n)).map value = np n := by
  simp only [next,np,List.map_flatMap,map_oneIf,value]
theorem numeric_star (r) : (next (.star r)).map value = ns (r .left) (r .right) (r .stem) := by
  simp only [next,ns,List.map_flatMap]
  congr 1
  funext d
  simp only [after,List.map_append,map_oneIf]
  rfl

def checkMex (v : Nat) (xs : List Nat) :=
  !xs.contains v && (List.range v).all (fun i => xs.contains i)

/-- One finite certificate row per fixed arm pair keeps kernel reduction small. -/
def row (a b : Nat) := (List.range 21).all fun k => checkMex (sv a b k) (ns a b k)

section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
private theorem row00 : row 0 0 = true := by decide
private theorem row01 : row 0 1 = true := by decide
private theorem row02 : row 0 2 = true := by decide
private theorem row03 : row 0 3 = true := by decide
private theorem row04 : row 0 4 = true := by decide
private theorem row10 : row 1 0 = true := by decide
private theorem row11 : row 1 1 = true := by decide
private theorem row12 : row 1 2 = true := by decide
private theorem row13 : row 1 3 = true := by decide
private theorem row14 : row 1 4 = true := by decide
private theorem row20 : row 2 0 = true := by decide
private theorem row21 : row 2 1 = true := by decide
private theorem row22 : row 2 2 = true := by decide
private theorem row23 : row 2 3 = true := by decide
private theorem row24 : row 2 4 = true := by decide
private theorem row30 : row 3 0 = true := by decide
private theorem row31 : row 3 1 = true := by decide
private theorem row32 : row 3 2 = true := by decide
private theorem row33 : row 3 3 = true := by decide
private theorem row34 : row 3 4 = true := by decide
private theorem row40 : row 4 0 = true := by decide
private theorem row41 : row 4 1 = true := by decide
private theorem row42 : row 4 2 = true := by decide
private theorem row43 : row 4 3 = true := by decide
private theorem row44 : row 4 4 = true := by decide

theorem finite_mex :
    ((List.range 13).all fun n => checkMex (pv n) (np n)) = true ∧
    ((List.range 5).all fun a => (List.range 5).all fun b =>
      (List.range 21).all fun k => checkMex (sv a b k) (ns a b k)) = true := by
  constructor
  · decide
  · change ((List.range 5).all fun a => (List.range 5).all (row a)) = true
    simp only [show List.range 5=[0,1,2,3,4] by decide, List.all_cons,List.all_nil,
      row00,row01,row02,row03,row04,
      row10,row11,row12,row13,row14,
      row20,row21,row22,row23,row24,
      row30,row31,row32,row33,row34,
      row40,row41,row42,row43,row44]
    decide
end

theorem pv8 (n) : pv (n+8) = pv n := congrArg wp (by omega)
theorem pv16 (n) : pv (n+16) = pv n := congrArg wp (by omega)
theorem sv16 (a b k) : sv a b (k+16) = sv a b k := by
  unfold sv
  split
  · exact congrArg w22 (by omega)
  · split
    · exact congrArg w44 (by omega)
    · rw [← Nat.add_assoc,pv16]

theorem max_del {d} (h : d ∈ ds) : d ≤ 5 := by simp [ds] at h; omega

theorem flat_cong {α β} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem np8 (n) (hn : 5 ≤ n) : np (n+8)=np n := by
  apply flat_cong
  intro d hd
  have := max_del hd
  simp [oneIf,show d≤n+8 by omega,show d≤n by omega,show n+8-d=(n-d)+8 by omega,pv8]

/-- Past the threshold, a 16-step shift preserves every option value and legality test. -/
theorem after16 (a b k d : Nat) (ha : a≤4) (hb : b≤4) (hk : 5≤k) (hd : d≤5) :
    numsAfter a b (k+16) d = numsAfter a b k d := by
  have hm : max k (max a b)=k := by omega
  have hm' : max (k+16) (max a b)=k+16 := by omega
  have he : (1+a+b+(k+16)-d ≤ k+16) ↔ (1+a+b+k-d ≤ k) := by omega
  simp [numsAfter,hm,hm',show d≤k by omega,show d≤k+16 by omega,
    show d≤1+a+b+k by omega,show d≤1+a+b+(k+16) by omega,he,
    show k+16-d=(k-d)+16 by omega,show 1+a+b+(k+16)-d=(1+a+b+k-d)+16 by omega,
    sv16,pv16]

theorem ns16 (a b k) (ha : a≤4) (hb : b≤4) (hk : 5≤k) : ns a b (k+16)=ns a b k := by
  apply flat_cong
  exact fun d hd => after16 a b k d ha hb hk (max_del hd)

theorem all_paths (n) : checkMex (pv n) (np n) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<13
    · exact List.all_eq_true.mp finite_mex.1 n (List.mem_range.mpr hn)
    · let m := n-8
      have hm : 5≤m := by dsimp [m]; omega
      have e : n=m+8 := by dsimp [m]; omega
      have h := ih m (by omega)
      rwa [e,pv8,np8 _ hm]

theorem all_stars (a b k) (ha : a≤4) (hb : b≤4) : checkMex (sv a b k) (ns a b k) = true := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k<21
    · have h := List.all_eq_true.mp finite_mex.2 a (List.mem_range.mpr (by omega))
      have h := List.all_eq_true.mp h b (List.mem_range.mpr (by omega))
      exact List.all_eq_true.mp h k (List.mem_range.mpr hk)
    · let m := k-16
      have hm : 5≤m := by dsimp [m]; omega
      have e : k=m+16 := by dsimp [m]; omega
      have h := ih m (by omega)
      rwa [e,sv16,ns16 _ _ _ ha hb hm]

def IsMex (P : Nat → Prop) (v : Nat) := ¬ P v ∧ ∀ i < v, P i

theorem shape_mex (q) (hq : Small q) : IsMex (· ∈ (next q).map value) (value q) := by
  have h : checkMex (value q) ((next q).map value) = true := by
    cases q with
    | path n => rw [numeric_path]; exact all_paths n
    | star r => rw [numeric_star]; exact all_stars _ _ _ hq.1 hq.2
  simpa [IsMex,checkMex] using h

theorem mex_unique {P : Nat → Prop} {x y} (hx : IsMex P x) (hy : IsMex P y) : x=y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact (hx.1 (hy.2 _ h)).elim
  · exact h
  · exact (hy.1 (hx.2 _ h)).elim

theorem miss (s : Finset Nat) : ∃ v, v ∉ s := by
  by_contra! h
  have sub : Finset.range (s.card+1) ⊆ s := fun x _ => h x
  have bad := Finset.card_le_card sub
  simp at bad
  omega

noncomputable def mex (s : Finset Nat) := Nat.find (miss s)
theorem mex_spec (s : Finset Nat) : IsMex (· ∈ s) (mex s) :=
  ⟨Nat.find_spec (miss s),fun i hi => by simpa using Nat.find_min (miss s) hi⟩

noncomputable def followers (X : Finset V) : Finset (Finset V) := by
  classical
  exact X.powerset.filter (Move X)

@[simp] theorem mem_followers (X Y) : Y ∈ followers X ↔ Move X Y := by
  classical
  simp only [followers,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

theorem decrease {X Y} (h : Move X Y) : Y.card < X.card := by
  have hd := ((move_size ..).mp h).2
  simp [ds] at hd
  omega

/-- Sprague–Grundy recursion over all legal vertex subsets, decreasing in cardinality. -/
noncomputable def grundy (X : Finset V) : Nat :=
  mex ((followers X).attach.image fun Y => grundy Y.1)
termination_by X.card
decreasing_by exact decrease ((mem_followers ..).mp Y.2)

theorem actual_mex (X : Finset V) :
    IsMex (fun v => ∃ Y, Move X Y ∧ grundy Y=v) (grundy X) := by
  let vals := (followers X).attach.image fun Y => grundy Y.1
  have hv (v) : v ∈ vals ↔ ∃ Y, Move X Y ∧ grundy Y=v := by
    simp only [vals,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists,mem_followers]
    exact ⟨fun ⟨y,h,e⟩ => ⟨y,h,e⟩,fun ⟨y,h,e⟩ => ⟨y,h,e⟩⟩
  have e : grundy X=mex vals := by rw [grundy]
  obtain ⟨no,yes⟩ := mex_spec vals
  rw [e]
  exact ⟨fun h => no ((hv _).mpr h),fun i hi => (hv i).mp (yes i hi)⟩

theorem graph_values (X : Finset V) (q : Shape) (rep : Rep X q) (small : Small q) : grundy X=value q := by
  induction n : X.card using Nat.strong_induction_on generalizing X q with
  | h n ih =>
    have link (v) : (∃ Y, Move X Y ∧ grundy Y=v) ↔ v ∈ (next q).map value := by
      constructor
      · rintro ⟨Y,mv,eq⟩
        obtain ⟨q',mem,r⟩ := move_to_option rep mv
        have g := ih Y.card (n ▸ decrease mv) Y q' r (small_next small mem) rfl
        exact List.mem_map.mpr ⟨q',mem,g.symm.trans eq⟩
      · intro hv
        obtain ⟨q',mem,eq⟩ := List.mem_map.mp hv
        obtain ⟨Y,mv,r⟩ := option_to_move rep mem
        have g := ih Y.card (n ▸ decrease mv) Y q' r (small_next small mem) rfl
        exact ⟨Y,mv,g.trans eq⟩
    obtain ⟨no,yes⟩ := shape_mex q small
    exact mex_unique (actual_mex X) ⟨fun h => no ((link _).mp h),fun i hi => (link i).mpr (yes i hi)⟩


def child (x y : V) : Prop := match x with
  | hub => False
  | pt i z => y=base i z
instance (x y : V) : Decidable (child x y) := by cases x <;> unfold child <;> infer_instance

theorem adj_child (x y) : Adj x y ↔ child x y ∨ child y x := by
  constructor
  · rintro ⟨i,t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases x with
      | hub => exact False.elim h
      | pt i t => exact ⟨i,t,Or.inl ⟨rfl,h⟩⟩
    · cases y with
      | hub => exact False.elim h
      | pt i t => exact ⟨i,t,Or.inr ⟨rfl,h⟩⟩

theorem pt_base (i j z w) : pt i z = base j w ↔ i=j ∧ z+1=w := by
  cases w <;> simp [base]

theorem path_edges (i o x y) : Adj (pt i (o+x)) (pt i (o+y)) ↔ x+1=y ∨ y+1=x := by
  simp only [adj_child,child,pt_base,true_and]
  omega

def path (n : Nat) := seg .stem 0 n
def attached (k : Nat) := sp (radii 4 4 k)

def label9 (j : Fin 9) : V :=
  if j.val<4 then pt .left (3-j.val) else if j.val=4 then hub else pt .right (j.val-5)

/-- An explicit labeling of the fixed path by 0 through 8. -/
theorem p9_vertices : attached 0 = (List.ofFn label9).toFinset := by decide
theorem p9_injective : ∀ i j : Fin 9, label9 i=label9 j → i=j := by decide
theorem p9_middle : label9 4 = hub := rfl
theorem p9_edges : ∀ i j : Fin 9, Adj (label9 i) (label9 j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  simp only [adj_child]
  decide

theorem attached_vertices (k) : attached k = attached 0 ∪ seg .stem 0 k := by
  ext v
  cases v with
  | hub => simp [attached]
  | pt i z => cases i <;> simp [attached,radii]

theorem attached_bridge {x} (hx : x ∈ attached 0) (z : Nat) :
    Adj x (pt .stem z) ↔ x=hub ∧ z=0 := by
  cases x with
  | hub => cases z <;> simp [adj_child,child,base]
  | pt i t =>
    have h := (mem_sp ..).mp hx
    cases i <;> simp [radii] at h <;> simp [adj_child,child,pt_base]

theorem path_value (n) : grundy (path n) = wp (n%8) :=
  graph_values _ (.path n) ⟨.stem,0,rfl⟩ trivial

theorem star_value (a b k) (ha : a≤4) (hb : b≤4) :
    grundy (sp (radii a b k)) = sv a b k :=
  graph_values _ (.star (radii a b k)) rfl ⟨ha,hb⟩

theorem attached_value (k) : grundy (attached k) = w44 (k%16) := star_value 4 4 k (by decide) (by decide)

def EP (f : Nat → Nat) (t : Nat) := ∃ N, ∀ n ≥ N, f (n+t)=f n

theorem word_period (w : Nat → Nat) (m : Nat) (hm : 0<m)
    (primitive : ∀ d : Fin m, (∀ i : Fin m, w ((i.val+d.val)%m)=w i.val) → d.val=0) (t) :
    EP (fun n => w (n%m)) t ↔ m ∣ t := by
  constructor
  · rintro ⟨N,h⟩
    apply Nat.dvd_of_mod_eq_zero
    apply primitive ⟨t%m,Nat.mod_lt _ hm⟩
    intro i
    have large := Nat.le_mul_of_pos_right N hm
    have eq := h (i.val+N*m) (by omega)
    change w ((i.val+N*m+t)%m)=w ((i.val+N*m)%m) at eq
    rw [show i.val+N*m+t=i.val+t+N*m by omega,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.isLt] at eq
    simpa only [Nat.add_mod_mod] using eq
  · rintro ⟨j,rfl⟩
    exact ⟨0,fun n _ => congrArg w (by rw [Nat.mul_comm m j,Nat.add_mul_mod_self_right])⟩

theorem periods (t : Nat) :
    (EP (fun n => grundy (path n)) t ↔ 8 ∣ t) ∧
    (EP (fun k => grundy (attached k)) t ↔ 16 ∣ t) := by
  simp only [path_value,attached_value]
  exact ⟨word_period wp 8 (by decide) (by decide) t,word_period w44 16 (by decide) (by decide) t⟩

def LeastEP (f : Nat → Nat) (p : Nat) :=
  0 < p ∧ EP f p ∧ ∀ t, 0 < t → EP f t → p ≤ t

theorem least_periods :
    LeastEP (fun n => grundy (path n)) 8 ∧ LeastEP (fun k => grundy (attached k)) 16 := by
  constructor
  · exact ⟨by decide,(periods 8).1.mpr (dvd_refl _),fun t ht h => Nat.le_of_dvd ht ((periods t).1.mp h)⟩
  · exact ⟨by decide,(periods 16).2.mpr (dvd_refl _),fun t ht h => Nat.le_of_dvd ht ((periods t).2.mp h)⟩

theorem differing_winners (m : Nat) :
    grundy (attached (16*m+1))=0 ∧ grundy (attached (16*m+9))=3 := by
  rw [attached_value,attached_value,show (16*m+1)%16=1 by omega,show (16*m+9)%16=9 by omega]
  decide

#print axioms geometric_cut
#print axioms line_moves
#print axioms star_moves
#print axioms finite_mex
#print axioms all_paths
#print axioms all_stars
#print axioms graph_values
#print axioms p9_vertices
#print axioms p9_injective
#print axioms p9_middle
#print axioms p9_edges
#print axioms attached_vertices
#print axioms attached_bridge
#print axioms path_value
#print axioms attached_value
#print axioms periods
#print axioms least_periods
#print axioms differing_winners
end Subtraction386
