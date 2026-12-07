import Init

set_option warningAsError true

namespace Chat1107
abbrev W := List Nat

def Good (w : W) : Prop :=
  ∀ a b, a < b → ¬ [a,b,a].Sublist w

def Flag : Nat → W → Prop
  | _, [] => True
  | k, x :: t => x ≤ k ∧ Flag (k+1) t

theorem flag_append (b r : W) (k : Nat) :
    Flag k (b ++ r) ↔ Flag k b ∧ Flag (k+b.length) r := by
  induction b generalizing k with
  | nil => simp [Flag]
  | cons x b ih =>
    simp [Flag, ih, Nat.add_comm, Nat.add_left_comm, and_assoc]

theorem flag_of_le {w : W} {k : Nat} (h : ∀ x ∈ w, x ≤ k) : Flag k w := by
  induction w generalizing k with
  | nil => trivial
  | cons a t ih =>
    exact ⟨h _ (by simp), ih (fun x hx => Nat.le_trans (h x (by simp [hx])) (Nat.le_succ _))⟩

inductive Block (a : Nat) : W → Prop
  | one : Block a [a]
  | cap (m : W) : Block a (a :: (m ++ [a]))

theorem Block.rev {a b} (h : Block a b) : Block a b.reverse := by
  cases h with
  | one => simpa using Block.one (a := a)
  | cap m => simpa [List.reverse_cons, List.reverse_append] using Block.cap (a := a) m.reverse

theorem Block.startBound {a b k} (h : Block a b) (hb : Flag k b) : a ≤ k := by
  cases h <;> exact hb.1

theorem lastSplit (a : Nat) (t : W) : a ∉ t ∨ ∃ m r, t = m ++ a :: r ∧ a ∉ r := by
  induction t with
  | nil => simp
  | cons x t ih =>
    rcases ih with h | ⟨m,r,eq,hr⟩
    · by_cases hx : x = a
      · exact Or.inr ⟨[],t,by simp [hx],h⟩
      · exact Or.inl (by simp [Ne.symm hx,h])
    · exact Or.inr ⟨x::m,r,by simp [eq],hr⟩

theorem decompose (a : Nat) (t : W) :
    ∃ b r, a::t = b++r ∧ Block a b ∧ a ∉ r := by
  rcases lastSplit a t with h | ⟨m,r,eq,hr⟩
  · exact ⟨[a],t,rfl,.one,h⟩
  · exact ⟨a :: (m++[a]),r,by simp [eq],.cap m,hr⟩

def cut (a : Nat) : W → W × W
  | [] => ([],[])
  | x :: t => if a ∈ x::t then
      let c := cut a t
      (x :: c.1,c.2)
    else ([],x::t)

theorem cut_absent {a : Nat} {r : W} (h : a ∉ r) : cut a r = ([],r) := by
  cases r <;> simp_all [cut]

theorem cut_last (a : Nat) (m r : W) (h : a ∉ r) :
    cut a (m ++ a::r) = (m++[a],r) := by
  induction m with
  | nil => simp [cut, cut_absent h]
  | cons x m ih =>
    have hm : a ∈ x :: (m ++ a :: r) := by simp
    simp only [List.cons_append, cut, ite_eq_left hm, ih]

def flip : Nat → W → W
  | 0, w => w
  | _+1, [] => []
  | k+1, a::t =>
      let c := cut a t
      (a::c.1).reverse ++ flip k c.2

theorem flip_step {a k b r} (h : Block a b) (hr : a ∉ r) :
    flip (k+1) (b++r) = b.reverse ++ flip k r := by
  cases h with
  | one => simp [flip,cut_absent hr]
  | cap m => simp [flip,cut_last a m r hr, List.append_assoc]

def Sep (b r : W) := ∀ x ∈ b, x ∉ r

theorem block_data {a b r} (hb : Block a b) (hr : a ∉ r) (g : Good (b++r)) :
    (∀ x ∈ b, x ≤ a) ∧ Sep b r := by
  cases hb with
  | one => exact ⟨by simp, by simpa [Sep] using hr⟩
  | cap m =>
    have mx (x : Nat) (hx : x ∈ m) : x ≤ a := by
      apply Nat.le_of_not_gt
      intro h
      apply g a x h
      exact List.sublist_append_of_sublist_left
        (((List.singleton_sublist.mpr hx).append (.refl [a])).cons_cons a)
    constructor
    · intro x hx
      by_cases he : x = a
      · exact Nat.le_of_eq he
      · exact mx x (by simpa [he] using hx)
    · intro x hx hxr
      by_cases he : x = a
      · exact hr (he ▸ hxr)
      · have hm : x ∈ m := by simpa [he] using hx
        have hxa := mx x hm
        apply g x a (by omega)
        exact ((((List.singleton_sublist.mpr hm).append (.refl [a])).cons a).append
          (List.singleton_sublist.mpr hxr))

theorem local_sub {p b r : W} {a : Nat} (hs : Sep b r)
    (h₁ : p.head? = some a) (h₂ : p.getLast? = some a) :
    p.Sublist (b++r) ↔ p.Sublist b ∨ p.Sublist r := by
  constructor
  · intro h
    obtain ⟨u,v,eq,hu,hv⟩ := List.sublist_append_iff.mp h
    cases u with
    | nil => exact Or.inr (by simpa [eq] using hv)
    | cons x u =>
      cases v with
      | nil => exact Or.inl (by simpa [eq] using hu)
      | cons y v =>
        have hx : x = a := by simpa [eq] using h₁
        have ha : (y::v).getLast? = some a := by
          rw [eq,List.getLast?_append,List.getLast?_cons (l:=v) (a:=y)] at h₂
          simpa [List.getLast?_cons] using h₂
        exact False.elim (hs a (hu.subset (by simp [hx])) (hv.subset (List.mem_of_getLast? ha)))
  · exact fun h => h.elim List.sublist_append_of_sublist_left List.sublist_append_of_sublist_right

structure Spec (k : Nat) (w : W) : Prop where
  perm : (flip k w).Perm w
  inv : flip k (flip k w) = w
  flag : ∀ j, Flag j w → Flag j (flip k w)
  sub : ∀ (p : W) (a : Nat), p.head? = some a → p.getLast? = some a →
    (p.Sublist (flip k w) ↔ p.reverse.Sublist w)

theorem spec_nil (k : Nat) : Spec k [] := by
  have hn : flip k [] = [] := by cases k <;> rfl
  constructor <;> simp [hn]

theorem flip_spec (k : Nat) : ∀ w : W, w.length ≤ k → Good w → Spec k w := by
  induction k with
  | zero =>
    intro w hw _
    have h : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact spec_nil 0
  | succ k ih =>
    intro w hw g
    cases w with
    | nil => exact spec_nil _
    | cons a t =>
      obtain ⟨b,r,eq,hb,hr⟩ := decompose a t
      have hlen : 0 < b.length := by cases hb <;> simp
      have hrlen : r.length ≤ k := by
        have he := congrArg List.length eq
        simp only [List.length_cons,List.length_append] at he hw
        omega
      rw [eq] at g ⊢
      have sr := ih r hrlen (fun x y h hsub => g x y h (List.sublist_append_of_sublist_right hsub))
      obtain ⟨mx,sep⟩ := block_data hb hr g
      have hr' : a ∉ flip k r := fun h => hr (sr.perm.mem_iff.mp h)
      have sep' : Sep b.reverse (flip k r) :=
        fun x h hx => sep x (List.mem_reverse.mp h) (sr.perm.mem_iff.mp hx)
      constructor
      · rw [flip_step hb hr]
        exact b.reverse_perm.append sr.perm
      · rw [flip_step hb hr, flip_step hb.rev hr',List.reverse_reverse,sr.inv]
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ := (flag_append _ _ _).mp hj
        rw [flip_step hb hr, flag_append, List.length_reverse]
        exact ⟨flag_of_le (fun x hx =>
          Nat.le_trans (mx x (List.mem_reverse.mp hx)) (hb.startBound hj₁)), sr.flag _ hj₂⟩
      · intro p z h₁ h₂
        have he : p.Sublist b.reverse ↔ p.reverse.Sublist b := by
          simpa using (List.reverse_sublist (l₁:=p) (l₂:=b.reverse)).symm
        rw [flip_step hb hr, local_sub sep' h₁ h₂,
            local_sub sep (by simpa using h₂ : p.reverse.head? = some z)
                          (by simpa using h₁ : p.reverse.getLast? = some z)]
        exact or_congr he (sr.sub p z h₁ h₂)

def pattern (d : Bool) (x y z : Nat) : W :=
  if d then [x,z,y,x] else [x,y,z,x]

def Avoid (d : Bool) (w : W) : Prop :=
  ∀ x y z, y < z → z < x → ¬ (pattern d x y z).Sublist w

def A (n : Nat) (d : Bool) :=
  {w : W // w.length = n ∧ Flag 0 w ∧ Good w ∧ Avoid d w}

def switch {n d} : A n d → A n (!d) := fun ⟨w, len, flag, good, avoid⟩ => by
  have h := flip_spec n w (by omega) good
  refine ⟨flip n w, h.perm.length_eq.trans len, h.flag _ flag, ?_, ?_⟩
  · intro a b hab hs
    have h' := (h.sub [a,b,a] a rfl rfl).mp hs
    exact good a b hab (by simpa using h')
  · intro x y z hyz hzx hs
    have h' := (h.sub (pattern (!d) x y z) x
      (by cases d <;> rfl) (by cases d <;> rfl)).mp hs
    apply avoid x y z hyz hzx
    cases d <;> exact h'

structure Bijection (X Y : Type) where
  f : X → Y
  g : Y → X
  leftInv : ∀ x, g (f x) = x
  rightInv : ∀ y, f (g y) = y

def yildirim1107 (n : Nat) : Bijection (A n false) (A n true) where
  f := switch
  g := switch
  leftInv x := Subtype.ext ((flip_spec n x.val (by simp [x.property.1]) x.property.2.2.1).inv)
  rightInv x := Subtype.ext ((flip_spec n x.val (by simp [x.property.1]) x.property.2.2.1).inv)

theorem flag_iff (w : W) (j : Nat) :
    Flag j w ↔ ∀ i (h : i < w.length), w[i] ≤ j+i := by
  induction w generalizing j with
  | nil => simp [Flag]
  | cons a t ih =>
    constructor
    · intro ⟨ha,ht⟩ i hi
      cases i with
      | zero => simpa using ha
      | succ i =>
        have h := (ih (j+1)).mp ht i (by simpa using hi)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · intro h
      have ha := h 0 (by simp)
      change a ≤ j+0 at ha
      refine ⟨by simpa using ha, (ih (j+1)).mpr ?_⟩
      intro i hi
      have v := h (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

def enum : Nat → Nat → List W
  | 0, _ => [[]]
  | n+1, k => (List.range (k+1)).flatMap (fun a => (enum n (k+1)).map (List.cons a))

theorem mem_enum (n : Nat) : ∀ k (w : W), w ∈ enum n k ↔ w.length = n ∧ Flag k w := by
  induction n with
  | zero =>
    intro k w
    cases w <;> simp [enum,Flag]
  | succ n ih =>
    intro k w
    cases w with
    | nil => simp [enum,List.mem_flatMap]
    | cons a t =>
      simp [enum,List.mem_flatMap,ih,Flag,Nat.lt_succ_iff, and_left_comm, and_assoc, and_comm]

theorem enum_nodup (n : Nat) : ∀ k, (enum n k).Nodup := by
  induction n with
  | zero => simp [enum]
  | succ n ih =>
    intro k
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.Pairwise.map (List.cons a) (fun x y hn he => hn (List.cons.inj he).2) (ih _)
    · apply List.Pairwise.imp _ List.nodup_range
      intro a b hn x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact hn (List.cons.inj he).1

noncomputable def entries (n : Nat) (d : Bool) : List W := by
  classical exact (enum n 0).filter (fun w => decide (Good w ∧ Avoid d w))

theorem mem_entries {n d w} :
    w ∈ entries n d ↔ w.length=n ∧ Flag 0 w ∧ Good w ∧ Avoid d w := by
  classical simp [entries,mem_enum,and_assoc]

theorem entries_nodup (n d) : (entries n d).Nodup :=
  List.Pairwise.filter _ (enum_nodup n 0)

theorem map_nodup_on {s : List W} {f : W → W} (hn : s.Nodup)
    (hi : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      exact hx ((hi y (by simp [hy]) x (by simp) he) ▸ hy)
    · apply ih ht
      exact fun a ha b hb => hi a (by simp [ha]) b (by simp [hb])

theorem count_le (n : Nat) (d : Bool) :
    (entries n d).length ≤ (entries n (!d)).length := by
  have nn := map_nodup_on (f := flip n) (entries_nodup n d) (by
    intro a ha b hb eq
    obtain ⟨la,_,ga,_⟩ := mem_entries.mp ha
    obtain ⟨lb,_,gb,_⟩ := mem_entries.mp hb
    have e := congrArg (flip n) eq
    rwa [(flip_spec n a (by omega) ga).inv,(flip_spec n b (by omega) gb).inv] at e)
  have sub : (entries n d).map (flip n) ⊆ entries n (!d) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact mem_entries.mpr (switch (n:=n) (d:=d) ⟨v,mem_entries.mp hv⟩).property
  simpa using nn.length_le_of_subset sub

theorem count_eq (n : Nat) : (entries n false).length = (entries n true).length :=
  Nat.le_antisymm (count_le n false) (count_le n true)

#print axioms yildirim1107
#print axioms count_eq
end Chat1107
