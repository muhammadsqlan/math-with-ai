import Init
namespace Colless688
abbrev Data := Nat × Nat

def gap (a b : Nat) := (a-b) + (b-a)
def key (a b : Nat) := 1 + (a+b)*(a+b) + min a b
def pairD (u v : Data) : Data :=
  (key u.1 v.1, u.2 + v.2 + (if u.1 = v.1 then 1 else 0))

theorem key_comm (a b : Nat) : key a b = key b a := by
  simp [key, Nat.add_comm a b, Nat.min_comm a b]
theorem pair_comm (u v : Data) : pairD u v = pairD v u := by
  simp [pairD, key_comm u.1 v.1, Nat.add_comm u.2 v.2, eq_comm]
theorem key_pos (a b : Nat) : 0 < key a b := by unfold key; omega
private theorem band {s t u v : Nat} (hst : s < t) (hu : u ≤ s) :
    s*s+u < t*t+v := by
  have h := Nat.mul_le_mul (by omega : s+1 ≤ t) (by omega : s+1 ≤ t)
  simp [Nat.add_mul, Nat.mul_add] at h
  omega
theorem key_inj {a b c d : Nat} (h : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold key at h
  have hab : min a b ≤ a+b := by omega
  have hcd : min c d ≤ c+d := by omega
  have hsum : a+b = c+d := by
    by_cases hl : a+b < c+d
    · have z := band (v := min c d) hl hab; omega
    · by_cases hr : c+d < a+b
      · have z := band (v := min a b) hr hcd; omega
      · omega
  rw [hsum] at h
  omega

inductive Eval : Data → Nat → Nat → Prop where
  | leaf : Eval (0,0) 1 0
  | node : Eval u a c → Eval v b d → Eval (pairD u v) (a+b) (c+d+gap a b)

def perfect : Nat → Data
  | 0 => (0,0)
  | k+1 => pairD (perfect k) (perfect k)
def special (k : Nat) := pairD (perfect k) (perfect (k+1))
def family : Nat → List Data
  | 0 => [special 0]
  | k+1 => (special (k+1) :: (family k).flatMap
              (fun u => (family k).map (pairD u))).eraseDups

theorem family_succ {x : Data} {k : Nat} :
    x ∈ family (k+1) ↔ x = special (k+1) ∨
      ∃ u ∈ family k, ∃ v ∈ family k, pairD u v = x := by
  simp [family]

theorem powpos (i : Nat) : 0 < 2^i := Nat.two_pow_pos i
theorem powinj {i j : Nat} (h : 2^i = 2^j) : i=j := by
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp h
theorem sep (k j : Nat) : 2^k ≤ gap (3*2^k) (2^j) := by
  by_cases h : j ≤ k+1
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ] at p
    unfold gap; omega
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+2 ≤ j)
    rw [Nat.pow_succ, Nat.pow_succ] at p
    unfold gap; omega
theorem near {x n c} (h : Eval x n c) : ∃ i, gap n (2^i) ≤ c := by
  induction h with
  | leaf => exact ⟨0, by decide⟩
  | @node u a c v b d hu hv iu iv =>
    obtain ⟨i,hi⟩ := iu
    obtain ⟨j,hj⟩ := iv
    by_cases hl : c ≤ d
    · exact ⟨i+1, by rw [Nat.pow_succ]; unfold gap at *; omega⟩
    · exact ⟨j+1, by rw [Nat.pow_succ]; unfold gap at *; omega⟩

private theorem close_exp {i j : Nat} (h : 2^j ≤ 2*2^i) : j ≤ i+1 := by
  by_cases e : j ≤ i+1
  · exact e
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+2 ≤ j)
    rw [Nat.pow_succ, Nat.pow_succ] at p
    have := powpos i
    omega

theorem tight {x n c} (ev : Eval x n c) (h : ∀ j, c ≤ gap n (2^j)) :
    (∃ i, n = 2^i ∧ c = 0 ∧ x = perfect i) ∨
    (∃ i, n = 3*2^i ∧ c = 2^i ∧ x ∈ family i) := by
  induction ev with
  | leaf => exact Or.inl ⟨0,rfl,rfl,rfl⟩
  | @node u a c v b d eu ev iu iv =>
    have ha (i : Nat) : c+d ≤ 2*gap a (2^i) := by
      have h' := h (i+1); rw [Nat.pow_succ] at h'; unfold gap at *; omega
    have hb (i : Nat) : c+d ≤ 2*gap b (2^i) := by
      have h' := h (i+1); rw [Nat.pow_succ] at h'; unfold gap at *; omega
    obtain ⟨i,hi⟩ := near eu
    obtain ⟨j,hj⟩ := near ev
    have eqc : c = d := by have := ha i; have := hb j; omega
    have cu := iu (fun i => by have := ha i; omega)
    have cv := iv (fun i => by have := hb i; omega)
    rcases cu with ⟨p,rfl,rfl,rfl⟩ | ⟨p,rfl,rfl,hpu⟩ <;>
      rcases cv with ⟨q,rfl,rfl,rfl⟩ | ⟨q,rfl,rfl,hqv⟩
    · have hl := h p
      have hr := h q
      have h1 : q ≤ p+1 := close_exp (by unfold gap at hl hr; omega)
      have h2 : p ≤ q+1 := close_exp (by unfold gap at hl hr; omega)
      have cases' : p=q ∨ q=p+1 ∨ p=q+1 := by omega
      rcases cases' with e | e | e
      · subst q
        exact Or.inl ⟨p+1, by rw [Nat.pow_succ]; omega, by simp [gap], rfl⟩
      · subst q
        refine Or.inr ⟨p, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; unfold gap; omega, ?_⟩
        cases p <;> simp [special, family]
      · subst p
        refine Or.inr ⟨q, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; unfold gap; omega, ?_⟩
        rw [pair_comm]
        cases q <;> simp [special, family]
    · have := powpos q; omega
    · have := powpos p; omega
    · have e := powinj eqc
      subst q
      exact Or.inr ⟨p+1, by rw [Nat.pow_succ]; omega,
        by rw [Nat.pow_succ]; simp [gap]; omega,
        family_succ.mpr (Or.inr ⟨u,hpu,v,hqv,rfl⟩)⟩

theorem perfect_eval (k : Nat) : Eval (perfect k) (2^k) 0 := by
  induction k with
  | zero => exact Eval.leaf
  | succ k ih =>
    have h := Eval.node ih ih
    simpa [perfect, gap, Nat.pow_succ, Nat.mul_two] using h
theorem special_eval (k : Nat) : Eval (special k) (3*2^k) (2^k) := by
  have h := Eval.node (perfect_eval k) (perfect_eval (k+1))
  have a : 2^k + 2^(k+1) = 3*2^k := by rw [Nat.pow_succ]; omega
  have b : 0+0+gap (2^k) (2^(k+1)) = 2^k := by rw [Nat.pow_succ]; unfold gap; omega
  rwa [a,b] at h
theorem family_eval {k : Nat} {x : Data} (hx : x ∈ family k) : Eval x (3*2^k) (2^k) := by
  induction k generalizing x with
  | zero =>
    simp [family] at hx
    subst x
    exact special_eval 0
  | succ k ih =>
    rcases family_succ.mp hx with h | ⟨u,hu,v,hv,rfl⟩
    · subst x; exact special_eval _
    · have h := Eval.node (ih hu) (ih hv)
      have a : 3*2^k + 3*2^k = 3*2^(k+1) := by rw [Nat.pow_succ]; omega
      have b : 2^k + 2^k + gap (3*2^k) (3*2^k) = 2^(k+1) := by
        rw [Nat.pow_succ]; simp [gap]; omega
      rwa [a,b] at h
theorem family_iff {k : Nat} {x : Data} : x ∈ family k ↔ Eval x (3*2^k) (2^k) := by
  refine ⟨family_eval, fun h => ?_⟩
  rcases tight h (sep k) with ⟨i,_,e,_⟩ | ⟨i,_,e,f⟩
  · have := powpos k; omega
  · have t := powinj e; subst i; exact f


theorem perfect_score (k : Nat) : (perfect k).2 = 2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [perfect, pairD, ih, Nat.pow_succ]
    have := powpos k
    omega
theorem perfect_key_lt (k : Nat) : (perfect k).1 < (perfect (k+1)).1 := by
  simp [perfect, pairD, key]
  omega
theorem special_score (k : Nat) : (special k).2 = 3*2^k-2 := by
  have e : (perfect k).1 ≠ (perfect (k+1)).1 := Nat.ne_of_lt (perfect_key_lt k)
  simp [special, pairD, e, perfect_score, Nat.pow_succ]
  have := powpos k
  omega

def value : Nat → Nat
  | 0 => 1 | 1 => 3 | 2 => 7 | 3 => 14 | k+4 => 29*2^k
def Low (k m : Nat) := ∀ x ∈ family k, m ≤ x.2
def Hit (k m : Nat) := ∃ x ∈ family k, x.2 = m
def Three (k m : Nat) := ∃ u ∈ family k, ∃ v ∈ family k, ∃ w ∈ family k,
  u.1 ≠ v.1 ∧ u.1 ≠ w.1 ∧ v.1 ≠ w.1 ∧ u.2=m ∧ v.2=m ∧ w.2=m

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem small : (Low 0 1 ∧ Hit 0 1) ∧ (Low 1 3 ∧ Hit 1 3) ∧
    (Low 2 7 ∧ Hit 2 7) ∧ (Low 3 14 ∧ Hit 3 14) := by
  unfold Low Hit
  decide
theorem low4 : Low 4 29 := by unfold Low; decide

theorem three4 : Three 4 29 := by
  exact ⟨(18930304236860286,29), by decide, (6644506478357886,29), by decide,
    (2433603807239550,29), by decide, by decide⟩

theorem special_mem (k : Nat) : special k ∈ family k := by
  cases k <;> simp [family]
theorem low_step {k m : Nat} (h : Low k m) : Low (k+1) (2*m) := by
  intro x hx
  rcases family_succ.mp hx with e | ⟨u,hu,v,hv,rfl⟩
  · subst x
    have hh := h (special k) (special_mem k)
    rw [special_score] at hh ⊢
    rw [Nat.pow_succ]
    have := powpos k
    omega
  · have a := h u hu; have b := h v hv
    simp only [pairD]; omega

private theorem three_keys {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    key a b ≠ key a c ∧ key a b ≠ key b c ∧ key a c ≠ key b c := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;>
    rcases key_inj h with ⟨e,f⟩ | ⟨e,f⟩ <;> omega
theorem three_step {k m : Nat} (h : Three k m) : Three (k+1) (2*m) := by
  rcases h with ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩
  have mem {a b : Data} (ha : a ∈ family k) (hb : b ∈ family k) :
      pairD a b ∈ family (k+1) := family_succ.mpr (Or.inr ⟨a,ha,b,hb,rfl⟩)
  have ds := three_keys uv uw vw
  refine ⟨pairD u v, mem hu hv, pairD u w, mem hu hw, pairD v w, mem hv hw,
    ds.1, ds.2.1, ds.2.2, ?_,?_,?_⟩ <;> simp [pairD, uv, uw, vw, eu, ev, ew] <;> omega

theorem stable (j : Nat) : Low (j+4) (29*2^j) ∧ Three (j+4) (29*2^j) := by
  induction j with
  | zero => exact ⟨low4,three4⟩
  | succ j ih =>
    have e : 29*2^(j+1) = 2*(29*2^j) := by rw [Nat.pow_succ]; omega
    rw [e]
    exact ⟨low_step ih.1,three_step ih.2⟩
theorem optimum (k : Nat) : Low k (value k) ∧ Hit k (value k) := by
  match k with
  | 0 => exact small.1
  | 1 => exact small.2.1
  | 2 => exact small.2.2.1
  | 3 => exact small.2.2.2
  | j+4 =>
    obtain ⟨u,hu,v,_,w,_,_,_,_,eu,_,_⟩ := (stable j).2
    exact ⟨(stable j).1,u,hu,eu⟩

theorem data_result (k : Nat) :
    (∀ x c, Eval x (3*2^k) c → 2^k ≤ c) ∧
    (∃ x, Eval x (3*2^k) (2^k) ∧ x.2 = value k) ∧
    (∀ x, Eval x (3*2^k) (2^k) → value k ≤ x.2) := by
  obtain ⟨lo,hi⟩ := optimum k
  obtain ⟨x,hx,e⟩ := hi
  refine ⟨?_, ⟨x,family_eval hx,e⟩, fun z hz => lo z (family_iff.mpr hz)⟩
  intro z c h
  obtain ⟨j,hj⟩ := near h
  exact Nat.le_trans (sep k j) hj


inductive Tree where
  | leaf
  | fork (a b : Tree)

def data : Tree → Data
  | .leaf => (0,0)
  | .fork a b => pairD (data a) (data b)
def leaves : Tree → Nat
  | .leaf => 1
  | .fork a b => leaves a + leaves b
def colless : Tree → Nat
  | .leaf => 0
  | .fork a b => colless a + colless b + gap (leaves a) (leaves b)
def sym (t : Tree) := (data t).2
def Iso : Tree → Tree → Prop
  | .leaf, .leaf => True
  | .fork a b, .fork c d => (Iso a c ∧ Iso b d) ∨ (Iso a d ∧ Iso b c)
  | _, _ => False

theorem key_eq {a b c d : Nat} : key a b = key c d ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  refine ⟨key_inj, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · rfl
  · exact key_comm _ _
theorem iso_iff (t u : Tree) : Iso t u ↔ (data t).1 = (data u).1 := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => simp [Iso, data]
    | fork c d =>
      change False ↔ 0 = key (data c).1 (data d).1
      constructor
      · intro f; exact f.elim
      · intro h; have := key_pos (data c).1 (data d).1; omega
  | fork a b ia ib =>
    cases u with
    | leaf =>
      change False ↔ key (data a).1 (data b).1 = 0
      constructor
      · intro f; exact f.elim
      · intro h; have := key_pos (data a).1 (data b).1; omega
    | fork c d =>
      change ((Iso a c ∧ Iso b d) ∨ (Iso a d ∧ Iso b c)) ↔
        key (data a).1 (data b).1 = key (data c).1 (data d).1
      rw [ia,ib,ia,ib,key_eq]

theorem scores_fork (a b : Tree) : sym (.fork a b) = sym a + sym b +
    (if (data a).1 = (data b).1 then 1 else 0) := rfl
theorem tree_eval (t : Tree) : Eval (data t) (leaves t) (colless t) := by
  induction t with
  | leaf => exact Eval.leaf
  | fork a b ha hb => exact Eval.node ha hb
theorem realize {x n c} (h : Eval x n c) :
    ∃ t, data t = x ∧ leaves t = n ∧ colless t = c := by
  induction h with
  | leaf => exact ⟨.leaf,rfl,rfl,rfl⟩
  | node _ _ ha hb =>
    obtain ⟨a,rfl,rfl,rfl⟩ := ha
    obtain ⟨b,rfl,rfl,rfl⟩ := hb
    exact ⟨.fork a b,rfl,rfl,rfl⟩

theorem least_symmetry (k : Nat) :
    (∀ t, leaves t = 3*2^k → 2^k ≤ colless t) ∧
    (∃ t, leaves t = 3*2^k ∧ colless t = 2^k ∧ sym t = value k) ∧
    (∀ t, leaves t = 3*2^k → colless t = 2^k → value k ≤ sym t) := by
  obtain ⟨lb,⟨x,hx,ex⟩,ub⟩ := data_result k
  obtain ⟨w,ew,lw,cw⟩ := realize hx
  refine ⟨?_, ⟨w,lw,cw,by simpa [sym,ew] using ex⟩,?_⟩
  · intro t ht
    exact lb _ _ (ht ▸ tree_eval t)
  · intro t hn hc
    have h := tree_eval t
    rw [hn,hc] at h
    exact ub _ h

#print axioms iso_iff
#print axioms least_symmetry
end Colless688

