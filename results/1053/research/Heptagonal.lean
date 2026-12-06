import Init

namespace Heptagonal

abbrev Col := Fin 7
def next (j : Col) : Col := ⟨(j.val + 1) % 7, by omega⟩
def residue (i : Nat) : Fin 3 := ⟨i % 3, by omega⟩
def rows : Vector (Vector Nat 7) 3 :=
  #v[#v[0,1,2,3,6,5,4], #v[0,2,3,5,6,4,1], #v[1,4,0,2,6,5,3]]
def off (r : Fin 3) (j : Col) : Nat := (rows.get r).get j
def idx (i : Nat) (j : Col) : Nat := 7*i + off (residue i) j
def odd (k : Nat) : Nat := 2*k + 1
def label (i : Nat) (j : Col) : Nat := odd (idx i j)

private theorem offLt : ∀ (r : Fin 3) (j : Col), off r j < 7 := by decide
private theorem offInj :
    ∀ (r : Fin 3) (a b : Col), off r a = off r b → a = b := by decide
private theorem offOnto :
    ∀ (r : Fin 3) (b : Col), ∃ j : Col, off r j = b.val := by decide

def code {n : Nat} (v : Fin n × Col) : Fin (7*n) :=
  ⟨idx v.1.val v.2, by
    have hl := offLt (residue v.1.val) v.2
    have hi := v.1.isLt
    unfold idx
    omega⟩

private theorem codeInj {n : Nat} (u v : Fin n × Col) (h : code u = code v) : u = v := by
  rcases u with ⟨⟨i, hi⟩, a⟩
  rcases v with ⟨⟨k, hk⟩, b⟩
  have hh : 7*i + off (residue i) a = 7*k + off (residue k) b := congrArg Fin.val h
  have ha := offLt (residue i) a
  have hb := offLt (residue k) b
  have ik : i = k := by omega
  subst k
  have ab := offInj (residue i) a b (by omega)
  subst b
  rfl

private theorem codeOnto {n : Nat} (k : Fin (7*n)) :
    ∃ v : Fin n × Col, code v = k := by
  let i : Fin n := ⟨k.val / 7, by have := k.isLt; omega⟩
  obtain ⟨j, hj⟩ := offOnto (residue i.val) ⟨k.val % 7, by omega⟩
  refine ⟨(i,j), Fin.ext ?_⟩
  change 7*(k.val / 7) + off (residue i.val) j = k.val
  change off (residue i.val) j = k.val % 7 at hj
  omega

private theorem period (i t : Nat) (j : Col) :
    label (i + 72*t) j = label i j + 1008*t := by
  have hr : residue (i + 72*t) = residue i := Fin.ext (by
    change (i + 72*t) % 3 = i % 3
    omega)
  simp only [label, odd, idx, hr]
  omega

abbrev Cert (a b : Nat) : Prop :=
  Nat.gcd a b = 1 ∧ (if a ≤ b then b-a else a-b) ∣ 1008

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checks : ∀ (i : Fin 72) (j : Col),
    Cert (label i.val j) (label i.val (next j)) ∧
    Cert (label i.val j) (label (i.val+1) j) := by decide

private theorem shiftOrdered (a b t : Nat) (hab : a ≤ b) (hd : b-a ∣ 1008) :
    Nat.gcd (a+1008*t) (b+1008*t) = Nat.gcd a b := by
  have hy : b+1008*t = (a+1008*t) + (b-a) := by omega
  have hd' := Nat.dvd_trans hd (Nat.dvd_mul_right 1008 t)
  calc
    _ = Nat.gcd (a+1008*t) (b-a) := by rw [hy, Nat.gcd_self_add_right]
    _ = Nat.gcd a (b-a) := Nat.gcd_add_right_left_of_dvd a hd'
    _ = Nat.gcd a b := Nat.gcd_sub_self_right hab

private theorem lift {a b : Nat} (h : Cert a b) (t : Nat) :
    Nat.gcd (a+1008*t) (b+1008*t) = 1 := by
  rcases h with ⟨hg, hd⟩
  by_cases hab : a ≤ b
  · exact (shiftOrdered a b t hab (by simpa [hab] using hd)).trans hg
  · rw [Nat.gcd_comm]
    exact (shiftOrdered b a t (by omega) (by simpa [hab] using hd)).trans
      ((Nat.gcd_comm b a).trans hg)

private theorem edges (i : Nat) (j : Col) :
    Nat.gcd (label i j) (label i (next j)) = 1 ∧
    Nat.gcd (label i j) (label (i+1) j) = 1 := by
  let r : Fin 72 := ⟨i % 72, by omega⟩
  let t := i / 72
  have hi : i = r.val + 72*t := by dsimp [r,t]; omega
  have hi' : i+1 = (r.val+1) + 72*t := by omega
  have h (a : Col) : label i a = label r.val a + 1008*t :=
    (congrArg (fun k => label k a) hi).trans (period _ _ _)
  have h' : label (i+1) j = label (r.val+1) j + 1008*t :=
    (congrArg (fun k => label k j) hi').trans (period _ _ _)
  constructor
  · rw [h j, h (next j)]
    exact lift (checks r j).1 t
  · rw [h j, h']
    exact lift (checks r j).2 t

theorem oddPrime (n : Nat) : ∃ f : Fin n × Col → Fin (7*n),
    (∀ u v, f u = f v → u = v) ∧ (∀ k, ∃ v, f v = k) ∧
    (∀ (i : Fin n) (j : Col), Nat.gcd (odd (f (i,j)).val) (odd (f (i,next j)).val) = 1) ∧
    (∀ (i k : Fin n) (j : Col), k.val = i.val+1 →
      Nat.gcd (odd (f (i,j)).val) (odd (f (k,j)).val) = 1) := by
  refine ⟨code, codeInj, codeOnto, ?_, ?_⟩
  · intro i j
    exact (edges i.val j).1
  · intro i k j hik
    change Nat.gcd (label i.val j) (label k.val j) = 1
    rw [hik]
    exact (edges i.val j).2

#print axioms oddPrime
end Heptagonal
