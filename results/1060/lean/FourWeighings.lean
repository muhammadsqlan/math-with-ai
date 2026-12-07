import Std
set_option maxRecDepth 8192
namespace FourWeighings
abbrev Word := Fin 81

-- Low-order digits come first. Pan digits 0, 1, 2 mean off, left, right.
def digit (w : Word) (i : Nat) := (w.val / 3^i) % 3
def atPan (i d : Nat) (w : Word) := if digit w i = d then 1 else 0
def weight (w : Word) := (List.range 4).countP (fun i => digit w i != 0)
def cls (k : Nat) (w : Word) := if weight w = k then 1 else 0

-- Initial phases 0, 1, 2 mean light, heavy, genuine-weight.
def readAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, w, phase =>
    let d := w % 3
    let out := if d = 0 ∨ phase = 2 then 0 else if phase = 1 then d else 3-d
    let newPhase := if d = 0 then phase else (phase+1)%3
    out + 3 * readAux k (w/3) newPhase

theorem readingFits : ∀ (w : Word) (phase : Fin 3), readAux 4 w.val phase.val < 81 := by decide
def reading (w : Word) (phase : Fin 3) : Word := ⟨readAux 4 w.val phase.val, readingFits w phase⟩
def traces (w : Word) := ([reading w 0, reading w 1, reading w 2]).eraseDups

def total (xs : List Word) (f : Word → Nat) := (xs.map f).sum
@[simp] theorem total_add (xs : List Word) (f g : Word → Nat) :
    total xs (fun w => f w + g w) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

@[simp] theorem total_mul (xs : List Word) (k : Nat) (f : Word → Nat) :
    total xs (fun w => k * f w) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

@[simp] theorem total_one (xs : List Word) :
    total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem countTotal (xs : List Word) (p : Word → Bool) :
    (xs.flatMap traces).countP p = total xs (fun w => (traces w).countP p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons] at *
    omega

def Balanced (xs : List Word) := ∀ j : Fin 4, total xs (atPan j.val 1) = total xs (atPan j.val 2)
def Decodes (xs : List Word) := (xs.flatMap traces).Nodup

theorem total_mono (xs : List Word) {f g : Word → Nat} (h : ∀ w, f w ≤ g w) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have ha := h a
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem capacity (xs : List Word) (hd : Decodes xs) (p : Word → Bool) (f : Word → Nat)
    (hv : ∀ w, f w ≤ (traces w).countP p) (k : Nat) (hk : (List.finRange 81).countP p = k) :
    total xs f ≤ k := by
  apply Nat.le_trans (total_mono xs hv)
  rw [←countTotal, ←hk]
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup hd)
  intro w hw
  exact List.mem_filter.mpr ⟨List.mem_finRange w, (List.mem_filter.mp hw).2⟩

def wtP (k : Nat) (w : Word) := weight w == k
def middle (w : Word) := digit w 0 == 0 && digit w 1 != 0 && digit w 2 != 0 && digit w 3 == 0

theorem arithmetic (N a b c d e k : Nat) (size : N = a+b+c+d+e)
    (h0 : a+b ≤ 1) (h1 : 2*(b+c) ≤ 8) (h2 : c+3*d+e ≤ 24) (h4 : e ≤ 4)
    (he : b+2*c+3*d+4*e = 2*k) : N ≤ 13 := by
  by_cases h : N ≤ 13
  · exact h
  · have hd : d ≤ 5 := by omega
    have hc : c ≤ 4 := by omega
    have hA : a+b = 1 := by omega
    have hC : c = 4 := by omega
    have hD : d = 5 := by omega
    have hE : e = 4 := by omega
    have hB : b = 0 := by omega
    have hOdd : 39 = 2*k := by omega
    omega

theorem upper (xs : List Word) (hb : Balanced xs) (hd : Decodes xs) : xs.length ≤ 13 := by
  have c0 := capacity xs hd (wtP 0) (fun w => cls 0 w + cls 1 w) (by decide) 1 (by decide)
  have c1 := capacity xs hd (wtP 1) (fun w => 2*(cls 1 w + cls 2 w)) (by decide) 8 (by decide)
  have c2 := capacity xs hd (wtP 2) (fun w => cls 2 w + 3*cls 3 w + cls 4 w) (by decide) 24 (by decide)
  have c4 := capacity xs hd middle (cls 4) (by decide) 4 (by decide)
  have sizeId : ∀ w : Word, (1 : Nat) = cls 0 w + cls 1 w + cls 2 w + cls 3 w + cls 4 w := by decide
  have totalId : ∀ w : Word, cls 1 w + 2*cls 2 w + 3*cls 3 w + 4*cls 4 w =
      atPan 0 1 w + atPan 1 1 w + atPan 2 1 w + atPan 3 1 w +
      (atPan 0 2 w + atPan 1 2 w + atPan 2 2 w + atPan 3 2 w) := by decide
  have sizeEq := congrArg (total xs) (funext sizeId)
  have weightEq := congrArg (total xs) (funext totalId)
  simp only [total_one, total_add, total_mul] at c0 c1 c2 sizeEq weightEq
  have b0 : total xs (atPan 0 1) = total xs (atPan 0 2) := hb 0
  have b1 : total xs (atPan 1 1) = total xs (atPan 1 2) := hb 1
  have b2 : total xs (atPan 2 1) = total xs (atPan 2 2) := hb 2
  have b3 : total xs (atPan 3 1) = total xs (atPan 3 2) := hb 3
  rw [b0, b1, b2, b3] at weightEq
  rw [←Nat.two_mul] at weightEq
  exact arithmetic _ _ _ _ _ _ _ sizeEq c0 c1 c2 c4 weightEq

def pack (a b c d : Nat) : Word := ⟨(a+3*b+9*c+27*d)%81, by omega⟩
def flipDigit (d : Nat) := if d = 0 then 0 else 3-d
def mirror (w : Word) := pack (flipDigit (digit w 0)) (flipDigit (digit w 1))
    (flipDigit (digit w 2)) (flipDigit (digit w 3))
def reps := [pack 0 1 0 2, pack 1 2 2 1, pack 1 2 0 2,
             pack 1 2 1 2, pack 1 0 2 0, pack 1 0 1 1]
def witness := reps ++ reps.map mirror ++ [0]

theorem optimum :
    (∃ xs : List Word, xs.length = 13 ∧ Balanced xs ∧ Decodes xs) ∧
    (∀ xs : List Word, Balanced xs → Decodes xs → xs.length ≤ 13) := by
  refine ⟨⟨witness, by decide, ?_, ?_⟩, upper⟩
  · unfold Balanced; decide
  · unfold Decodes; decide

#print axioms optimum
end FourWeighings
