import Graph
import TwoDoubledWitnesses

namespace Doubled1500

def mkRed (n : ℕ) : Matrix n := fun i j =>
  if i = j then 0 else TwoDoubledWitnesses.red n (min i.val j.val) (max i.val j.val)

def pairNat (a b : ℕ) (i j : Fin n) : Prop := (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)
instance (a b : ℕ) (i j : Fin n) : Decidable (pairNat a b i j) := by unfold pairNat; infer_instance
def marker (n : ℕ) (i j : Fin n) : Prop := pairNat 0 1 i j ∨ pairNat 1 2 i j
instance (i j : Fin n) : Decidable (marker n i j) := by unfold marker; infer_instance

def mkBlue (n : ℕ) : Matrix n := fun i j => totalBound (marker n) i j - mkRed n i j

theorem marker_symm (n : ℕ) (i j : Fin n) : marker n i j ↔ marker n j i := by
  unfold marker pairNat
  tauto

theorem mkRed_symm (n : ℕ) (i j : Fin n) : mkRed n i j = mkRed n j i := by
  simp [mkRed, eq_comm, min_comm, max_comm]

theorem mkBlue_symm (n : ℕ) (i j : Fin n) : mkBlue n i j = mkBlue n j i := by
  unfold mkBlue totalBound
  rw [mkRed_symm]
  have h' : (i=j) ↔ (j=i) := eq_comm
  rw [if_congr h' (by rfl) (if_congr (marker_symm _ _ _) rfl rfl)]

instance (m : Matrix n) : Decidable (Local m) := by unfold Local; infer_instance

structure Good (n : ℕ) : Prop where
  redLocal : Local (mkRed n)
  blueLocal : Local (mkBlue n)
  total : ∀ i j, mkRed n i j + mkBlue n i j = totalBound (marker n) i j

theorem good6 : Good 6 := ⟨by decide, by decide, by decide⟩
theorem good7 : Good 7 := ⟨by decide, by decide, by decide⟩
theorem good8 : Good 8 := ⟨by decide, by decide, by decide⟩
theorem good9 : Good 9 := ⟨by decide, by decide, by decide⟩
theorem good10 : Good 10 := ⟨by decide, by decide, by decide⟩

def witnessGraph {n : ℕ} (h : Good n) : Graph n :=
  ⟨mkRed n, mkBlue n, mkRed_symm n, mkBlue_symm n, by simp [mkRed],
    by simp [mkBlue, totalBound, mkRed], h.redLocal, h.blueLocal⟩

def TwoDoubling (g : Graph n) (a b c d : Fin n) : Prop :=
  ∀ i j, g.r i j + g.b i j = totalBound (fun i j => pair a b i j ∨ pair c d i j) i j

theorem marker_bridge (n : ℕ) {a b c : Fin n} (ha : a.val = 0) (hb : b.val = 1)
    (hc : c.val = 2) (i j : Fin n) :
    marker n i j ↔ pair a b i j ∨ pair b c i j := by
  unfold marker pairNat pair
  simp only [← ha, ← hb, ← hc, Fin.val_inj]

theorem upper (n : ℕ) (h : 6 ≤ n) (h' : n ≤ 10) :
    ∃ (g : Graph n) (a b c : Fin n), (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ TwoDoubling g a b b c := by
  have H : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  have hg : Good n := by
    rcases H with rfl|rfl|rfl|rfl|rfl
    · exact good6
    · exact good7
    · exact good8
    · exact good9
    · exact good10
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  refine ⟨witnessGraph hg, a, b, c, ?_, ?_⟩
  · simp [a,b,c,Fin.ext_iff]
  · intro i j
    change mkRed n i j + mkBlue n i j = _
    rw [hg.total]
    unfold totalBound
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false]
      exact if_congr (marker_bridge n (a:=a) (b:=b) (c:=c) rfl rfl rfl i j) rfl rfl

#print axioms upper
end Doubled1500
