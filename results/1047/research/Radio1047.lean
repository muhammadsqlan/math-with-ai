import Init
set_option linter.unusedVariables false
namespace Radio1047
def lineDist (u v : Nat) : Nat := u - v + (v - u)
def cycleDist (n u v : Nat) : Nat := min (lineDist u v) (n - lineDist u v)
def feasible (q b : Nat) : Prop :=
  ∃ f : Fin (4*q) → Fin (b+1), ∀ u v, u ≠ v →
    4*q - 4 ≤ lineDist (f u).val (f v).val + cycleDist (4*q) u.val v.val
def exactSpan (q : Nat) : Prop :=
  let s := 8*q*q - 14*q + 3
  feasible q s ∧ ∀ b : Nat, feasible q b → s ≤ b

theorem evenDistance (q u v : Nat) (hu : u < 4*q) (hv : v < 4*q)
    (h : cycleDist (4*q) u v = 2 ∨ cycleDist (4*q) u v = 2*q) :
    u % 2 = v % 2 := by
  unfold cycleDist lineDist at h
  omega

theorem diameter (q u v : Nat) (hu : u < 4*q) (hv : v < 4*q) :
    cycleDist (4*q) u v ≤ 2*q := by
  unfold cycleDist lineDist
  omega

theorem perimeter (n u v w : Nat) (hu : u < n) (hv : v < n) (hw : w < n) :
    cycleDist n u v + cycleDist n v w + cycleDist n u w ≤ n := by
  have h₁ := Nat.min_le_left (lineDist u v) (n - lineDist u v)
  have h₂ := Nat.min_le_left (lineDist v w) (n - lineDist v w)
  have h₃ := Nat.min_le_left (lineDist u w) (n - lineDist u w)
  have h₄ := Nat.min_le_right (lineDist u v) (n - lineDist u v)
  have h₅ := Nat.min_le_right (lineDist v w) (n - lineDist v w)
  have h₆ := Nat.min_le_right (lineDist u w) (n - lineDist u w)
  change cycleDist n u v ≤ _ at h₁ h₄
  change cycleDist n v w ≤ _ at h₂ h₅
  change cycleDist n u w ≤ _ at h₃ h₆
  unfold lineDist at h₁ h₂ h₃ h₄ h₅ h₆
  omega

theorem chain (F C : Nat → Nat) (p m : Nat)
    (h : ∀ j, j < m → F j + p ≤ F (j+1) ∧
       (F (j+1) ≤ F j + p → C (j+1) = C j)) :
    F 0 + m*p ≤ F m ∧ (F m ≤ F 0 + m*p → ∀ j, j ≤ m → C j = C 0) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    obtain ⟨prev, eqPrev⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨last, eqLast⟩ := h m (by omega)
    rw [Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro tight j hj
    have part := eqPrev (by omega)
    by_cases atLast : j = m+1
    · subst j
      exact (eqLast (by omega)).trans (part m (by omega))
    · exact part j (by omega)

theorem orderedLower (q : Nat) (hq : 4 ≤ q) (x L : Nat → Nat)
    (bounds : ∀ i, i < 4*q → x i < 4*q)
    (covers : ∀ v, v < 4*q → ∃ i, i < 4*q ∧ x i = v)
    (rad : ∀ i j, i < j → j < 4*q →
       L i + (4*q-4) ≤ L j + cycleDist (4*q) (x i) (x j)) :
    L 0 + ((2*q-1)*(4*q-6) + (2*q-4) + 1) ≤ L (4*q-1) := by
  let m := 2*q-1
  let a := 2*q-4
  let p := 4*q-6
  have single (i : Nat) (hi : i+1 < 4*q) :
      L i + a ≤ L (i+1) ∧
      (L (i+1) ≤ L i + a → x (i+1) % 2 = x i % 2) := by
    have h := rad i (i+1) (by omega) hi
    have d := diameter q (x i) (x (i+1)) (bounds _ (by omega)) (bounds _ hi)
    dsimp [a]
    refine ⟨by omega, fun he => ?_⟩
    exact (evenDistance q _ _ (bounds _ (by omega)) (bounds _ hi) (Or.inr (by omega))).symm
  have double (i : Nat) (hi : i+2 < 4*q) :
      L i + p ≤ L (i+2) ∧
      (L (i+2) ≤ L i + p → x (i+2) % 2 = x i % 2) := by
    have h1 := rad i (i+1) (by omega) (by omega)
    have h2 := rad (i+1) (i+2) (by omega) hi
    have h3 := rad i (i+2) (by omega) hi
    have tri := perimeter (4*q) (x i) (x (i+1)) (x (i+2))
      (bounds _ (by omega)) (bounds _ (by omega)) (bounds _ hi)
    dsimp [p]
    refine ⟨by omega, fun he => ?_⟩
    exact (evenDistance q _ _ (bounds _ (by omega)) (bounds _ hi) (Or.inl (by omega))).symm
  have run (s : Nat) (hs : s ≤ 1) :=
    chain (fun j => L (s+2*j)) (fun j => x (s+2*j) % 2) p m (by
      intro j hj
      have h := double (s+2*j) (by dsimp [m] at hj; omega)
      simpa only [Nat.mul_succ, Nat.add_assoc] using h)
  obtain ⟨be,pe⟩ := run 0 (by omega)
  obtain ⟨bo,po⟩ := run 1 (by omega)
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at be pe bo po
  have tail : 4*q-1 = 2*m+1 := by dsimp [m]; omega
  rw [tail]
  change L 0 + (m*p + a + 1) ≤ L (2*m+1)
  have last := (single (2*m) (by dsimp [m]; omega)).1
  obtain ⟨first, firstPar⟩ := single 0 (by omega)
  change L 0 + a ≤ L 1 at first
  change (L 1 ≤ L 0 + a → x 1 % 2 = x 0 % 2) at firstPar
  rw [Nat.add_comm 1 (2*m)] at bo po
  by_cases goal : L 0 + (m*p + a + 1) ≤ L (2*m+1)
  · exact goal
  exfalso
  have ce := pe (by omega)
  have co := po (by omega)
  have c1 := firstPar (by omega)
  have monochrome (i : Nat) (hi : i < 4*q) : x i % 2 = x 0 % 2 := by
    have small : i/2 ≤ m := by dsimp [m]; omega
    by_cases even : i%2 = 0
    · simpa only [show 2*(i/2) = i by omega] using ce (i/2) small
    · simpa only [show 1+2*(i/2) = i by omega] using (co (i/2) small).trans c1
  obtain ⟨i, hi, ei⟩ := covers 0 (by omega)
  obtain ⟨j, hj, ej⟩ := covers 1 (by omega)
  have c0 := monochrome i hi
  have cOdd := monochrome j hj
  rw [ei] at c0
  rw [ej] at cOdd
  omega

def lowerEnd (q : Nat) := (2*q-1)*(4*q-6) + (2*q-4)

theorem lower (q b : Nat) (hq : 4 ≤ q) (hb : feasible q b) :
    lowerEnd q + 1 ≤ b := by
  obtain ⟨f, hr⟩ := hb
  let cmp (u v : Fin (4*q)) := decide ((f u).val ≤ (f v).val)
  let xs := (List.finRange (4*q)).mergeSort cmp
  have len : xs.length = 4*q := by simp [xs]
  have nd : xs.Nodup := (List.mergeSort_perm _ _).symm.nodup (List.nodup_finRange _)
  have sorted : xs.Pairwise (fun u v => (f u).val ≤ (f v).val) := by
    have r := List.pairwise_mergeSort (le := cmp)
      (by intro u v w; simp [cmp]; omega) (by intro u v; simp [cmp]; omega)
      (List.finRange (4*q))
    simpa [xs, cmp] using r
  let X (i : Nat) : Fin (4*q) := if h : i < xs.length then xs[i] else ⟨0, by omega⟩
  have nth (i) (h : i < xs.length) : X i = xs[i] := by simp [X,h]
  have bound := orderedLower q hq (fun i => (X i).val) (fun i => (f (X i)).val)
    (fun i _ => (X i).isLt) (by
      intro v hv
      let u : Fin (4*q) := ⟨v,hv⟩
      have mem : u ∈ xs := List.mem_mergeSort.mpr (List.mem_finRange u)
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem mem
      exact ⟨i, by omega, congrArg Fin.val ((nth i hi).trans he)⟩) (by
      intro i j hij hj
      have hj' : j < xs.length := by omega
      have hi' : i < xs.length := by omega
      have neq : xs[i] ≠ xs[j] := fun he => (Nat.ne_of_lt hij) (nd.getElem_inj.mp he)
      have h := hr _ _ neq
      have ord := List.pairwise_iff_getElem.mp sorted i j hi' hj' hij
      rw [nth i hi', nth j hj']
      unfold lineDist at h
      omega)
  have mx := (f (X (4*q-1))).isLt
  unfold lowerEnd
  omega

def pos (q i : Nat) : Nat :=
  if i < 2*q then
    if i%2 = 0 then i else i-1+2*q
  else
    if i%2 = 0 then i+1 else i-2*q

def label (q i : Nat) : Nat :=
  (2*q-4)*i + 2*(i/2) + (if i < 2*q then 0 else 1)

theorem covered (q v : Nat) (hq : 4 ≤ q) (hv : v < 4*q) :
    ∃ i, i < 4*q ∧ pos q i = v := by
  by_cases lo : v < 2*q <;> by_cases even : v%2 = 0
  · exact ⟨v, hv, by simp [pos,lo,even]⟩
  · refine ⟨v+2*q, by omega, ?_⟩
    simp [pos, show ¬v+2*q<2*q by omega, even]
  · refine ⟨v+1-2*q, by omega, ?_⟩
    simp [pos, show v+1-2*q<2*q by omega, show ¬(v+1-2*q)%2=0 by omega]; omega
  · refine ⟨v-1, by omega, ?_⟩
    simp [pos, show ¬v-1<2*q by omega, show (v-1)%2=0 by omega]; omega

theorem upperStep (q i : Nat) (hq : 4 ≤ q) (hi : i+1 < 4*q) :
    label q i + (4*q-4) ≤ label q (i+1) + cycleDist (4*q) (pos q i) (pos q (i+1)) := by
  simp only [label, pos, Nat.mul_add, Nat.mul_one, cycleDist, lineDist]
  repeat' split
  all_goals omega

theorem upperTwo (q i : Nat) (hq : 4 ≤ q) (hi : i+2 < 4*q) :
    label q i + (4*q-4) ≤ label q (i+2) + cycleDist (4*q) (pos q i) (pos q (i+2)) := by
  simp only [label, pos, Nat.mul_add, cycleDist, lineDist]
  repeat' split
  all_goals omega

theorem upperPairs (q i j : Nat) (hq : 4 ≤ q) (hij : i < j) (hj : j < 4*q) :
    label q i + (4*q-4) ≤ label q j + cycleDist (4*q) (pos q i) (pos q j) := by
  by_cases h1 : j = i+1
  · subst j; exact upperStep q i hq hj
  by_cases h2 : j = i+2
  · subst j; exact upperTwo q i hq hj
  have far := Nat.mul_le_mul_left (2*q-4) (show i+3 ≤ j by omega)
  rw [Nat.mul_add] at far
  unfold label
  split <;> split <;> omega

theorem labelMono (q i j : Nat) (hij : i ≤ j) : label q i ≤ label q j := by
  have h := Nat.mul_le_mul_left (2*q-4) hij
  unfold label
  split <;> split <;> omega

theorem upper (q : Nat) (hq : 4 ≤ q) : feasible q (label q (4*q-1)) := by
  let idx (u : Fin (4*q)) := Classical.choose (covered q u.val hq u.isLt)
  have rep (u : Fin (4*q)) : idx u < 4*q ∧ pos q (idx u) = u.val :=
    Classical.choose_spec (covered q u.val hq u.isLt)
  have good (u v : Fin (4*q)) (huv : idx u < idx v) :
      4*q-4 ≤ lineDist (label q (idx u)) (label q (idx v)) + cycleDist (4*q) u.val v.val := by
    have h := upperPairs q _ _ hq huv (rep v).1
    rw [(rep u).2, (rep v).2] at h
    unfold lineDist
    omega
  refine ⟨fun u => ⟨label q (idx u), ?_⟩, ?_⟩
  · have hi := (rep u).1
    have le := labelMono q (idx u) (4*q-1) (by omega)
    omega
  · intro u v huv
    change 4*q-4 ≤ lineDist (label q (idx u)) (label q (idx v)) + cycleDist (4*q) u.val v.val
    by_cases ordered : idx u < idx v
    · exact good _ _ ordered
    have ne : idx u ≠ idx v := by
      intro h
      exact huv (Fin.ext ((rep u).2.symm.trans ((congrArg (pos q) h).trans (rep v).2)))
    have h := good v u (by omega)
    have symmDist (i j : Nat) : lineDist i j = lineDist j i := Nat.add_comm _ _
    unfold cycleDist at h ⊢
    rw [symmDist (label q (idx v)) (label q (idx u)), symmDist v.val u.val] at h
    exact h

theorem arithmetic (q : Nat) (hq : 4 ≤ q) :
    lowerEnd q + 1 = 8*q*q - 14*q + 3 ∧ label q (4*q-1) = 8*q*q - 14*q + 3 := by
  let t := q-4
  have eq : q = t+4 := by dsimp [t]; omega
  have e1 : 2*q-1 = 2*t+7 := by omega
  have e2 : 4*q-6 = 4*t+10 := by omega
  have e3 : 2*q-4 = 2*t+4 := by omega
  have e4 : 4*q-1 = 4*t+15 := by omega
  have e5 : (4*t+15)/2 = 2*t+7 := by omega
  have e6 : ¬4*t+15 < 2*q := by omega
  have sq : 8*q*q = 8*t*t+64*t+128 := by rw [eq]; grind
  have pr : (2*t+7)*(4*t+10) = 8*t*t+48*t+70 := by grind
  have pl : (2*t+4)*(4*t+15) = 8*t*t+46*t+60 := by grind
  simp only [lowerEnd,label,e1,e2,e3,e4,e5,if_neg e6,sq,pr,pl]
  omega

theorem radio_cycle_exact (q : Nat) (hq : 4 ≤ q) : exactSpan q := by
  obtain ⟨lo,hi⟩ := arithmetic q hq
  constructor
  · rw [← hi]
    exact upper q hq
  · intro b hb
    rw [← lo]
    exact lower q b hq hb
#print axioms radio_cycle_exact
end Radio1047
