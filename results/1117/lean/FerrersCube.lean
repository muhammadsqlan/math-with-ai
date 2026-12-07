import Std

namespace FerrersCube
inductive Axis | x | y | z deriving DecidableEq

private theorem third {a b c d : Axis} (ab : a ≠ b) (ca : c ≠ a)
    (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) : d = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

structure Board where
  w : Nat
  h : Nat
  cell : Nat → Nat → Prop
  down : ∀ {i j k l}, cell i j → k ≤ i → l ≤ j → cell k l
  bounds : ∀ {i j}, cell i j → i < w ∧ j < h
  u : Nat → Axis
  v : Nat → Axis
  n : Nat → Nat → Axis
  side : Nat → Nat → Bool
  uv : ∀ {i j}, cell i j → u i ≠ v j
  nu : ∀ {i j}, cell i j → n i j ≠ u i
  nv : ∀ {i j}, cell i j → n i j ≠ v j
  along : ∀ {i j}, cell (i+1) j → n i j = n (i+1) j →
    side i j = side (i+1) j
  up : ∀ {i j}, cell i (j+1) → n i j = n i (j+1) →
    side i j = side i (j+1)

def Board.swap (p : Board) : Board where
  w := p.h
  h := p.w
  cell i j := p.cell j i
  down := fun h a b => p.down h b a
  bounds := fun h => (p.bounds h).symm
  u := p.v
  v := p.u
  n i j := p.n j i
  side i j := p.side j i
  uv := fun h => Ne.symm (p.uv h)
  nu := fun h => p.nv h
  nv := fun h => p.nu h
  along := fun h e => p.up h e
  up := fun h e => p.along h e

def Hit (p : Board) (a : Axis) (b : Bool) :=
  ∃ i j, p.cell i j ∧ p.n i j = a ∧ p.side i j = b

private theorem bottom (p : Board) {i j : Nat} (h : p.cell i j)
    (e : p.n i j = p.u 0) :
    p.u i ≠ p.u 0 ∧ p.n i 0 = p.u 0 ∧ p.side i 0 = p.side i j := by
  have ne : p.u i ≠ p.u 0 := fun he => p.nu h (e.trans he.symm)
  have ns (k : Nat) (hk : k ≤ j) : p.n i k = p.u 0 := by
    have h1 := p.down h (Nat.le_refl i) hk
    exact third (p.uv h1) (Ne.symm ne) (p.uv (p.down h (Nat.zero_le i) hk))
      (p.nu h1) (p.nv h1)
  have ss (k : Nat) : k ≤ j → p.side i 0 = p.side i k := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have h0 : k ≤ j := by omega
      exact (ih h0).trans (p.up (p.down h (Nat.le_refl i) hk)
        ((ns k h0).trans (ns (k+1) hk).symm))
  exact ⟨ne, ns 0 (Nat.zero_le j), ss j (Nat.le_refl j)⟩

private theorem arm (p : Board) (r : Axis) (hru : r ≠ p.u 0)
    (hrv : r ≠ p.v 0) (hits : ∀ b, Hit p (p.u 0) b) :
    ∃ i, 0 < i ∧ i+3 ≤ p.w ∧ p.u i = r := by
  obtain ⟨i,j,hij,ni,si⟩ := hits false
  obtain ⟨k,l,hkl,nk,sk⟩ := hits true
  obtain ⟨ui,bi,ti⟩ := bottom p hij ni
  obtain ⟨uk,bk,tk⟩ := bottom p hkl nk
  have hi := p.down hij (Nat.le_refl i) (Nat.zero_le j)
  have hk := p.down hkl (Nat.le_refl k) (Nat.zero_le l)
  have neq : p.side i 0 ≠ p.side k 0 := by rw [ti,si,tk,sk]; decide
  have ik : i ≠ k := fun e => neq (congrArg (fun x => p.side x 0) e)
  have i1 : i+1 ≠ k := by
    rintro rfl
    exact neq (p.along hk (bi.trans bk.symm))
  have k1 : k+1 ≠ i := by
    rintro rfl
    exact neq (p.along hi (bk.trans bi.symm)).symm
  have i0 : i ≠ 0 := fun e => ui (congrArg p.u e)
  have k0 : k ≠ 0 := fun e => uk (congrArg p.u e)
  have ii := (p.bounds hi).1
  have kk := (p.bounds hk).1
  have uv := p.uv (p.down hi (Nat.zero_le i) (Nat.le_refl 0))
  by_cases q : i < k
  · exact ⟨i, by omega, by omega, third uv hru hrv ui (p.uv hi)⟩
  · exact ⟨k, by omega, by omega, third uv hru hrv uk (p.uv hk)⟩

theorem necessary (p : Board) (hits : ∀ a b, Hit p a b) :
    4 ≤ p.w ∧ 4 ≤ p.h ∧ ¬ p.cell (p.w-3) (p.h-3) := by
  obtain ⟨i,j,h,_,_⟩ := hits Axis.x false
  have h0 := p.down h (Nat.zero_le i) (Nat.zero_le j)
  obtain ⟨a,ha,wa,ea⟩ := arm p (p.n 0 0) (p.nu h0) (p.nv h0) (hits _)
  have sh (s : Bool) : Hit p.swap (p.v 0) s := by
    obtain ⟨u,v,hv,nv,sv⟩ := hits (p.v 0) s
    exact ⟨v,u,hv,nv,sv⟩
  obtain ⟨b,hb,hb',eb⟩ := arm p.swap (p.n 0 0) (p.nv h0) (p.nu h0) sh
  change b+3 ≤ p.h at hb'
  change p.v b = p.n 0 0 at eb
  refine ⟨by omega, by omega, fun hc => ?_⟩
  exact p.uv (p.down hc (by omega : a ≤ p.w-3) (by omega : b ≤ p.h-3))
    (ea.trans eb.symm)

def flipBit (p : Axis → Bool) (a : Axis) : Axis → Bool :=
  fun t => if t = a then !(p t) else p t

structure Grid where
  w : Nat
  h : Nat
  cell : Nat → Nat → Prop
  down : ∀ {i j k l}, cell i j → k ≤ i → l ≤ j → cell k l
  bounds : ∀ {i j}, cell i j → i < w ∧ j < h
  vertex : Nat → Nat → Axis → Bool
  hor : Nat → Nat → Axis
  ver : Nat → Nat → Axis
  n : Nat → Nat → Axis
  axes : ∀ {i j}, cell i j →
    hor i j ≠ ver i j ∧ n i j ≠ hor i j ∧ n i j ≠ ver i j
  parallel : ∀ {i j}, cell i j →
    hor i (j+1) = hor i j ∧ ver (i+1) j = ver i j
  square : ∀ {i j}, cell i j →
    vertex (i+1) j = flipBit (vertex i j) (hor i j) ∧
    vertex i (j+1) = flipBit (vertex i j) (ver i j) ∧
    vertex (i+1) (j+1) = flipBit (flipBit (vertex i j) (hor i j)) (ver i j)

private theorem propagate {f : Nat → Axis} (k : Nat)
    (step : ∀ t, t < k → f (t+1) = f t) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (step k (Nat.lt_succ_self k)).trans (ih (fun t ht => step t (by omega)))

private def Grid.board (g : Grid) : Board := by
  have haxis {i j} (h : g.cell i j) : g.hor i j = g.hor i 0 :=
    propagate j fun t ht => (g.parallel (g.down h (Nat.le_refl i) (Nat.le_of_lt ht))).1
  have vaxis {i j} (h : g.cell i j) : g.ver i j = g.ver 0 j :=
    propagate (f := fun t => g.ver t j) i fun t ht =>
      (g.parallel (g.down h (Nat.le_of_lt ht) (Nat.le_refl j))).2
  refine { w := g.w, h := g.h, cell := g.cell, down := g.down, bounds := g.bounds,
           u := fun i => g.hor i 0, v := fun j => g.ver 0 j, n := g.n,
           side := fun i j => g.vertex i j (g.n i j),
           uv := ?_, nu := ?_, nv := ?_, along := ?_, up := ?_ }
  · intro i j h
    simpa only [← haxis h, ← vaxis h] using (g.axes h).1
  · intro i j h
    exact fun e => (g.axes h).2.1 (e.trans (haxis h).symm)
  · intro i j h
    exact fun e => (g.axes h).2.2 (e.trans (vaxis h).symm)
  · intro i j h e
    have h0 := g.down h (Nat.le_succ i) (Nat.le_refl j)
    rw [← e, (g.square h0).1]
    simp [flipBit, (g.axes h0).2.1]
  · intro i j h e
    have h0 := g.down h (Nat.le_refl i) (Nat.le_succ j)
    rw [← e, (g.square h0).2.1]
    simp [flipBit, (g.axes h0).2.2]

theorem gridNecessary (g : Grid)
    (hits : ∀ a b, ∃ i j, g.cell i j ∧ g.n i j = a ∧ g.vertex i j a = b) :
    4 ≤ g.w ∧ 4 ≤ g.h ∧ ¬ g.cell (g.w-3) (g.h-3) := by
  apply necessary g.board
  intro a b
  obtain ⟨i,j,h,e,s⟩ := hits a b
  refine ⟨i,j,h,e,?_⟩
  change g.vertex i j (g.n i j) = b
  rwa [e]

#print axioms gridNecessary

end FerrersCube
