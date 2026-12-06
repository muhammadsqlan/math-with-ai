import Std
namespace Workings.Catalogue

abbrev Graph := Nat → Nat → Bool
def adj (g i j : Nat) : Bool :=
  i != j && g.testBit ((max i j)*(max i j-1)/2 + min i j)

structure PermN (n : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i<n, f i<n
  onto : ∀ j<n, ∃ i<n, f i=j
  inj : ∀ i<n, ∀ j<n, f i=f j → i=j

theorem perm_comp {n f g} (hf : PermN n f) (hg : PermN n g) :
    PermN n (f ∘ g) := by
  constructor
  · exact fun i hi => hf.bound _ (hg.bound i hi)
  · intro j hj; obtain ⟨a,ha,eq⟩ := hf.onto j hj
    obtain ⟨b,hb,eq'⟩ := hg.onto a ha
    exact ⟨b,hb,by simp [Function.comp,eq',eq]⟩
  · exact fun i hi j hj eq => hg.inj i hi j hj (hf.inj _ (hg.bound _ hi) _ (hg.bound _ hj) eq)

def lift (n : Nat) (f : Nat → Nat) (i : Nat) := if i=n then n else f i
theorem perm_lift {n f} (h : PermN n f) : PermN (n+1) (lift n f) := by
  constructor
  · intro i hi; by_cases e : i=n
    · simp [lift,e]
    · have := h.bound i (by omega); simp [lift,e]; omega
  · intro j hj; by_cases e : j=n
    · subst j; exact ⟨n,by omega,by simp [lift]⟩
    · obtain ⟨i,hi,eq⟩ := h.onto j (by omega)
      exact ⟨i,by omega,by simp [lift, Nat.ne_of_lt hi,eq]⟩
  · intro i hi j hj eq; by_cases ei : i=n <;> by_cases ej : j=n
    · omega
    · have := h.bound j (by omega); simp [lift,ei,ej] at eq; omega
    · have := h.bound i (by omega); simp [lift,ei,ej] at eq; omega
    · exact h.inj i (by omega) j (by omega) (by simpa [lift,ei,ej] using eq)

def word (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (f 0).toNat + 2*word (fun i => f (i+1)) n

theorem word_small (f : Nat → Bool) (n : Nat) : word f n < 2^n := by
  induction n generalizing f with
  | zero => simp [word]
  | succ n ih =>
    have := ih (fun i => f (i+1))
    cases h : f 0 <;> simp [word,h,Nat.pow_succ] <;> omega

theorem word_at (f : Nat → Bool) (n i : Nat) (hi : i<n) : (word f n).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases h : f 0 <;> simp [word,h,Nat.testBit_zero]
    | succ i =>
      have div (a : Nat) : (2*a+1)/2 = a := by omega
      cases h : f 0 <;> simp [word,h,Nat.testBit_succ, Nat.add_comm 1, div, ih _ i (by omega)]

def extended (n g b i j : Nat) : Bool :=
  if i=n then (j != n && b.testBit j) else if j=n then b.testBit i else adj g i j

def Simple (G : Graph) := (∀ i, G i i = false) ∧ (∀ i j, G i j = G j i)
def Covers (n : Nat) (reps : Array Nat) : Prop :=
  ∀ G : Graph, Simple G → ∃ k < reps.size, ∃ f, PermN n f ∧
    ∀ i<n, ∀ j<n, G (f i) (f j) = adj reps[k]! i j

def reps0 : Array Nat := #[0]
theorem zero_covers : Covers 0 reps0 := by
  intro G _
  refine ⟨0,by decide,id,⟨by omega,by omega,by omega⟩,?_⟩
  omega

def allN (n : Nat) (p : Nat → Bool) := (List.range n).all p
theorem allN_spec {n p} : allN n p = true ↔ ∀ i<n, p i = true := by
  simp [allN,List.all_eq_true]

def permAt (code i : Nat) := (code >>> (3*i)) &&& 7

/-- Each augmentation certificate names its representative and a permutation. -/
def tableOK (n : Nat) (a b moves : Array Nat) := allN a.size fun k =>
  allN (2^n) fun m =>
    let ticket := moves[k*2^n+m]?.getD 0
    let j := ticket >>> 24
    let f := permAt ticket
    j < b.size && allN (n+1) (fun x =>
      f x < n+1 &&
      (List.range (n+1)).any (fun y => f y == x) &&
      allN (n+1) (fun y => (f x != f y || x == y) &&
        (adj b[j]! x y == extended n a[k]! m (f x) (f y))))

theorem next_covers {n a b moves} (prior : Covers n a) (ok : tableOK n a b moves = true) :
    Covers (n+1) b := by
  intro G simple
  obtain ⟨k,hk,g,hg,rep⟩ := prior G simple
  let m := word (fun i => G (g i) n) n
  have small : m < 2^n := word_small _ _
  have t := allN_spec.mp (allN_spec.mp ok k hk) m small
  let code := moves[k*2^n+m]?.getD 0
  let j := code >>> 24
  let f := permAt code
  change (decide (j < b.size) && allN (n+1) _) = true at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨hj,rows⟩ := t
  have row := allN_spec.mp rows
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,beq_iff_eq,
    allN_spec,Bool.or_eq_true,bne_iff_ne] at row
  have hf : PermN (n+1) f := by
    refine ⟨fun i hi => (row i hi).1.1,fun i hi => (row i hi).1.2,?_⟩
    intro i hi y hy eq
    exact ((row i hi).2 y hy).1.resolve_left (by simpa [f,code] using eq)
  have grow (x : Nat) (hx : x<n+1) (y : Nat) (hy : y<n+1) :
      G (lift n g x) (lift n g y) = extended n a[k]! m x y := by
    by_cases ex : x=n <;> by_cases ey : y=n
    · simp [extended,lift,ex,ey,simple.1]
    · simp [extended,lift,ex,ey,m,word_at _ _ _ (by omega : y<n),simple.2 n (g y)]
    · simp [extended,lift,ex,ey,m,word_at _ _ _ (by omega : x<n)]
    · simpa [extended,lift,ex,ey] using rep x (by omega) y (by omega)
  refine ⟨j,of_decide_eq_true hj,lift n g ∘ f,perm_comp (perm_lift hg) hf,?_⟩
  intro x hx y hy
  exact (grow _ (hf.bound _ hx) _ (hf.bound _ hy)).trans ((row x hx).2 y hy).2.symm

end Workings.Catalogue
