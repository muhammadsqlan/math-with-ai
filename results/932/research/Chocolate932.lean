import Std
namespace Chocolate
def one (h x : Nat) : Nat :=
  if x < h then x else if x % 2 = h % 2 then x+1 else x-1
def base (h : Nat) := 2*h + h%2
def two (h x : Nat) : Nat :=
  if x < base h then one h x
  else if (x + h%2)%4 < 2 then x+2 else x-2
def mate (h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | 1, x => one h x
  | _+2, x => two h x

theorem oneCases (h x : Nat) :
    (x<h ∧ one h x=x) ∨
    (h≤x ∧ x%2=h%2 ∧ one h x=x+1) ∨
    (h≤x ∧ x%2≠h%2 ∧ one h x=x-1) := by
  by_cases a : x<h
  · exact Or.inl ⟨a, by simp [one,a]⟩
  · by_cases b : x%2=h%2 <;> simp [one,a,b, Nat.le_of_not_gt a]

theorem twoCases (h x : Nat) :
    (x<base h ∧ two h x=one h x) ∨
    (base h≤x ∧ (x+h%2)%4<2 ∧ two h x=x+2) ∨
    (base h≤x ∧ 2≤(x+h%2)%4 ∧ two h x=x-2) := by
  by_cases a : x<base h
  · exact Or.inl ⟨a,by simp [two, a]⟩
  · by_cases b : (x+h%2)%4<2 <;> simp [two,a,b, Nat.le_of_not_gt a] <;> omega

macro "ones" h:ident u:ident : tactic => `(tactic|
  rcases oneCases $h $u with ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩)
macro "twos" h:ident u:ident : tactic => `(tactic|
  rcases twoCases $h $u with ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩)

theorem sym1 (h x z : Nat) (e : one h x=z) : one h z=x := by
  ones h x <;> ones h z <;> omega
theorem sym2 (h x z : Nat) (e : two h x=z) : two h z=x := by
  twos h x <;> twos h z <;> simp only [base] at * <;> first | omega | skip
  all_goals ones h x <;> ones h z <;> omega

theorem reach1 (h x z : Nat) :
    one h x=z ∨ one h x<z ∨ one h z<x ∨ x=z := by
  ones h x <;> ones h z <;> omega

theorem reach2 (h x z : Nat) :
    two h x=z ∨ two h x<z ∨ two h z<x ∨ x=z ∨ one h x=z := by
  twos h x <;> twos h z <;> simp only [base] at * <;> first | omega | skip
  all_goals ones h x <;> ones h z <;> omega

theorem shrink1 (h x z : Nat) (hs : x+z<2*h) : one h x=z ↔ x=z := by
  ones h x <;> omega

theorem shrink2 (h x z : Nat) (hs : x+z<4*h) : two h x=z ↔ one h x=z := by
  twos h x <;> ones h x <;> simp only [base] at * <;> omega

theorem vert1 (h x z : Nat) (hs : 2*h≤x+z) (e : one h x=z) : x≠z := by
  ones h x <;> omega

theorem vert2 (h x z : Nat) (hs : 4*h≤x+z) (e : two h x=z) :
    x≠z ∧ one h x≠z := by
  twos h x <;> ones h x <;> simp only [base] at * <;> omega

def height (h x z : Nat) : Nat := (x+z)/(2*h)
def cap (h y x z : Nat) : Nat := min y (height h x z)

theorem height1 (h x z : Nat) (hp : 0<h) :
    1≤height h x z ↔ 2*h≤x+z := by
  unfold height
  simpa using (Nat.le_div_iff_mul_le (k:=2*h) (x:=1) (y:=x+z) (by omega))

theorem height2 (h x z : Nat) (hp : 0<h) :
    2≤height h x z ↔ 4*h≤x+z := by
  unfold height
  have w := Nat.le_div_iff_mul_le (k:=2*h) (x:=2) (y:=x+z) (by omega)
  omega

theorem capped (h y x z : Nat) (hp : 0<h) (hy : y≤2) :
    mate h (cap h y x z) x=z ↔ mate h y x=z := by
  by_cases good : y≤height h x z
  · simp [cap, Nat.min_eq_left good]
  · have c1 := height1 h x z hp
    have c2 := height2 h x z hp
    have w : (y=1 ∧ height h x z=0) ∨ (y=2 ∧ height h x z=0) ∨
             (y=2 ∧ height h x z=1) := by omega
    rcases w with ⟨rfl,hw⟩ | ⟨rfl,hw⟩ | ⟨rfl,hw⟩
    · simpa [cap,hw,mate] using (shrink1 h x z (by omega)).symm
    · simpa [cap,hw,mate] using
        (shrink1 h x z (by omega)).symm.trans (shrink2 h x z (by omega)).symm
    · simpa [cap,hw,mate] using (shrink2 h x z (by omega)).symm

theorem flip (h y x z : Nat) (hy : y≤2) (e : mate h y x=z) : mate h y z=x := by
  have q : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases q with rfl | rfl | rfl
  · exact e.symm
  · exact sym1 h x z e
  · exact sym2 h x z e

theorem downDistinct (h y v x z : Nat) (hp : 0<h) (hy : y≤2) (hv : v<y)
    (ok : y≤height h x z) (e : mate h y x=z) : mate h v x≠z := by
  have c1 := height1 h x z hp
  have c2 := height2 h x z hp
  have w : (y=1 ∧ v=0) ∨ (y=2 ∧ v=0) ∨ (y=2 ∧ v=1) := by omega
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact vert1 h x z (by omega) e
  · exact (vert2 h x z (by omega) e).1
  · exact (vert2 h x z (by omega) e).2

theorem progress (h y x z : Nat) (hy : y≤2) (e : mate h y x≠z) :
    mate h y x<z ∨ mate h y z<x ∨ ∃ v, v<y ∧ mate h v x=z := by
  have q : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases q with rfl | rfl | rfl
  · simp only [mate] at *
    omega
  · rcases reach1 h x z with t | t | t | t
    · exact (e t).elim
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr ⟨0,by decide,t⟩)
  · rcases reach2 h x z with t | t | t | t | t
    · exact (e t).elim
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr ⟨0,by decide,t⟩)
    · exact Or.inr (Or.inr ⟨1,by decide,t⟩)

structure Pos where
  x : Nat
  y : Nat
  z : Nat

inductive Move (h : Nat) : Pos → Pos → Prop where
  | down  (x y z v : Nat) (hv : v<y) :
      Move h ⟨x,y,z⟩ ⟨x,v,z⟩
  | left  (x y z u : Nat) (hu : u<x) :
      Move h ⟨x,y,z⟩ ⟨u,cap h y u z,z⟩
  | right (x y z w : Nat) (hw : w<z) :
      Move h ⟨x,y,z⟩ ⟨x,cap h y x w,w⟩

def rank (p : Pos) := p.x+p.y+p.z
def adm (h : Nat) (p : Pos) := p.y≤height h p.x p.z
def marked (h : Nat) (p : Pos) := mate h p.y p.x=p.z

theorem descends {h p q} (m : Move h p q) : rank q < rank p := by
  cases m with
  | down _ _ _ _ _ => simp only [rank]; omega
  | left x y z u hu =>
    have a := Nat.min_le_left y (height h u z)
    simp only [rank,cap]
    omega
  | right x y z w hw =>
    have a := Nat.min_le_left y (height h x w)
    simp only [rank,cap]
    omega

def loses (h : Nat) (p : Pos) : Prop :=
  ∀ (q : Pos) (_m : Move h p q), ¬loses h q
termination_by rank p
decreasing_by exact descends _m

theorem stays {h p q} (m : Move h p q) (ok : adm h p) (hy : p.y≤2) :
    adm h q ∧ q.y≤2 := by
  cases m with
  | down x y z v hv =>
    simp only [adm] at *
    omega
  | left x y z u hu =>
    exact ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_left _ _) hy⟩
  | right x y z w hw =>
    exact ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_left _ _) hy⟩

theorem independent {h p q} (hp : 0<h) (ok : adm h p) (hy : p.y≤2)
    (m : Move h p q) (e : marked h p) : ¬marked h q := by
  cases m with
  | down x y z v hv => exact downDistinct h y v x z hp hy hv ok e
  | left x y z u hu =>
    intro b
    have p1 := flip h y x z hy e
    have p2 := flip h y u z hy ((capped h y u z hp hy).mp b)
    omega
  | right x y z w hw =>
    intro b
    have p2 := (capped h y x w hp hy).mp b
    change mate h y x=z at e
    omega

theorem hasMarked {h p} (hp : 0<h) (hy : p.y≤2) (e : ¬marked h p) :
    ∃ q, Move h p q ∧ marked h q := by
  obtain ⟨x,y,z⟩ := p
  rcases progress h y x z hy e with a | a | ⟨v,hv,a⟩
  · let w := mate h y x
    exact ⟨_, Move.right x y z w a, (capped h y x w hp hy).mpr rfl⟩
  · let u := mate h y z
    exact ⟨_, Move.left x y z u a, (capped h y u z hp hy).mpr (flip h y z u hy rfl)⟩
  · exact ⟨_, Move.down x y z v hv, a⟩

theorem outcome (h : Nat) (hp : 0<h) (p : Pos) (ok : adm h p) (hy : p.y≤2) :
    loses h p ↔ marked h p := by
  constructor
  · intro l
    apply Classical.byContradiction
    intro e
    obtain ⟨q,m,b⟩ := hasMarked hp hy e
    have safe := stays m ok hy
    rw [loses] at l
    exact l q m ((outcome h hp q safe.1 safe.2).mpr b)
  · intro e
    rw [loses]
    intro q m l
    have safe := stays m ok hy
    exact independent hp ok hy m e ((outcome h hp q safe.1 safe.2).mp l)
termination_by rank p
decreasing_by all_goals exact descends m

def forward (h x z : Nat) : Prop :=
  base h≤x ∧ (x+h%2)%4<2 ∧ z=x+2

theorem oriented (h x z : Nat) (hs : 4*h≤x+z) :
    two h x=z ↔ forward h x z ∨ forward h z x := by
  twos h x <;> ones h x <;> simp only [forward,base] at * <;> omega

theorem classified (h x z : Nat) (hp : 0<h) (ok : 4*h≤x+z) :
    loses h ⟨x,2,z⟩ ↔ forward h x z ∨ forward h z x :=
  (outcome h hp ⟨x,2,z⟩ ((height2 h x z hp).mpr ok) (Nat.le_refl 2)).trans
  (oriented h x z ok)

def line (k x z bk bx : Nat) : Prop :=
  ∃ i j : Nat, k=bk+4*i ∧ x=bx+4*i+4*j ∧ z=(bx+2)+4*i+4*j

def rows (k x z : Nat) : Prop :=
  line k x z 2 3 ∨ line k x z 2 4 ∨ line k x z 4 4 ∨ line k x z 4 5

theorem rowEq (h x z : Nat) (hp : 0<h) : forward h x z ↔ rows (2*h) x z := by
  constructor
  · rintro ⟨a,b,c⟩
    simp only [base] at a
    let j := (x-(2*h+h%2))/4
    have br : x=2*h+h%2+4*j ∨ x=2*h+h%2+4*j+1 := by
      dsimp [j]
      by_cases hh : h%2=1 <;> omega
    by_cases d : h%2=1
    · rcases br with p | p
      · exact Or.inl ⟨h/2,j,by omega,by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨h/2,j,by omega,by omega,by omega⟩)
    · rcases br with p | p
      · exact Or.inr (Or.inr (Or.inl ⟨h/2-1,j,by omega,by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h/2-1,j,by omega,by omega,by omega⟩))
  · intro row
    rcases row with ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ <;>
      simp only [forward,base] <;> omega

theorem rowDomain (k x z : Nat) (w : rows k x z) : 2≤k ∧ k%2=0 ∧ 2*k≤x+z := by
  rcases w with ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ | ⟨i,j,a,b,c⟩ <;> omega

def MemS (k x z : Nat) := 2≤k ∧ k%2=0 ∧ 2*k≤x+z ∧ loses (k/2) ⟨x,2,z⟩

theorem semilinear932 (k x z : Nat) : MemS k x z ↔ rows k x z ∨ rows k z x := by
  have eqv (a : 2≤k) (b : k%2=0) (c : 2*k≤x+z) :
      loses (k/2) ⟨x,2,z⟩ ↔ rows k x z ∨ rows k z x := by
    have hp : 0<k/2 := by omega
    have same : 2*(k/2)=k := by omega
    have r1 := rowEq (k/2) x z hp
    have r2 := rowEq (k/2) z x hp
    rw [same] at r1 r2
    exact (classified (k/2) x z hp (by omega)).trans (or_congr r1 r2)
  constructor
  · rintro ⟨a,b,c,l⟩
    exact (eqv a b c).mp l
  · intro row
    have dom : 2≤k ∧ k%2=0 ∧ 2*k≤x+z := by
      rcases row with w | w
      · exact rowDomain k x z w
      · have t := rowDomain k z x w
        omega
    exact ⟨dom.1,dom.2.1,dom.2.2,(eqv dom.1 dom.2.1 dom.2.2).mpr row⟩

#print axioms semilinear932
end Chocolate

