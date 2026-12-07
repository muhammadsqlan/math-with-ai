import Std.Tactic

def F (p q : Int) : Int :=
  (-4*p*p+48*p-48)*q*q+(44*p*p-88*p+48)*q-(5*p-4)^2

def K (d a p r u v : Int) : Int :=
  let b := d^2+p^2-r^2
  let c := u^2-p^2-v^2+r^2
  let h := u^2-p^2-a^2
  4*d^2*p^2*a^2+b*c*h-d^2*h^2-p^2*c^2-a^2*b^2

def H (a i s p q : Int) := K (p+q+i-s) a p (q+i) (p+i) q

macro "cert " x:term " via " y:term : tactic => `(tactic| (
  have he : $x = $y := by simp only [F, H, K]; grind only
  have hn : 0 ≤ $x := by
    rw [he]
    repeat' first | omega | apply Int.add_nonneg | apply Int.mul_nonneg
  omega))

theorem twoDet (p q : Int) : K (p+q-1) 2 p q p (q+1) = F p q := by
  simp only [K, F]; grind only

theorem two (p q : Int) (hp : 2 ≤ p) (hq : 1 ≤ q) (hs : 1112 ≤ p+q) :
    0 < F p q ↔ p ≤ 10 ∨ q ≤ 10 := by
  by_cases h : p ≤ 10
  · cert (F p q-1) via (31*q*q+(q-5*p+4)*(q+5*p-4)+
        4*(p-2)*(10-p)*q*q+44*(p-1)*(p-1)*q+(4*q-1))
  by_cases k : q ≤ 10
  · cert (F p q-1) via (14*p*p+4*(q-1)*(10-q)*p*p+8*(q-1)*(6*q-5)*p+
        (p-7*q)*(p+7*q)+q*q+(48*q-17))
  by_cases h11 : p = 11
  · subst p; cert (-(F 11 q)) via (4*q*(q-1101)+2601)
  by_cases h132 : 132 ≤ q
  · cert (-(3*F p q)) via ((p-12)*(11*p-12)*q*q+p*p*q*(q-132)+
        (264*p-144)*q+3*(5*p-4)*(5*p-4))
  · cert (-(5*F p q)) via (((q-11)*(19*q-11)+4)*p*p+q*q*p*(p-240)+
        (440*q-200)*p+5*(48*q*(q-1)+16))

theorem symmetricRows (p q : Int) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    (2 ≤ p → 0 < H 1 0 2 p q) ∧ (0 < H 3 0 1 p q ↔ 2 ≤ p) ∧
    (0 < H 3 1 1 p q ↔ 2 ≤ p) ∧ 0 < H 3 2 1 p q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    cert (H 1 0 2 p q-1) via ((16*(p+q)-16)*(p-2)*(q-2)+
        (p+q-4)*(15*(p+q-2)+30)+43)
  · by_cases h : 2 ≤ p
    · cert (H 3 0 1 p q-1) via (9*(8*(p+q)-4)*(p-2)*(q-2)+
          27*(p+q-6)*(p+q)+53)
    · have : p = 1 := by omega
      subst p; cert (-(H 3 0 1 1 q)) via (9*(5*q*q+1))
  · by_cases h : 2 ≤ p
    · cert (H 3 1 1 p q-1) via ((64*(p+q)+32)*(p-2)*(q-2)+
          (p+q-4)*(60*(p+q-2)+180)+118)
    · have : p = 1 := by omega
      subst p; cert (-(H 3 1 1 1 q)) via ((2*q+7)*(2*q+7))
  · cert (H 3 2 1 p q-1) via ((40*(p+q)+60)*(p-1)*(q-1)+
        (p+q-2)*(19*(p+q-1)+59)+33)

theorem total (d : Nat) (hd : 1111 ≤ d) :
    d/2+19+((d+1)/2-1)+(d/2-1)+(d-1)/2-1 = 2*d+15 := by omega

example : F 11 1100 = 1799 := by decide
