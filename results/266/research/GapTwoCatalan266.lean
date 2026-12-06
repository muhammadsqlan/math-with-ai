import Init

namespace RationalCatalan266

abbrev Profile := Int → Int

/-- Coefficients of the Gaussian polynomial of an h by w rectangle.
    Exponents run through the integers, with zero padding. -/
def rect : Nat → Nat → Int → Int
  | 0, _, k => if k = 0 then 1 else 0
  | _ + 1, 0, k => if k = 0 then 1 else 0
  | h + 1, w + 1, k =>
      rect (h + 1) w k + rect h (w + 1) (k - ((w + 1 : Nat) : Int))
termination_by h w _ => h + w

def bounded (p : Profile) : Prop :=
  (∃ lo : Int, ∀ k < lo, p k = 0) ∧ (∃ hi : Int, ∀ k > hi, p k = 0)

/-- Finite coefficient identity for (1 - X^a) h = (1 - X) g.
    For a > 0 this specifies h uniquely, equivalently [a]_X h = g. -/
def quotient (a : Nat) (g h : Profile) : Prop :=
  bounded h ∧ ∀ k, h k - h (k - (a : Int)) = g k - g (k - 1)

/-- Classical Gaussian symmetry and unimodality, in first-difference form. -/
def gaussianShape : Prop :=
  ∀ (m w : Nat) (j : Int),
    (2 * j ≤ (m : Int) * (w : Int) → rect m w (j - 1) ≤ rect m w j) ∧
    ((m : Int) * (w : Int) < 2 * j → rect m w j ≤ rect m w (j - 1))

/-- Classical integral polynomiality at coprime endpoints. -/
def endpointPolynomiality : Prop :=
  ∀ (a r : Nat), 0 < a → 0 < r → Nat.gcd a r = 1 →
    ∃ p : Profile, quotient a (rect (a - 1) r) p

def gapTwoStatement : Prop :=
  ∀ (a b : Nat), 0 < a → 0 < b → Nat.gcd a b = 1 → Nat.gcd a (b + 2) = 1 →
    ∃ small large : Profile,
      quotient a (rect (a - 1) b) small ∧
      quotient a (rect (a - 1) (b + 2)) large ∧
      ∀ k, small k ≤ large k

private theorem fromLeft (s lo center : Int) (p : Profile) (hs : 0 < s)
    (zeroBelow : ∀ j < lo, p j = 0)
    (rise : ∀ j, 2 * j ≤ center → p (j - s) ≤ p j)
    (k : Int) (hk : 2 * k ≤ center) : 0 ≤ p k := by
  by_cases h : k < lo
  · rw [zeroBelow k h]
    exact Int.le_refl 0
  · have prev := fromLeft s lo center p hs zeroBelow rise (k - s) (by omega)
    exact Int.le_trans prev (rise k hk)
termination_by (k - lo + 1).toNat
decreasing_by omega

private theorem fromRight (s hi center : Int) (p : Profile) (hs : 0 < s)
    (zeroAbove : ∀ j > hi, p j = 0)
    (fall : ∀ j, center < 2 * j → p (j + s) ≤ p j)
    (k : Int) (hk : center < 2 * k) : 0 ≤ p k := by
  by_cases h : hi < k
  · rw [zeroAbove k h]
    exact Int.le_refl 0
  · have next := fromRight s hi center p hs zeroAbove fall (k + s) (by omega)
    exact Int.le_trans next (fall k hk)
termination_by (hi - k + 1).toNat
decreasing_by omega

/-- The two thresholds for first differences may be one denominator step apart.
    The center parameter is doubled to avoid half-integral indices. -/
theorem quotientNonneg {a : Nat} (ha : 0 < a) {f h : Profile} (q : quotient a f h)
    (center : Int)
    (up : ∀ j, 2 * j ≤ center → f (j - 1) ≤ f j)
    (down : ∀ j, center + 2 * (a : Int) < 2 * j → f j ≤ f (j - 1)) :
    ∀ k, 0 ≤ h k := by
  obtain ⟨⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩, step⟩ := q
  intro k
  by_cases hk : 2 * k ≤ center
  · apply fromLeft (a : Int) lo center h (by omega) hlo _ k hk
    intro j hj
    have h1 := up j hj
    have h2 := step j
    omega
  · apply fromRight (a : Int) hi center h (by omega) hhi _ k (by omega)
    intro j hj
    have h1 := down (j + (a : Int)) (by omega)
    have h2 := step (j + (a : Int))
    rw [show j + (a : Int) - (a : Int) = j by omega] at h2
    omega

def shifted (m w : Nat) : Profile := fun k => rect m w (k - (w : Int))

private theorem shiftedShape (shape : gaussianShape) (m w : Nat) (j : Int) :
    (2 * j ≤ ((m : Int) + 2) * (w : Int) →
      shifted m w (j - 1) ≤ shifted m w j) ∧
    (((m : Int) + 2) * (w : Int) < 2 * j →
      shifted m w j ≤ shifted m w (j - 1)) := by
  obtain ⟨up, down⟩ := shape m w (j - (w : Int))
  rw [show (j - (w : Int)) - 1 = (j - 1) - (w : Int) by omega] at up down
  simp only [shifted, Int.add_mul]
  exact ⟨fun h => up (by omega), fun h => down (by omega)⟩

private theorem twoPascal (m b : Nat) (k : Int) :
    rect (m + 1) (b + 2) k - rect (m + 1) b k =
    shifted m (b + 1) k + shifted m (b + 2) k := by
  simp only [rect, shifted, show b + 1 + 1 = b + 2 by omega]
  omega

private theorem differenceBounded {u v : Profile} (hu : bounded u) (hv : bounded v) :
    bounded (fun k => v k - u k) := by
  obtain ⟨⟨uLo, uBelow⟩, ⟨uHi, uAbove⟩⟩ := hu
  obtain ⟨⟨vLo, vBelow⟩, ⟨vHi, vAbove⟩⟩ := hv
  constructor
  · refine ⟨min uLo vLo, ?_⟩
    intro k hk
    change v k - u k = 0
    simp only [uBelow k (by omega), vBelow k (by omega), Int.sub_self]
  · refine ⟨max uHi vHi, ?_⟩
    intro k hk
    change v k - u k = 0
    simp only [uAbove k (by omega), vAbove k (by omega), Int.sub_self]

private theorem compareEndpoints (shape : gaussianShape) (m b : Nat) {u v : Profile}
    (small : quotient (m + 2) (rect (m + 1) b) u)
    (large : quotient (m + 2) (rect (m + 1) (b + 2)) v) :
    ∀ k, u k ≤ v k := by
  let a : Int := (m : Int) + 2
  let center : Int := a * ((b : Int) + 1)
  let f : Profile := fun k => shifted m (b + 1) k + shifted m (b + 2) k
  let h : Profile := fun k => v k - u k
  have q : quotient (m + 2) f h := by
    refine ⟨differenceBounded small.1 large.1, ?_⟩
    intro j
    have h1 := small.2 j
    have h2 := large.2 j
    have h3 := twoPascal m b j
    have h4 := twoPascal m b (j - 1)
    dsimp only [h, f]
    omega
  have centers : a * ((b : Int) + 2) = center + a := by
    dsimp [center]
    rw [show (b : Int) + 2 = ((b : Int) + 1) + 1 by omega, Int.mul_add, Int.mul_one]
  have stepPos : 0 < a := by
    dsimp [a]
    omega
  have up : ∀ j, 2 * j ≤ center → f (j - 1) ≤ f j := by
    intro j hj
    obtain ⟨u1, _⟩ := shiftedShape shape m (b + 1) j
    obtain ⟨u2, _⟩ := shiftedShape shape m (b + 2) j
    have p := u1 (by simpa [center, a] using hj)
    have p2 : 2 * j ≤ a * ((b : Int) + 2) := by omega
    have r := u2 (by simpa [a] using p2)
    exact Int.add_le_add p r
  have down : ∀ j, center + 2 * ((m + 2 : Nat) : Int) < 2 * j → f j ≤ f (j - 1) := by
    intro j hj
    obtain ⟨_, d1⟩ := shiftedShape shape m (b + 1) j
    obtain ⟨_, d2⟩ := shiftedShape shape m (b + 2) j
    change center + 2 * a < 2 * j at hj
    have p1 : center < 2 * j := by omega
    have p2 : a * ((b : Int) + 2) < 2 * j := by omega
    have u1 := d1 (by simpa [center, a] using p1)
    have u2 := d2 (by simpa [a] using p2)
    exact Int.add_le_add u1 u2
  intro k
  have pos := quotientNonneg (by omega) q center up down k
  dsimp [h] at pos
  omega

/-- The exact registered result, reduced to the two classical inputs above. -/
theorem gapTwo (shape : gaussianShape) (existsQ : endpointPolynomiality) : gapTwoStatement := by
  intro a b ha hb coprimeLo coprimeHi
  cases a with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨p, hp⟩ := existsQ 1 b (by decide) hb coprimeLo
      refine ⟨p, p, hp, ?_, fun k => Int.le_refl (p k)⟩
      have hz : rect 0 (b + 2) = rect 0 b := by
        funext j
        simp only [rect]
      change quotient 1 (rect 0 (b + 2)) p
      rw [hz]
      exact hp
    | succ m =>
      obtain ⟨u, hu⟩ := existsQ (m + 2) b ha hb coprimeLo
      obtain ⟨v, hv⟩ := existsQ (m + 2) (b + 2) ha (by omega) coprimeHi
      exact ⟨u, v, hu, hv, compareEndpoints shape m b hu hv⟩

end RationalCatalan266

#print axioms RationalCatalan266.gapTwo
