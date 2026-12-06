import Lean
import Std.Tactic.BVDecide

namespace Claim1486

def potData : Nat := 50850136742416010355621488934282394809377279013208063296573840170911329119861794544999337257880557424245391172699257116399417316531010929496692257039609102383370535919219534109877638506941502644257576155911254910576063465440674521891976219997584934556984943575066396569024697994473012409652985225579122001382118904397526435154760201738150289880369679954321836998418080236527267202204974797209270491794942598515442860545269234835644811968980804303535401934658523726176728961003775475074645113014006304000837354312454636610880165958847826453807833791537766320160559115288122881734658771886684102513050109604950823746650190514938457335104097576489108620839732970168870415057972379847948297074190094908681216886728435357802685895672031144665299614484143451632625728156410896721842208560842317064015342979356593385258297563274861116375805328588748750107784048627341684212157666449488
def potential (u : Nat) : Int := (((potData >>> (4*u)) % 16 : Nat) : Int) - 12
def dest (u x : Nat) := 3 * (u % 243) + x
def digit (u i : Nat) := u / (3 ^ i) % 3
def permits (u x : Nat) : Bool :=
  digit u 2 != 0 || digit u 5 + digit u 3 + digit u 1 + x == 2

def checkedArc (u x : Nat) : Bool :=
  !(permits u x) ||
  decide (potential (dest u x) ≤ potential u + (5 * (x : Int) - 2))

theorem finiteChecks : ((List.range 729).all (fun u =>
    (List.range 3).all (checkedArc u))) = true := by
  decide +kernel

theorem arcPotential {u x : Nat} (hu : u < 729) (hx : x < 3)
    (h : permits u x = true) :
    potential (dest u x) ≤ potential u + (5 * (x : Int) - 2) := by
  have h1 := List.all_eq_true.mp finiteChecks u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 x (List.mem_range.mpr hx)
  simpa [checkedArc, h] using h2

inductive Walk : Nat → List Nat → Nat → Prop
  | nil (u) : Walk u [] u
  | cons {u x rest v} :
      u < 729 → x < 3 → permits u x = true →
      Walk (dest u x) rest v → Walk u (x :: rest) v

def mass : List Nat → Int := List.foldr (fun n w => (n : Int) + w) 0

theorem potentialTelescopes {u w v} (p : Walk u w v) :
    potential v ≤ potential u + 5 * mass w - 2 * (w.length : Int) := by
  induction p with
  | nil =>
      simp [mass]
  | @cons u x rest v hu hx hp _ ih =>
      have ha := arcPotential hu hx hp
      simp only [mass, List.foldr_cons, List.length_cons]
      change potential v ≤ potential u + 5 * ((x : Int) + mass rest) - 2 * ((rest.length + 1 : Nat) : Int)
      omega

theorem closedWalkLower {u w} (p : Walk u w u) :
    2 * (w.length : Int) ≤ 5 * mass w := by
  have h := potentialTelescopes p
  omega

#print axioms finiteChecks
#print axioms arcPotential
#print axioms closedWalkLower


theorem Walk.append {u v z a b} (p : Walk u a v) (q : Walk v b z) :
    Walk u (a ++ b) z := by
  induction p with
  | nil => simpa using q
  | cons hu hx hp _ ih => exact Walk.cons hu hx hp (ih q)

theorem mass_append (a b : List Nat) :
    mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons x xs ih =>
      change (x : Int) + mass (xs ++ b) = ((x : Int) + mass xs) + mass b
      rw [ih, Int.add_assoc]

def longBlock : List Nat := [0,0,0,2,1,0,0,0,1,0,0,0,1,2,0,0,0,0,1,0,1,0]
def shortBlock : List Nat := [0,1,0,1,0]
def start : Nat := 30

theorem longWalk : Walk start longBlock start := by
  unfold longBlock
  repeat (first | apply Walk.nil | apply Walk.cons | decide)

theorem shortWalk : Walk start shortBlock start := by
  unfold shortBlock
  repeat (first | apply Walk.nil | apply Walk.cons | decide)

def extension : Nat → List Nat
  | 0 => []
  | k+1 => shortBlock ++ extension k

theorem extCertificate (k : Nat) :
    Walk start (extension k) start ∧ (extension k).length = 5 * k ∧
      mass (extension k) = (2 : Int) * (k : Int) := by
  induction k with
  | zero => exact ⟨Walk.nil _, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨w, len, wt⟩
    refine ⟨shortWalk.append w, ?_, ?_⟩
    · simp only [extension, List.length_append, len]
      change 5 + 5*k = 5*(k+1)
      omega
    · simp only [extension, mass_append, wt]
      change 2 + ((2 : Int) * (k : Int)) = 2 * ((k+1 : Nat) : Int)
      omega

theorem closedWalkUpper (k : Nat) :
    ∃ a, Walk start a start ∧ a.length = 22 + 5 * k ∧ mass a = 9 + 2 * (k : Int) := by
  obtain ⟨h,l,w⟩ := extCertificate k
  exact ⟨longBlock ++ extension k, longWalk.append h, by rw [List.length_append, l]; rfl,
    by rw [mass_append, w]; rfl⟩

#print axioms closedWalkUpper


def encode (a b c d e g : Nat) := 243*a+81*b+27*c+9*d+3*e+g

def centerPotential (a b c d e g : Nat) : Int :=
  potential (encode a b c d e g) - 5 * ((d : Int) + (e : Int) + (g : Int))

theorem stepBound {a b c d e g x : Nat}
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (he : e < 3) (hg : g < 3)
    (hx : x < 3) (h : d = 0 → a + c + e + x = 2) :
    centerPotential b c d e g x ≤ centerPotential a b c d e g + 5 * (d : Int) - 2 := by
  have uLt : encode a b c d e g < 729 := by unfold encode; omega
  have shift : dest (encode a b c d e g) x = encode b c d e g x := by unfold dest encode; omega
  have d5 : digit (encode a b c d e g) 5 = a := by unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/243%3 = a; omega
  have d3 : digit (encode a b c d e g) 3 = c := by unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/27%3 = c; omega
  have d2 : digit (encode a b c d e g) 2 = d := by unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/9%3 = d; omega
  have d1 : digit (encode a b c d e g) 1 = e := by unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/3%3 = e; omega
  have hp : permits (encode a b c d e g) x = true := by
    unfold permits
    rw [d5,d3,d2,d1]
    by_cases hzero : d = 0
    · simp [hzero, h hzero]
    · simp [hzero]
  have B := arcPotential uLt hx hp
  rw [shift] at B
  unfold centerPotential
  omega

def isDom (f : Int → Nat) : Prop :=
  ∀ i, f i = 0 → f (i-3) + f (i-1) + f (i+1) + f (i+3) = 2

def cpot (f : Int → Nat) (i : Int) := centerPotential
  (f (i-3)) (f (i-2)) (f (i-1)) (f i) (f (i+1)) (f (i+2))

theorem cpotStep {f : Int → Nat} (bounded : ∀ i, f i < 3) (dom : isDom f) (i : Int) :
    cpot f (i+1) ≤ cpot f i + 5 * (f i : Int) - 2 := by
  have h := stepBound (bounded (i-3)) (bounded (i-2)) (bounded (i-1)) (bounded i)
    (bounded (i+1)) (bounded (i+2)) (bounded (i+3)) (dom i)
  unfold cpot
  rw [show i+1-3 = i-2 by omega, show i+1-2 = i-1 by omega,
    show i+1-1 = i by omega, show i+1+1 = i+2 by omega, show i+1+2 = i+3 by omega]
  exact h

def sumPrefix (f : Int → Nat) : Nat → Int
  | 0 => 0
  | k+1 => sumPrefix f k + (f (k : Int) : Int)

theorem cpotSum {f : Int → Nat} (bounded : ∀ i, f i < 3) (dom : isDom f) (n : Nat) :
    cpot f (n : Int) ≤ cpot f 0 + 5 * sumPrefix f n - 2 * (n : Int) := by
  induction n with
  | zero => simp [sumPrefix]
  | succ k ih =>
    have h := cpotStep bounded dom (k : Int)
    have castAdd : ((k+1 : Nat) : Int) = (k : Int) + 1 := by omega
    change cpot f ((k+1 : Nat) : Int) ≤ cpot f 0 +
      5 * (sumPrefix f k + (f (k : Int) : Int)) - 2 * ((k+1 : Nat) : Int)
    rw [castAdd]
    omega

theorem periodicDominatingLower {f : Int → Nat} {n : Nat} (bounded : ∀ i, f i < 3)
    (dom : isDom f) (period : ∀ i, f (i+(n : Int)) = f i) :
    2 * (n : Int) ≤ 5 * sumPrefix f n := by
  have hs := cpotSum bounded dom n
  have hperiod (j : Int) : f ((n : Int) + j) = f j := by rw [Int.add_comm]; exact period j
  have heq : cpot f (n : Int) = cpot f 0 := by
    unfold cpot
    rw [show (n : Int)-3 = (n : Int)+(-3) by omega,
      show (n : Int)-2 = (n : Int)+(-2) by omega,
      show (n : Int)-1 = (n : Int)+(-1) by omega,
      hperiod (-3), hperiod (-2), hperiod (-1),
      show f (n : Int) = f 0 by simpa using hperiod 0,
      hperiod 1, hperiod 2]
    simp
  omega

theorem periodicResidueLower {f : Int → Nat} (k : Nat) (bounded : ∀ i, f i < 3)
    (dom : isDom f) (period : ∀ i, f (i+((5*k+2 : Nat) : Int)) = f i) :
    2 * (k : Int) + 1 ≤ sumPrefix f (5*k+2) := by
  have h := periodicDominatingLower bounded dom period
  omega

#print axioms periodicResidueLower

theorem Walk.tail {u x rest v} (p : Walk u (x::rest) v) :
    Walk (dest u x) rest v := by cases p; assumption

theorem Walk.xlt {u x rest v} (p : Walk u (x::rest) v) : x < 3 := by cases p; assumption

theorem Walk.xpermit {u x rest v} (p : Walk u (x::rest) v) :
    permits u x = true := by cases p; assumption

theorem Walk.split {a b u v} (p : Walk u (a++b) v) :
    ∃ m, Walk u a m ∧ Walk m b v := by
  induction a generalizing u with
  | nil => exact ⟨u, Walk.nil u, p⟩
  | cons x rest ih =>
    change Walk u (x :: (rest ++ b)) v at p
    obtain ⟨m, h1, h2⟩ := ih p.tail
    have uLt : u < 729 := by cases p; assumption
    exact ⟨m, Walk.cons uLt p.xlt p.xpermit h1, h2⟩

theorem Walk.drop {w u v} (p : Walk u w v) (n : Nat) :
    ∃ m, Walk m (w.drop n) v := by
  have p' : Walk u (w.take n ++ w.drop n) v := by simpa using p
  obtain ⟨m, _, h⟩ := p'.split
  exact ⟨m,h⟩

theorem Walk.rotate {u w} (p : Walk u w u) (n : Nat) :
    ∃ m, Walk m (w.drop n ++ w.take n) m := by
  have p' : Walk u (w.take n ++ w.drop n) u := by simpa using p
  obtain ⟨m, h1, h2⟩ := p'.split
  exact ⟨m,h2.append h1⟩

theorem Walk.seven {u v a b c d e g x rest} (p : Walk u (a::b::c::d::e::g::x::rest) v)
    (hd0 : d = 0) : a+c+e+x=2 := by
  have p1 := p.tail
  have p2 := p1.tail
  have p3 := p2.tail
  have p4 := p3.tail
  have p5 := p4.tail
  have p6 := p5.tail
  have h  := p6.xpermit
  have ha := p.xlt
  have hb := p1.xlt
  have hc := p2.xlt
  have hd := p3.xlt
  have he := p4.xlt
  have hg := p5.xlt
  have hx := p6.xlt
  have hstate :
      dest (dest (dest (dest (dest (dest u a) b) c) d) e) g = encode a b c d e g := by
    unfold dest encode
    omega
  rw [hstate] at h
  unfold permits at h
  have d5 : digit (encode a b c d e g) 5 = a := by
    unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/243%3 = a; omega
  have d3 : digit (encode a b c d e g) 3 = c := by
    unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/27%3 = c; omega
  have d2 : digit (encode a b c d e g) 2 = d := by
    unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/9%3 = d; omega
  have d1 : digit (encode a b c d e g) 1 = e := by
    unfold digit encode; change (243*a+81*b+27*c+9*d+3*e+g)/3%3 = e; omega
  rw [d5, d3, d2, d1] at h
  simpa [hd0] using h

theorem Walk.localSeven {u v w} (p : Walk u w v) (hw : 7 ≤ w.length)
    (hd0 : w[3] = 0) : w[0] + w[2] + w[4] + w[6] = 2 := by
  rcases w with _|⟨a,w⟩
  · simp at hw
  rcases w with _|⟨b,w⟩
  · simp at hw
  rcases w with _|⟨c,w⟩
  · simp at hw
  rcases w with _|⟨d,w⟩
  · simp at hw
  rcases w with _|⟨e,w⟩
  · simp at hw
  rcases w with _|⟨g,w⟩
  · simp at hw
  rcases w with _|⟨x,w⟩
  · simp at hw
  exact p.seven hd0
def wordLabel (w : List Nat) (i : Int) := w[(i % (w.length : Int)).toNat]!

theorem wordPeriod (w : List Nat) (i : Int) :
    wordLabel w (i + (w.length : Int)) = wordLabel w i := by
  unfold wordLabel
  rw [Int.add_emod]
  simp

theorem lengthRotate (w : List Nat) (k : Nat) :
    (w.drop k ++ w.take k).length = w.length := by
  simp [List.length_take]
  omega

theorem wordLabelRotate (w : List Nat) {j : Nat} (hj : j < w.length) (i : Int) :
    wordLabel w (i + (j : Int)) =
      (w.drop ((i % (w.length : Int)).toNat) ++ w.take ((i % (w.length : Int)).toNat))[j]'(by rwa [lengthRotate]) := by
  let n := w.length
  let k := (i % (n : Int)).toNat
  have npos : 0 < (n : Int) := by dsimp [n]; omega
  have hkI := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
  have hknI := Int.emod_lt_of_pos i npos
  have hk : k < n := by dsimp [k]; omega
  have hK : (k : Int) = i % (n : Int) := Int.toNat_of_nonneg hkI
  change w[((i + (j : Int)) % (n : Int)).toNat]! = (w.drop k ++ w.take k)[j]'(by rwa [lengthRotate])
  have J : (j : Int) % (n : Int) = (j : Int) := Int.emod_eq_of_lt (by omega) (by dsimp [n]; omega)
  rw [Int.add_emod, J, ← hK]
  by_cases h : k+j < n
  · have hsum : ((k : Int) + (j : Int)) % (n : Int) = ((k+j : Nat) : Int) := by
      rw [Int.emod_eq_of_lt] <;> omega
    have Hj : j < (w.drop k).length := by simp; dsimp [n] at h; omega
    rw [hsum, Int.toNat_natCast, getElem!_pos w (k+j) (show k+j < w.length from h),
      List.getElem_append_left Hj, List.getElem_drop]
  · have hsum : ((k : Int) + (j : Int)) % (n : Int) = ((k+j-n : Nat) : Int) := by
      have modI : (((k : Int) + (j : Int)) - (n : Int)) % (n : Int) =
          ((k : Int) + (j : Int)) % (n : Int) := by rw [Int.sub_emod]; simp
      rw [← modI, Int.emod_eq_of_lt] <;> dsimp [n] at * <;> omega
    have Hj : (w.drop k).length ≤ j := by simp; dsimp [n] at h; omega
    rw [hsum, Int.toNat_natCast, getElem!_pos w (k+j-n) (show k+j-n < w.length from by dsimp [n] at *; omega),
      List.getElem_append_right Hj, List.getElem_take]
    simp only [List.length_drop]
    congr 1
    dsimp [n] at *
    omega

theorem walkWordDom {w : List Nat} {u : Nat} (p : Walk u w u)
    (hlen : 7 ≤ w.length) : isDom (wordLabel w) := by
  intro i h0
  let k := ((i-3) % (w.length : Int)).toNat
  let r := w.drop k ++ w.take k
  have hlenr : 7 ≤ r.length := by simpa only [r,lengthRotate] using hlen
  obtain ⟨m, wr⟩ := p.rotate k
  change Walk m r m at wr
  have H (j : Nat) (hj : j < 7) : wordLabel w ((i-3) + (j : Int)) =
      r[j]'(by omega) := wordLabelRotate w (by omega) (i-3)
  have H0 := H 0 (by decide)
  have H2 := H 2 (by decide)
  have H3 := H 3 (by decide)
  have H4 := H 4 (by decide)
  have H6 := H 6 (by decide)
  rw [show i-3+(0 : Nat) = i-3 by omega] at H0
  rw [show i-3+(2 : Nat) = i-1 by omega] at H2
  rw [show i-3+(3 : Nat) = i by omega] at H3
  rw [show i-3+(4 : Nat) = i+1 by omega] at H4
  rw [show i-3+(6 : Nat) = i+3 by omega] at H6
  rw [H0,H2,H4,H6]
  apply wr.localSeven hlenr
  rwa [← H3]

theorem Walk.labelsLt {w : List Nat} {u v : Nat} (p : Walk u w v) : ∀ x ∈ w, x < 3 := by
  induction p with
  | nil => simp
  | @cons u x rest v hu hx hp _ ih =>
    intro a am
    simp only [List.mem_cons] at am
    rcases am with (rfl|hm)
    · exact hx
    · exact ih a hm

theorem wordLabelLt {w : List Nat} {u v : Nat} (p : Walk u w v)
    (hpos : 0 < w.length) (i : Int) : wordLabel w i < 3 := by
  have hm0 := Int.emod_nonneg i (show (w.length : Int) ≠ 0 by omega)
  have hmN := Int.emod_lt_of_pos i (show 0 < (w.length : Int) by omega)
  have h : (i % (w.length : Int)).toNat < w.length := by omega
  unfold wordLabel
  rw [getElem!_pos w ((i % (w.length : Int)).toNat) h]
  exact p.labelsLt _ (List.getElem_mem h)
theorem sumPrefix_wordLabel (w : List Nat) {j : Nat} (hj : j ≤ w.length) :
    sumPrefix (wordLabel w) j = mass (w.take j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hlt : j < w.length := by omega
      rw [sumPrefix, ih (by omega), List.take_succ_eq_append_getElem hlt, mass_append]
      have hm : (j : Int) % (w.length : Int) = (j : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp only [wordLabel, hm, Int.toNat_natCast, getElem!_pos w j hlt, mass, List.foldr_cons,
        List.foldr_nil, Int.add_zero]

def HasMass (n : Nat) (weight : Int) : Prop :=
  ∃ f : Int → Nat, (∀ i, f i < 3) ∧ isDom f ∧ (∀ i, f (i + (n : Int)) = f i) ∧
    sumPrefix f n = weight

theorem Walk.attains {w : List Nat} {u : Nat} (p : Walk u w u)
    (h : 7 ≤ w.length) : HasMass w.length (mass w) := by
  refine ⟨wordLabel w, wordLabelLt p (by omega), walkWordDom p h, wordPeriod w, ?_⟩
  rw [sumPrefix_wordLabel w (by omega)]
  simp

theorem residueAttainment (k : Nat) : HasMass (22+5*k) (9+2*(k : Int)) := by
  obtain ⟨a,p,len,wt⟩ := closedWalkUpper k
  have h := p.attains (by omega)
  rwa [len, wt] at h

theorem exactMain (k : Nat) :
    HasMass (22+5*k) (9+2*(k : Int)) ∧
      ∀ w, HasMass (22+5*k) w → 9+2*(k : Int) ≤ w := by
  refine ⟨residueAttainment k, ?_⟩
  rintro w ⟨f,hb,hd,hp,hw⟩
  have lower := periodicDominatingLower hb hd hp
  rw [hw] at lower
  omega

theorem attain12 : HasMass 12 6 := by
  let w := [0,0,0,1,1,0,0,1,1,0,1,1]
  have p : Walk 112 w 112 := by
    unfold w
    repeat (first | apply Walk.nil | apply Walk.cons | decide)
  exact p.attains (by decide)

theorem attain17 : HasMass 17 8 := by
  let w := [0,0,0,1,1,0,0,0,1,1,0,0,1,1,0,1,1]
  have p : Walk 112 w 112 := by
    unfold w
    repeat (first | apply Walk.nil | apply Walk.cons | decide)
  exact p.attains (by decide)

#print axioms exactMain
#print axioms attain12
#print axioms attain17
def domBool (w : List Nat) : Bool :=
  let f := wordLabel w
  (List.range w.length).all (fun j =>
    f (j : Int) != 0 || f ((j : Int)-3) + f ((j : Int)-1) +
      f ((j : Int)+1) + f ((j : Int)+3) == 2)

theorem domBool_of_dom {w : List Nat} (h : isDom (wordLabel w)) :
    domBool w = true := by
  apply List.all_eq_true.mpr
  intro j _
  by_cases hz : wordLabel w (j : Int) = 0
  · simpa [hz] using h (j : Int) hz
  · simp [hz]

def reject : Nat → Nat → List Nat → Bool
  | 0, t, r => t != 0 || !(domBool r.reverse)
  | n+1, t, r =>
      if t > 2*(n+1) then true
      else reject n t (0::r) &&
        (if t=0 then true else reject n (t-1) (1::r)) &&
        (if t<2 then true else reject n (t-2) (2::r))

theorem massRange (w : List Nat) (b : ∀ x ∈ w, x < 3) :
    0 ≤ mass w ∧ mass w ≤ 2*(w.length : Int) := by
  induction w with
  | nil => simp [mass]
  | cons x tail ih =>
    have hx := b x (by simp)
    have h := ih (fun a ha => b a (by simp [ha]))
    change 0 ≤ (x : Int)+mass tail ∧ (x : Int)+mass tail ≤ 2*((tail.length+1 : Nat) : Int)
    omega

theorem massCons (x : Nat) (w : List Nat) : mass (x::w) = (x : Int)+mass w := rfl

theorem rejectSound (w : List Nat) (b : ∀ x ∈ w, x < 3) (t : Nat) (r : List Nat)
    (hm : mass w = (t : Int)) (h : reject w.length t r = true) :
    domBool (r.reverse++w) = false := by
  induction w generalizing t r with
  | nil =>
    have t0 : t=0 := by simpa [mass,eq_comm] using hm
    simpa [t0,reject] using h
  | cons x w ih =>
    have hx := b x (by simp)
    have br : ∀ a ∈ w, a < 3 := fun a ha => b a (by simp [ha])
    have hr := massRange w br
    rw [massCons] at hm
    have ht : ¬ t > 2*(w.length+1) := by omega
    simp only [List.length_cons,reject,ht,ite_false,Bool.and_eq_true] at h
    have hval : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases hval with (rfl|rfl|rfl)
    · have := ih br t (0::r) (by omega) h.1.1
      simpa [List.reverse_cons,List.append_assoc] using this
    · have t0 : t ≠ 0 := by omega
      have hb := h.1.2
      rw [ite_eq_right t0] at hb
      have := ih br (t-1) (1::r) (by omega) hb
      simpa [List.reverse_cons,List.append_assoc] using this
    · have t0 : ¬ t < 2 := by omega
      have hb := h.2
      rw [ite_eq_right t0] at hb
      have := ih br (t-2) (2::r) (by omega) hb
      simpa [List.reverse_cons,List.append_assoc] using this

def labelWord (f : Int → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => labelWord f k ++ [f (k : Int)]

theorem labelWordLength (f : Int → Nat) (n : Nat) : (labelWord f n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [labelWord,ih]

theorem labelWordMass (f : Int → Nat) (n : Nat) : mass (labelWord f n) = sumPrefix f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change mass (labelWord f k ++ [f (k : Int)]) = _
    rw [mass_append,ih]
    simp [sumPrefix,mass]

theorem labelWordBound {f : Int → Nat} (b : ∀ i, f i < 3) (n : Nat) :
    ∀ x ∈ labelWord f n, x < 3 := by
  induction n with
  | zero => simp [labelWord]
  | succ k ih =>
    intro x h
    simp only [labelWord,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)
    · exact ih x h
    · exact b (k : Int)

theorem labelWordGet (f : Int → Nat) (n j : Nat) (h : j < n) :
    (labelWord f n)[j]'(by rwa [labelWordLength]) = f (j : Int) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : j < k
    · change (labelWord f k ++ [f (k : Int)])[j]'(by simpa [labelWordLength] using h) = _
      rw [List.getElem_append_left (by rwa [labelWordLength])]
      exact ih hk
    · have jeq : j=k := by omega
      subst j
      change (labelWord f k ++ [f (k : Int)])[k]'(by simp [labelWordLength]) = _
      rw [List.getElem_append_right (by simp [labelWordLength])]
      simp [labelWordLength]

theorem periodMulNat {f : Int → Nat} {n : Nat} (h : ∀ i, f (i + (n : Int)) = f i)
    (q : Nat) (i : Int) : f (i + (q : Int)*(n : Int)) = f i := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,h,ih]

theorem periodMul {f : Int → Nat} {n : Nat} (h : ∀ i, f (i + (n : Int)) = f i)
    (q i : Int) : f (i + q*(n : Int)) = f i := by
  cases q with
  | ofNat a => exact periodMulNat h a i
  | negSucc a =>
    have he := periodMulNat h (a+1) (i + Int.negSucc a*(n : Int))
    simp only [Int.negSucc_eq, Int.neg_mul] at *
    simp only [Int.natCast_add, Int.natCast_one] at he
    have hz : i + -(((a : Int)+1)*(n : Int)) + ((a : Int)+1)*(n : Int) = i := by omega
    rwa [hz,eq_comm] at he

theorem periodicLabelWord {f : Int → Nat} {n : Nat} (hn : 0 < n)
    (h : ∀ i, f (i + (n : Int)) = f i) : wordLabel (labelWord f n) = f := by
  funext i
  have hI0 : 0 ≤ i % (n : Int) := Int.emod_nonneg i (by omega)
  have hIN : i % (n : Int) < (n : Int) := Int.emod_lt_of_pos i (by omega)
  let j := (i % (n : Int)).toNat
  have hj : j<n := by dsimp [j]; omega
  have hK : j < (labelWord f n).length := by rwa [labelWordLength]
  have hi := Int.ediv_mul_add_emod i (n : Int)
  have hh := periodMul h (i / (n : Int)) (i % (n : Int))
  rw [Int.add_comm,hi] at hh
  unfold wordLabel
  simp only [labelWordLength]
  change (labelWord f n)[j]! = f i
  rw [getElem!_pos (labelWord f n) j hK,labelWordGet f n j hj]
  change f ((i % (n : Int)).toNat : Int) = f i
  rw [Int.toNat_of_nonneg hI0,hh]

theorem rejectNotHasMass {n t : Nat} (hn : 0 < n) (h : reject n t [] = true) :
    ¬ HasMass n (t : Int) := by
  rintro ⟨f,hb,hd,hp,hs⟩
  let w := labelWord f n
  have H : domBool w = true := by
    apply domBool_of_dom
    rw [periodicLabelWord hn hp]
    exact hd
  have hm : mass w = (t : Int) := by rw [labelWordMass,hs]
  have hlen : w.length = n := labelWordLength f n
  have h0 := rejectSound w (labelWordBound hb n) t [] hm (by rwa [hlen])
  simp only [List.reverse_nil,List.nil_append] at h0
  rw [H] at h0
  contradiction

theorem natBitBound (x : Nat) (h : x < 3) : BitVec.ofNat 6 x ≤ 2 := by
  change x % 64 ≤ 2
  omega

theorem fromBitZero (x : Nat) (h : x < 3) (hB : BitVec.ofNat 6 x = 0) : x=0 := by
  have e := congrArg BitVec.toNat hB
  change x % 64 = 0 at e
  omega

theorem onMod {f : Int → Nat} {n : Nat}
    (h : ∀ i, f (i+(n : Int)) = f i) (i : Int) : f (i % (n : Int)) = f i := by
  have hh := periodMul h (i / (n : Int)) (i % (n : Int))
  rw [Int.add_comm,Int.ediv_mul_add_emod] at hh
  exact hh.symm

theorem localBit {f : Int → Nat} {n : Nat} (hb : ∀ i, f i < 3)
    (hd : isDom f) (hp : ∀ i, f (i+(n : Int)) = f i) (i : Int) :
    BitVec.ofNat 6 (f i) = 0 →
    BitVec.ofNat 6 (f ((i-3) % (n : Int))) + BitVec.ofNat 6 (f ((i-1) % (n : Int))) +
    BitVec.ofNat 6 (f ((i+1) % (n : Int))) + BitVec.ofNat 6 (f ((i+3) % (n : Int))) = 2 := by
  intro z
  have hh := congrArg (BitVec.ofNat 6) (hd i (fromBitZero _ (hb i) z))
  rw [onMod hp, onMod hp, onMod hp, onMod hp]
  change _ = BitVec.ofNat 6 2
  simpa only [BitVec.ofNat_add] using hh

set_option maxHeartbeats 0 in
theorem impossibleBit12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : BitVec 6)
    (hb : x0 ≤ 2 ∧ x1 ≤ 2 ∧ x2 ≤ 2 ∧ x3 ≤ 2 ∧ x4 ≤ 2 ∧ x5 ≤ 2 ∧ x6 ≤ 2 ∧ x7 ≤ 2 ∧ x8 ≤ 2 ∧ x9 ≤ 2 ∧ x10 ≤ 2 ∧ x11 ≤ 2)
    (hw : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 = 5)
    (hd : (x0 = 0 → x9 + x11 + x1 + x3 = 2) ∧
      (x1 = 0 → x10 + x0 + x2 + x4 = 2) ∧
      (x2 = 0 → x11 + x1 + x3 + x5 = 2) ∧
      (x3 = 0 → x0 + x2 + x4 + x6 = 2) ∧
      (x4 = 0 → x1 + x3 + x5 + x7 = 2) ∧
      (x5 = 0 → x2 + x4 + x6 + x8 = 2) ∧
      (x6 = 0 → x3 + x5 + x7 + x9 = 2) ∧
      (x7 = 0 → x4 + x6 + x8 + x10 = 2) ∧
      (x8 = 0 → x5 + x7 + x9 + x11 = 2) ∧
      (x9 = 0 → x6 + x8 + x10 + x0 = 2) ∧
      (x10 = 0 → x7 + x9 + x11 + x1 = 2) ∧
      (x11 = 0 → x8 + x10 + x0 + x2 = 2)) : False := by
  bv_decide

theorem noMass12 : ¬ HasMass 12 5 := by
  rintro ⟨f,hb,hd,hp,hs⟩
  apply impossibleBit12 (BitVec.ofNat 6 (f 0)) (BitVec.ofNat 6 (f 1)) (BitVec.ofNat 6 (f 2)) (BitVec.ofNat 6 (f 3)) (BitVec.ofNat 6 (f 4)) (BitVec.ofNat 6 (f 5)) (BitVec.ofNat 6 (f 6)) (BitVec.ofNat 6 (f 7)) (BitVec.ofNat 6 (f 8)) (BitVec.ofNat 6 (f 9)) (BitVec.ofNat 6 (f 10)) (BitVec.ofNat 6 (f 11))
  · exact ⟨natBitBound _ (hb 0), natBitBound _ (hb 1), natBitBound _ (hb 2), natBitBound _ (hb 3), natBitBound _ (hb 4), natBitBound _ (hb 5), natBitBound _ (hb 6), natBitBound _ (hb 7), natBitBound _ (hb 8), natBitBound _ (hb 9), natBitBound _ (hb 10), natBitBound _ (hb 11)⟩
  · simp only [sumPrefix,Int.zero_add] at hs
    change (f 0 : Int) + (f 1 : Int) + (f 2 : Int) + (f 3 : Int) + (f 4 : Int) + (f 5 : Int) + (f 6 : Int) + (f 7 : Int) + (f 8 : Int) + (f 9 : Int) + (f 10 : Int) + (f 11 : Int) = 5 at hs
    have e : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 = 5 := by omega
    change BitVec.ofNat 6 (f 0) + BitVec.ofNat 6 (f 1) + BitVec.ofNat 6 (f 2) + BitVec.ofNat 6 (f 3) + BitVec.ofNat 6 (f 4) + BitVec.ofNat 6 (f 5) + BitVec.ofNat 6 (f 6) + BitVec.ofNat 6 (f 7) + BitVec.ofNat 6 (f 8) + BitVec.ofNat 6 (f 9) + BitVec.ofNat 6 (f 10) + BitVec.ofNat 6 (f 11) = BitVec.ofNat 6 5
    simpa only [BitVec.ofNat_add] using congrArg (BitVec.ofNat 6) e
  · exact ⟨localBit hb hd hp 0, localBit hb hd hp 1, localBit hb hd hp 2, localBit hb hd hp 3, localBit hb hd hp 4, localBit hb hd hp 5, localBit hb hd hp 6, localBit hb hd hp 7, localBit hb hd hp 8, localBit hb hd hp 9, localBit hb hd hp 10, localBit hb hd hp 11⟩

set_option maxHeartbeats 0 in
theorem impossibleBit17 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : BitVec 6)
    (hb : x0 ≤ 2 ∧ x1 ≤ 2 ∧ x2 ≤ 2 ∧ x3 ≤ 2 ∧ x4 ≤ 2 ∧ x5 ≤ 2 ∧ x6 ≤ 2 ∧ x7 ≤ 2 ∧ x8 ≤ 2 ∧ x9 ≤ 2 ∧ x10 ≤ 2 ∧ x11 ≤ 2 ∧ x12 ≤ 2 ∧ x13 ≤ 2 ∧ x14 ≤ 2 ∧ x15 ≤ 2 ∧ x16 ≤ 2)
    (hw : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 = 7)
    (hd : (x0 = 0 → x14 + x16 + x1 + x3 = 2) ∧
      (x1 = 0 → x15 + x0 + x2 + x4 = 2) ∧
      (x2 = 0 → x16 + x1 + x3 + x5 = 2) ∧
      (x3 = 0 → x0 + x2 + x4 + x6 = 2) ∧
      (x4 = 0 → x1 + x3 + x5 + x7 = 2) ∧
      (x5 = 0 → x2 + x4 + x6 + x8 = 2) ∧
      (x6 = 0 → x3 + x5 + x7 + x9 = 2) ∧
      (x7 = 0 → x4 + x6 + x8 + x10 = 2) ∧
      (x8 = 0 → x5 + x7 + x9 + x11 = 2) ∧
      (x9 = 0 → x6 + x8 + x10 + x12 = 2) ∧
      (x10 = 0 → x7 + x9 + x11 + x13 = 2) ∧
      (x11 = 0 → x8 + x10 + x12 + x14 = 2) ∧
      (x12 = 0 → x9 + x11 + x13 + x15 = 2) ∧
      (x13 = 0 → x10 + x12 + x14 + x16 = 2) ∧
      (x14 = 0 → x11 + x13 + x15 + x0 = 2) ∧
      (x15 = 0 → x12 + x14 + x16 + x1 = 2) ∧
      (x16 = 0 → x13 + x15 + x0 + x2 = 2)) : False := by
  bv_decide

theorem noMass17 : ¬ HasMass 17 7 := by
  rintro ⟨f,hb,hd,hp,hs⟩
  apply impossibleBit17 (BitVec.ofNat 6 (f 0)) (BitVec.ofNat 6 (f 1)) (BitVec.ofNat 6 (f 2)) (BitVec.ofNat 6 (f 3)) (BitVec.ofNat 6 (f 4)) (BitVec.ofNat 6 (f 5)) (BitVec.ofNat 6 (f 6)) (BitVec.ofNat 6 (f 7)) (BitVec.ofNat 6 (f 8)) (BitVec.ofNat 6 (f 9)) (BitVec.ofNat 6 (f 10)) (BitVec.ofNat 6 (f 11)) (BitVec.ofNat 6 (f 12)) (BitVec.ofNat 6 (f 13)) (BitVec.ofNat 6 (f 14)) (BitVec.ofNat 6 (f 15)) (BitVec.ofNat 6 (f 16))
  · exact ⟨natBitBound _ (hb 0), natBitBound _ (hb 1), natBitBound _ (hb 2), natBitBound _ (hb 3), natBitBound _ (hb 4), natBitBound _ (hb 5), natBitBound _ (hb 6), natBitBound _ (hb 7), natBitBound _ (hb 8), natBitBound _ (hb 9), natBitBound _ (hb 10), natBitBound _ (hb 11), natBitBound _ (hb 12), natBitBound _ (hb 13), natBitBound _ (hb 14), natBitBound _ (hb 15), natBitBound _ (hb 16)⟩
  · simp only [sumPrefix,Int.zero_add] at hs
    change (f 0 : Int) + (f 1 : Int) + (f 2 : Int) + (f 3 : Int) + (f 4 : Int) + (f 5 : Int) + (f 6 : Int) + (f 7 : Int) + (f 8 : Int) + (f 9 : Int) + (f 10 : Int) + (f 11 : Int) + (f 12 : Int) + (f 13 : Int) + (f 14 : Int) + (f 15 : Int) + (f 16 : Int) = 7 at hs
    have e : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 = 7 := by omega
    change BitVec.ofNat 6 (f 0) + BitVec.ofNat 6 (f 1) + BitVec.ofNat 6 (f 2) + BitVec.ofNat 6 (f 3) + BitVec.ofNat 6 (f 4) + BitVec.ofNat 6 (f 5) + BitVec.ofNat 6 (f 6) + BitVec.ofNat 6 (f 7) + BitVec.ofNat 6 (f 8) + BitVec.ofNat 6 (f 9) + BitVec.ofNat 6 (f 10) + BitVec.ofNat 6 (f 11) + BitVec.ofNat 6 (f 12) + BitVec.ofNat 6 (f 13) + BitVec.ofNat 6 (f 14) + BitVec.ofNat 6 (f 15) + BitVec.ofNat 6 (f 16) = BitVec.ofNat 6 7
    simpa only [BitVec.ofNat_add] using congrArg (BitVec.ofNat 6) e
  · exact ⟨localBit hb hd hp 0, localBit hb hd hp 1, localBit hb hd hp 2, localBit hb hd hp 3, localBit hb hd hp 4, localBit hb hd hp 5, localBit hb hd hp 6, localBit hb hd hp 7, localBit hb hd hp 8, localBit hb hd hp 9, localBit hb hd hp 10, localBit hb hd hp 11, localBit hb hd hp 12, localBit hb hd hp 13, localBit hb hd hp 14, localBit hb hd hp 15, localBit hb hd hp 16⟩
theorem exact12 : HasMass 12 6 ∧ ∀ w, HasMass 12 w → 6 ≤ w := by
  refine ⟨attain12, ?_⟩
  rintro w ⟨f,hb,hd,hp,hs⟩
  have lower := periodicResidueLower 2 hb hd hp
  change 5 ≤ sumPrefix f 12 at lower
  by_cases H : 6 ≤ w
  · exact H
  exfalso
  rw [hs] at lower
  have hw : w = 5 := by omega
  exact noMass12 ⟨f,hb,hd,hp,by rwa [hw] at hs⟩

theorem exact17 : HasMass 17 8 ∧ ∀ w, HasMass 17 w → 8 ≤ w := by
  refine ⟨attain17, ?_⟩
  rintro w ⟨f,hb,hd,hp,hs⟩
  have lower := periodicResidueLower 3 hb hd hp
  change 7 ≤ sumPrefix f 17 at lower
  by_cases H : 8 ≤ w
  · exact H
  exfalso
  rw [hs] at lower
  have hw : w = 7 := by omega
  exact noMass17 ⟨f,hb,hd,hp,by rwa [hw] at hs⟩

def optimum (k : Nat) : Int := if k=2 then 6 else if k=3 then 8 else 2*(k : Int)+1

theorem exact1486 (k : Nat) (h : 2 ≤ k) :
    HasMass (5*k+2) (optimum k) ∧ ∀ w, HasMass (5*k+2) w → optimum k ≤ w := by
  by_cases hk2 : k=2
  · simpa [hk2,optimum] using exact12
  by_cases hk3 : k=3
  · simpa [hk3,optimum] using exact17
  have H := exactMain (k-4)
  have hLen : 22+5*(k-4) = 5*k+2 := by omega
  have hWt : 9+2*((k-4 : Nat) : Int) = 2*(k : Int)+1 := by omega
  rw [hLen,hWt] at H
  simpa [optimum,hk2,hk3] using H

#print axioms noMass12
#print axioms noMass17
#print axioms exact1486

end Claim1486
