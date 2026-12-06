import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087
abbrev Point := Fin 3 → ℝ
structure Brick where
  lo : Point
  hi : Point
def legal (B : Brick) := ∀ k, 0 ≤ B.lo k ∧ B.lo k < B.hi k ∧ B.hi k ≤ 1
def carrier (B : Brick) := Icc B.lo B.hi
def sep (A B : Brick) := ∃ k, A.hi k ≤ B.lo k ∨ B.hi k ≤ A.lo k
structure Partition (b : Fin 6 → Brick) : Prop where
  good : ∀ i, legal (b i)
  apart : ∀ i j, i ≠ j → sep (b i) (b j)
  cover : ∀ p ∈ Icc (0 : Point) 1, ∃ i, p ∈ carrier (b i)
def side (B : Brick) (k : Fin 3) := B.hi k - B.lo k
def faces (B : Brick) (k : Fin 3) : ℝ :=
  (if 0 < B.lo k then 1 else 0) + (if B.hi k < 1 then 1 else 0)
def vol (B : Brick) := ∏ k, side B k
def area (B : Brick) :=
  faces B 0 * side B 1 * side B 2 + faces B 1 * side B 0 * side B 2 +
  faces B 2 * side B 0 * side B 1
def Bound := ∀ b : Fin 6 → Brick, Partition b → ∃ i, (7 : ℝ)/8 ≤ area (b i)
def BalancedBound := ∀ b : Fin 6 → Brick, Partition b →
  (∀ i, vol (b i) ≤ 1/2) → ∃ i, (7 : ℝ)/8 ≤ area (b i)
theorem balanced_of_bound (h : Bound) : BalancedBound := fun b hb _ => h b hb

/-! The product Lebesgue measure gives exact volume additivity even when faces are shared. -/

def boxOpen (B : Brick) : Set Point := univ.pi fun k => Ioo (B.lo k) (B.hi k)

theorem open_disjoint {A B : Brick} (h : sep A B) :
    Disjoint (boxOpen A) (boxOpen B) := by
  obtain ⟨k, hk | hk⟩ := h <;> apply Set.disjoint_left.mpr <;> intro p hp hq
  · exact (not_lt_of_ge hk) ((hq k (mem_univ _)).1.trans (hp k (mem_univ _)).2)
  · exact (not_lt_of_ge hk) ((hp k (mem_univ _)).1.trans (hq k (mem_univ _)).2)

theorem sum_volume {b : Fin 6 → Brick} (H : Partition b) : ∑ i, vol (b i) = 1 := by
  have cover : (⋃ i, carrier (b i)) = Icc (0 : Point) 1 := by
    ext p
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨fun k => (H.good i k).1.trans (hi.1 k),
             fun k => (hi.2 k).trans (H.good i k).2.2⟩
    · intro h
      exact mem_iUnion.mpr (H.cover p h)
  have border (i : Fin 6) : boxOpen (b i) =ᵐ[volume] carrier (b i) :=
    Measure.univ_pi_Ioo_ae_eq_Icc
  have ad : Pairwise (fun i j => AEDisjoint volume (carrier (b i)) (carrier (b j))) :=
    fun i j h => (open_disjoint (H.apart i j h)).aedisjoint.congr (border i).symm (border j).symm
  have m := measure_iUnion₀ ad (fun _ => measurableSet_Icc.nullMeasurableSet)
  rw [cover, tsum_fintype] at m
  have top (i : Fin 6) : volume (carrier (b i)) ≠ ⊤ := isCompact_Icc.measure_ne_top
  have mr := congrArg ENNReal.toReal m
  rw [ENNReal.toReal_sum (fun i _ => top i), Real.volume_Icc_pi_toReal (zero_le_one : (0 : Point) ≤ 1)] at mr
  simpa [carrier, Real.volume_Icc_pi_toReal (fun k => (H.good _ k).2.1.le), vol, side] using mr.symm

abbrev Vertex := Fin 3 → Bool
def pt (v : Vertex) : Point := fun k => if v k then 1 else 0

theorem corner_owner {b : Fin 6 → Brick} (H : Partition b) (v : Vertex) :
    ∃! i, pt v ∈ carrier (b i) := by
  have hmem : pt v ∈ Icc (0 : Point) 1 := by
    constructor <;> intro k <;> simp [pt] <;> split <;> norm_num
  obtain ⟨i, hi⟩ := H.cover _ hmem
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra h
  obtain ⟨k, hk⟩ := H.apart j i h
  have gi := H.good i k
  have gj := H.good j k
  have h1 := hi.1 k
  have h2 := hi.2 k
  have h3 := hj.1 k
  have h4 := hj.2 k
  cases val : v k <;> simp [pt, val] at h1 h2 h3 h4 <;> rcases hk with hk | hk <;>
    rcases gi with ⟨_, _, _⟩ <;> rcases gj with ⟨_, _, _⟩ <;> linarith

open scoped Classical


/-! Count the eight corners exactly once and cover the twelve edge midpoints at least once. -/

def atom (B : Brick) (k : Fin 3) (t : ℝ) : ℕ :=
  if B.lo k ≤ t ∧ t ≤ B.hi k then 1 else 0
def ends (B : Brick) (k : Fin 3) := atom B k 0 + atom B k 1
def vertices (B : Brick) := ends B 0 * ends B 1 * ends B 2
def midpoints (B : Brick) :=
  atom B 0 (1/2) * ends B 1 * ends B 2 +
  ends B 0 * atom B 1 (1/2) * ends B 2 +
  ends B 0 * ends B 1 * atom B 2 (1/2)
def mass (B : Brick) (x y z : ℝ) := atom B 0 x * atom B 1 y * atom B 2 z
def loadAt (b : Fin 6 → Brick) (x y z : ℝ) := ∑ i, mass (b i) x y z
def endpoint (u : Bool) : ℝ := if u then 1 else 0

theorem mass_eq (B : Brick) (x y z : ℝ) :
    mass B x y z = if ![x,y,z] ∈ carrier B then 1 else 0 := by
  have test : ![x,y,z] ∈ carrier B ↔
      (B.lo 0 ≤ x ∧ x ≤ B.hi 0) ∧ (B.lo 1 ≤ y ∧ y ≤ B.hi 1) ∧
      (B.lo 2 ≤ z ∧ z ≤ B.hi 2) := by
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h 0,g 0⟩, ⟨h 1,g 1⟩, ⟨h 2,g 2⟩⟩
    · rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,h₄,h₅⟩
      constructor <;> intro k <;> fin_cases k <;> assumption
  by_cases hx : B.lo 0 ≤ x ∧ x ≤ B.hi 0 <;>
    by_cases hy : B.lo 1 ≤ y ∧ y ≤ B.hi 1 <;>
    by_cases hz : B.lo 2 ≤ z ∧ z ≤ B.hi 2 <;> simp [mass, atom, test, *]

theorem load_corner {b : Fin 6 → Brick} (H : Partition b) (u v w : Bool) :
    loadAt b (endpoint u) (endpoint v) (endpoint w) = 1 := by
  let p : Vertex := ![u,v,w]
  have e : ![endpoint u, endpoint v, endpoint w] = pt p := by
    funext k
    fin_cases k <;> rfl
  obtain ⟨i, hi, hu⟩ := corner_owner H p
  simp only [loadAt, mass_eq, e]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    exact if_neg fun hj => hji (hu _ hj)
  · simp

theorem load_pos {b : Fin 6 → Brick} (H : Partition b) (x y z : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ loadAt b x y z := by
  have hm : ![x,y,z] ∈ Icc (0 : Point) 1 := by
    constructor <;> intro k <;> fin_cases k <;>
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2 | exact hz.1 | exact hz.2
  obtain ⟨i,hi⟩ := H.cover _ hm
  simp only [loadAt, mass_eq]
  have h := Finset.single_le_sum (f := fun j => if ![x,y,z] ∈ carrier (b j) then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [if_pos hi] using h

theorem vertex_census {b : Fin 6 → Brick} (H : Partition b) : ∑ i, vertices (b i) = 8 := by
  calc
    _ = loadAt b (endpoint false) (endpoint false) (endpoint false) +
        loadAt b (endpoint false) (endpoint false) (endpoint true) +
        loadAt b (endpoint false) (endpoint true) (endpoint false) +
        loadAt b (endpoint false) (endpoint true) (endpoint true) +
        loadAt b (endpoint true) (endpoint false) (endpoint false) +
        loadAt b (endpoint true) (endpoint false) (endpoint true) +
        loadAt b (endpoint true) (endpoint true) (endpoint false) +
        loadAt b (endpoint true) (endpoint true) (endpoint true) := by
      simp only [loadAt, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [vertices, ends, mass, endpoint, Bool.false_eq_true, ↓reduceIte]
      ring
    _ = 8 := by simp only [load_corner H]

theorem midpoint_census {b : Fin 6 → Brick} (H : Partition b) : 12 ≤ ∑ i, midpoints (b i) := by
  calc
    12 = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    _ ≤ loadAt b (1/2) 0 0 +
        loadAt b (1/2) 0 1 +
        loadAt b (1/2) 1 0 +
        loadAt b (1/2) 1 1 +
        loadAt b 0 (1/2) 0 +
        loadAt b 0 (1/2) 1 +
        loadAt b 1 (1/2) 0 +
        loadAt b 1 (1/2) 1 +
        loadAt b 0 0 (1/2) +
        loadAt b 0 1 (1/2) +
        loadAt b 1 0 (1/2) +
        loadAt b 1 1 (1/2) := by
      gcongr <;> apply load_pos H <;> norm_num [Set.mem_Icc]
    _ = _ := by
      simp only [loadAt, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold midpoints ends mass
      ring

/-! Local bounds from the interior face counts and the transverse dimensions. -/

theorem am3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have least (x y z : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z) :
      27*x*y*z ≤ (x+y+z)^3 := by
    have hn : 0 ≤ (y-x)+(z-x) := by linarith
    nlinarith only [mul_nonneg hx (sq_nonneg (y-x)), mul_nonneg hx (sq_nonneg (z-x)),
      mul_nonneg hx (sq_nonneg (y-z)), pow_nonneg hn 3]
  rcases le_total a b with hab | hab
  · rcases le_total a c with hac | hac
    · exact least _ _ _ ha hab hac
    · nlinarith only [least c a b hc hac (hac.trans hab)]
  · rcases le_total b c with hbc | hbc
    · nlinarith only [least b a c hb hab hbc]
    · nlinarith only [least c a b hc (hbc.trans hab) hbc]

theorem weighted_vol (x y z f g k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (h : f*y*z + g*x*z + k*x*y ≤ 7/8) :
    27*(f*g*k)*(x*y*z)^2 ≤ (7/8:ℝ)^3 := by
  calc
    _ = 27*(f*y*z)*(g*x*z)*(k*x*y) := by ring
    _ ≤ (f*y*z + g*x*z + k*x*y)^3 := am3 _ _ _ (by positivity) (by positivity) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 3

theorem nonspan_vol (v t : ℝ) (H : 27*t*v^2 ≤ (7/8:ℝ)^3) :
    (1 ≤ t → v < 81/512) ∧ (2 ≤ t → v < 9/80) := by
  constructor
  · intro h
    by_contra! hv
    nlinarith only [H, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg v),
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 81/512) hv]
  · intro h
    by_contra! hv
    nlinarith only [H, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg v),
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9/80) hv]

theorem edge_vol (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 7/8) :
    u*v ≤ 49/256 ∧ (1/2 ≤ u ∨ 1/2 ≤ v → u*v ≤ 3/16) := by
  have wide (x y : ℝ) (hx : 1/2 ≤ x) (hs : x+y ≤ 7/8) : x*y ≤ 3/16 := by
    have g : 0 ≤ x := by linarith
    nlinarith only [mul_nonneg g (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x - 3/8 by linarith)]
  constructor
  · nlinarith only [sq_nonneg (u-v), pow_le_pow_left₀ (add_nonneg hu hv) h 2]
  · rintro (h1 | h2)
    · exact wide u v h1 h
    · simpa [mul_comm] using wide v u h2 (by linarith)

theorem floating_edge_vol (u v f g : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hp : 2 ≤ f*g) (h : f*v+g*u ≤ 7/8) :
    u*v < 9/80 := by
  nlinarith only [sq_nonneg (f*v-g*u),
    pow_le_pow_left₀ (add_nonneg (mul_nonneg hf hv) (mul_nonneg hg hu)) h 2,
    mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hu hv)]

theorem four_cut {u v l r : ℝ}
    (h : u*l+(1-u)*r+v*(1-l)+(1-v)*(1-r) = 1) : u=v ∨ l=r := by
  rcases mul_eq_zero.mp (show (u-v)*(l-r)=0 by nlinarith only [h]) with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · exact Or.inr (sub_eq_zero.mp e)

theorem long_corner {u v w : ℝ} (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) (hw : 5/8 < w) :
    7/8 < u*v + u*w + v*w := by
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  nlinarith only [mul_le_mul hu hv (by norm_num) u0,
    mul_lt_mul' hu hw (by norm_num) (by linarith : 0<u),
    mul_lt_mul' hv hw (by norm_num) (by linarith : 0<v)]

theorem skew_corner {a c h : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : a+c ≤ 3/4)
    (hh : 1/2 ≤ h) : 7/8 < (1-c)*(1-a)+h*(2-a-c) := by
  nlinarith only [mul_pos ha hc, hs, mul_le_mul_of_nonneg_right hh (show 0 ≤ 2-a-c by linarith)]

/-! An axis records length, number of outer endpoints and whether the midpoint is present. -/

structure Axis where
  x : ℝ
  e : ℕ
  m : ℕ
  xpos : 0 < x
  emax : e ≤ 2
  mmax : m ≤ 1
  span : e = 2 → x = 1
  wide : 0 < e → 0 < m → 1/2 ≤ x

def coef (a : Axis) : ℝ := 2 - a.e
def nv (a b c : Axis) := a.e*b.e*c.e
def nm (a b c : Axis) := a.m*b.e*c.e + a.e*b.m*c.e + a.e*b.e*c.m
def vv (a b c : Axis) := a.x*b.x*c.x
def aa (a b c : Axis) := coef a*b.x*c.x + coef b*a.x*c.x + coef c*a.x*b.x
def Row (v m : ℕ) (w : ℝ) :=
  (v=0 ∧ w ≤ 9/80 ∧ m≤2) ∨ (v=1 ∧ w≤81/512 ∧ m≤3) ∨
  (v=2 ∧ w≤49/256 ∧ m≤5 ∧ (m≤1 ∨ w≤3/16))
def validRow (a b c : Axis) := Row (nv a b c) (nm a b c) (vv a b c)

theorem rotated (a b c : Axis) : validRow a b c ↔ validRow b c a := by
  unfold validRow
  rw [show nv a b c = nv b c a by unfold nv; ring,
      show nm a b c = nm b c a by unfold nm; ring,
      show vv a b c = vv b c a by unfold vv; ring]

theorem full_row (a b c : Axis) (ha : a.e=2) (hn : ¬(b.e=2 ∧ c.e=2))
    (hs : aa a b c ≤ 7/8) : validRow a b c := by
  have hm₀ := a.mmax
  have hm₁ := b.mmax
  have hm₂ := c.mmax
  have hb0 := b.xpos.le
  have hc0 := c.xpos.le
  have hs' : (2-(b.e:ℝ))*c.x+(2-(c.e:ℝ))*b.x ≤ 7/8 := by
    simpa [aa, coef, ha, a.span ha] using hs
  unfold validRow nv nm vv
  rw [ha,a.span ha,one_mul]
  obtain hb | hb | hb : b.e=0 ∨ b.e=1 ∨ b.e=2 := by have := b.emax; omega
  all_goals
    obtain hc | hc | hc : c.e=0 ∨ c.e=1 ∨ c.e=2 := by have := c.emax; omega
  all_goals
    simp only [hb, hc, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hs'
  all_goals try
    exact False.elim (hn ⟨hb,hc⟩)
  all_goals try
    have hc1 := c.span hc
    norm_num [hc1] at hs'
  all_goals try
    have hb1 := b.span hb
    norm_num [hb1] at hs'
  all_goals try
    apply Or.inl
    refine ⟨by norm_num [hb,hc], ?_, ?_⟩
    · apply le_of_lt (floating_edge_vol b.x c.x (2-b.e) (2-c.e) hb0 hc0
        (by norm_num [hb]) (by norm_num [hc]) (by norm_num [hb,hc]) ?_)
      simpa [hb,hc] using hs'
    · simp [hb,hc] <;> omega
  all_goals
    apply Or.inr ∘ Or.inr
    have g := edge_vol b.x c.x hb0 hc0 (by norm_num at hs'; linarith)
    refine ⟨by norm_num [hb,hc], g.1, ?_, ?_⟩
    · simp [hb,hc] <;> omega
    · by_cases hm : b.m=0 ∧ c.m=0
      · left
        simp [hb,hc,hm.1,hm.2,hm₀]
      · right
        apply g.2
        by_cases bm : b.m=0
        · right
          exact c.wide (by omega) (by omega)
        · left
          exact b.wide (by omega) (by omega)

theorem nofull_row (a b c : Axis) (ha : a.e ≠ 2) (hb : b.e ≠ 2) (hc : c.e ≠ 2)
    (hs : aa a b c ≤ 7/8) : validRow a b c := by
  have nn (x : Axis) : 0 ≤ coef x := by
    have : (x.e:ℝ) ≤ 2 := by exact_mod_cast x.emax
    unfold coef
    linarith
  have h := weighted_vol a.x b.x c.x (coef a) (coef b) (coef c)
    a.xpos.le b.xpos.le c.xpos.le (nn _) (nn _) (nn _) hs
  have aux := nonspan_vol _ _ h
  have hm₀ := a.mmax
  have hm₁ := b.mmax
  have hm₂ := c.mmax
  unfold validRow nv nm vv
  obtain ea | ea : a.e=0 ∨ a.e=1 := by have := a.emax; omega
  all_goals obtain eb | eb : b.e=0 ∨ b.e=1 := by have := b.emax; omega
  all_goals obtain ec | ec : c.e=0 ∨ c.e=1 := by have := c.emax; omega
  all_goals first
    | (apply Or.inl
       refine ⟨by norm_num [ea,eb,ec], (aux.2 (by norm_num [coef,ea,eb,ec])).le, ?_⟩
       simp [ea,eb,ec] <;> omega)
    | (apply Or.inr ∘ Or.inl
       refine ⟨by norm_num [ea,eb,ec], (aux.1 (by norm_num [coef,ea,eb,ec])).le, ?_⟩
       simp [ea,eb,ec] <;> omega)

theorem axis_row (a b c : Axis) (hn : ¬(a.e=2 ∧ b.e=2 ∧ c.e=2))
    (hs : aa a b c ≤ 7/8) : validRow a b c := by
  by_cases ha : a.e=2
  · exact full_row _ _ _ ha (fun h => hn ⟨ha,h⟩) hs
  by_cases hb : b.e=2
  · apply (rotated _ _ _).mpr
    exact full_row _ _ _ hb (fun h => ha h.2) (by convert hs using 1 <;> unfold aa <;> ring)
  by_cases hc : c.e=2
  · apply (rotated _ _ _).mp
    exact full_row c a b hc (fun h => ha h.1) (by convert hs using 1 <;> unfold aa <;> ring)
  exact nofull_row _ _ _ ha hb hc hs

/-! Connect the incidence and width model to actual closed intervals. -/

theorem end_formula {B : Brick} (g : legal B) (k : Fin 3) :
    ends B k = (if B.lo k=0 then 1 else 0) + (if B.hi k=1 then 1 else 0) := by
  rcases g k with ⟨a,b,c⟩
  have h : (B.lo k ≤ 0 ∧ 0 ≤ B.hi k) ↔ B.lo k=0 := ⟨fun h => le_antisymm h.1 a, fun h => ⟨h.le, a.trans b.le⟩⟩
  have j : (B.lo k ≤ 1 ∧ 1 ≤ B.hi k) ↔ B.hi k=1 := ⟨fun h => le_antisymm c h.2, fun h => ⟨b.le.trans c, h.ge⟩⟩
  simp only [ends, atom, h, j]

theorem faces_formula {B : Brick} (g : legal B) (k : Fin 3) :
    faces B k = 2 - (ends B k : ℝ) := by
  rcases g k with ⟨a,b,c⟩
  rw [end_formula g]
  have h : 0 < B.lo k ↔ B.lo k ≠ 0 := ⟨ne_of_gt, fun h => lt_of_le_of_ne a h.symm⟩
  have j : B.hi k < 1 ↔ B.hi k ≠ 1 := ⟨ne_of_lt, fun h => lt_of_le_of_ne c h⟩
  by_cases hl : B.lo k=0 <;> by_cases hh : B.hi k=1 <;> simp [faces,h,j,hl,hh] <;> norm_num

def axOf (B : Brick) (g : legal B) (k : Fin 3) : Axis where
  x := side B k
  e := ends B k
  m := atom B k (1/2)
  xpos := sub_pos.mpr (g k).2.1
  emax := by rw [end_formula g]; split_ifs <;> decide
  mmax := by unfold atom; split <;> decide
  span := by rw [end_formula g]; split_ifs <;> simp_all [side]
  wide := by
    rw [end_formula g]
    unfold atom side
    split_ifs <;> simp_all <;> linarith

theorem partition_row {b : Fin 6 → Brick} (H : Partition b) (i : Fin 6)
    (h : area (b i) ≤ 7/8) : Row (vertices (b i)) (midpoints (b i)) (vol (b i)) := by
  let B := b i
  let a := axOf B (H.good i)
  have hn : ¬((a 0).e=2 ∧ (a 1).e=2 ∧ (a 2).e=2) := by
    rintro ⟨c₀,c₁,c₂⟩
    have cm (k : Fin 3) : (a k).e=2 := by fin_cases k <;> assumption
    have wh (k : Fin 3) : B.hi k - B.lo k = 1 := (a k).span (cm k)
    obtain ⟨j,hij⟩ : ∃ j : Fin 6, i ≠ j := by
      by_cases e : i=0
      · exact ⟨1, by simpa [e]⟩
      · exact ⟨0, e⟩
    obtain ⟨k,hk⟩ := H.apart i j hij
    rcases H.good i k with ⟨a₀,b₀,c₀'⟩
    rcases H.good j k with ⟨a₁,b₁,c₁'⟩
    have hw : (b i).hi k - (b i).lo k = 1 := wh k
    rcases hk with hk | hk <;> linarith
  have cf (k : Fin 3) : coef (a k) = faces (b i) k := (faces_formula (H.good i) k).symm
  have hs : aa (a 0) (a 1) (a 2) ≤ 7/8 := by simpa only [aa,cf] using h
  simpa [validRow,nv,nm,vv,a,axOf,B,vertices,midpoints,vol,Fin.prod_univ_three]
    using axis_row _ _ _ hn hs

/-! Count pieces by their corner incidence. A wide edge box costs ten extra units in the volume tally scaled by 2560. -/

def flag (p : Prop) : ℕ := if p then 1 else 0

theorem row_tally {v m : ℕ} {w : ℝ} (r : Row v m w) :
    (flag (v=0) + flag (v=1) + flag (v=2) = 1) ∧
    (v = flag (v=1) + 2*flag (v=2)) ∧
    (m ≤ 2*flag (v=0) + 3*flag (v=1) + flag (v=2) + 4*flag (v=2 ∧ 1<m)) ∧
    (2560*w + 10*(flag (v=2 ∧ 1<m) : ℝ) ≤
      288*(flag (v=0) : ℝ) + 405*(flag (v=1) : ℝ) + 490*(flag (v=2) : ℝ)) := by
  rcases r with ⟨rfl,hv,hm⟩ | ⟨rfl,hv,hm⟩ | ⟨rfl,hv,hm₅,hm⟩
  · norm_num [flag] <;> constructor <;> first | omega | linarith
  · norm_num [flag] <;> constructor <;> first | omega | linarith
  · by_cases h : 1<m
    · rcases hm with hm | hw
      · omega
      · norm_num [flag,h] <;> constructor <;> first | omega | linarith
    · norm_num [flag,h] <;> constructor <;> first | omega | linarith

theorem telescope {v m : Fin 6 → ℕ} {w : Fin 6 → ℝ} (r : ∀ i, Row (v i) (m i) (w i))
    (hv : ∑ i, v i = 8) (hm : 12 ≤ ∑ i, m i) (hw : ∑ i, w i = 1) :
    (∑ i, flag (v i=0)) = 0 ∧ (∑ i, flag (v i=1)) = 4 ∧ (∑ i, flag (v i=2)) = 2 := by
  let Z (i : Fin 6) := flag (v i=0)
  let O (i : Fin 6) := flag (v i=1)
  let E (i : Fin 6) := flag (v i=2)
  let W (i : Fin 6) := flag (v i=2 ∧ 1<m i)
  have a : ∑ i, (Z i + O i + E i) = 6 := by simp only [Z,O,E,(row_tally (r _)).1]; decide
  have j : ∑ i, (O i + 2*E i) = 8 := by
    calc
      _ = ∑ i, v i := Finset.sum_congr rfl (fun i _ => (row_tally (r i)).2.1.symm)
      _ = 8 := hv
  have k : 12 ≤ ∑ i, (2*Z i + 3*O i + E i + 4*W i) :=
    hm.trans (Finset.sum_le_sum (fun i _ => (row_tally (r i)).2.2.1))
  have l : (∑ i, (2560*w i + 10*(W i : ℝ))) ≤
      ∑ i, (288*(Z i : ℝ) + 405*(O i : ℝ) + 490*(E i : ℝ)) :=
    Finset.sum_le_sum (fun i _ => (row_tally (r i)).2.2.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at a j k l
  rw [hw, mul_one] at l
  simp only [← Nat.cast_sum] at l
  have l' : 2560 + 10*(∑ i, W i) ≤ 288*(∑ i, Z i) + 405*(∑ i, O i) + 490*(∑ i, E i) := by
    exact_mod_cast l
  change (∑ i, Z i) = 0 ∧ (∑ i, O i) = 4 ∧ (∑ i, E i) = 2
  omega

theorem two_edge_census {b : Fin 6 → Brick} (H : Partition b) (h : ∀ i, area (b i) ≤ 7/8) :
    (∑ i, flag (vertices (b i)=0)) = 0 ∧
    (∑ i, flag (vertices (b i)=1)) = 4 ∧
    (∑ i, flag (vertices (b i)=2)) = 2 :=
  telescope (fun i => partition_row H i (h i)) (vertex_census H) (midpoint_census H) (sum_volume H)

def TwoEdgeBound := ∀ b : Fin 6 → Brick, Partition b →
  (∑ i, flag (vertices (b i)=1)) = 4 → (∑ i, flag (vertices (b i)=2)) = 2 →
  ∃ i, (7:ℝ)/8 ≤ area (b i)

theorem bound_iff_two_edge : Bound ↔ TwoEdgeBound := by
  constructor
  · exact fun h b hb _ _ => h b hb
  · intro h b hb
    by_contra! bad
    have c := two_edge_census hb (fun i => (bad i).le)
    obtain ⟨i,hi⟩ := h b hb c.2.1 c.2.2
    exact not_le_of_gt (bad i) hi

theorem bound_iff_balanced : Bound ↔ BalancedBound := by
  refine ⟨balanced_of_bound, ?_⟩
  intro h b hb
  by_contra! bad
  have cap (i : Fin 6) : vol (b i) ≤ 1/2 := by
    rcases partition_row hb i (bad i).le with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> linarith
  obtain ⟨i,hi⟩ := h b hb cap
  exact not_le_of_gt (bad i) hi

/-! All pieces are corner anchored below the threshold. Two different owners at the ends of a cube edge meet at exactly one cut coordinate. -/

theorem anchored_of_pos {B : Brick} (g : legal B) (hn : 0 < vertices B) :
    ∃ v, pt v ∈ carrier B := by
  have ep (k : Fin 3) : 0 < ends B k := by
    have both : (0 < ends B 0 ∧ 0 < ends B 1) ∧ 0 < ends B 2 := by simpa [vertices] using hn
    fin_cases k
    · exact both.1.1
    · exact both.1.2
    · exact both.2
  let v : Vertex := fun k => if B.lo k=0 then false else true
  have h (k : Fin 3) : B.lo k ≤ pt v k ∧ pt v k ≤ B.hi k := by
    rcases g k with ⟨a,b,c⟩
    by_cases l : B.lo k=0
    · simp [pt,v,l,a.trans b.le]
    · have u : B.hi k=1 := by
        by_cases eq : B.hi k=1
        · exact eq
        · have q := ep k
          rw [end_formula g k,if_neg l,if_neg eq] at q
          omega
      simp [pt,v,l,u,b.le.trans c]
  exact ⟨v,fun k => (h k).1, fun k => (h k).2⟩

theorem all_anchored {b : Fin 6 → Brick} (H : Partition b) (h : ∀ i, area (b i) ≤ 7/8)
    (i : Fin 6) : ∃ v, pt v ∈ carrier (b i) := by
  apply anchored_of_pos (H.good i)
  have hz := (two_edge_census H h).1
  have z := Finset.single_le_sum (f := fun j => flag (vertices (b j)=0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra! e
  have nn : vertices (b i)=0 := by omega
  rw [hz] at z
  simp [flag,nn] at z

def edgePoint (v : Vertex) (k : Fin 3) (t : ℝ) := Function.update (pt v) k t

theorem pt_update (v : Vertex) (k : Fin 3) (a : Bool) :
    edgePoint v k (endpoint a) = pt (Function.update v k a) := by
  funext n
  by_cases h : n=k
  · subst n; simp [edgePoint,pt,endpoint]
  · simp [edgePoint,pt,endpoint,h,Function.update_of_ne]

theorem mix_coord {B : Brick} {p q : Point} (h : p ∈ carrier B) (g : q ∈ carrier B) (k : Fin 3) :
    Function.update p k (q k) ∈ carrier B := by
  constructor <;> intro n <;> by_cases e : n=k
  · subst n; simpa using g.1 k
  · simpa [e,Function.update_of_ne] using h.1 n
  · subst n; simpa using g.2 k
  · simpa [e,Function.update_of_ne] using h.2 n

theorem edge_split {b : Fin 6 → Brick} (H : Partition b)
    (anchor : ∀ i, ∃ v, pt v ∈ carrier (b i)) (v : Vertex) (k : Fin 3)
    {i j : Fin 6} (ne : i ≠ j)
    (hi : edgePoint v k 0 ∈ carrier (b i)) (hj : edgePoint v k 1 ∈ carrier (b j)) :
    (b i).hi k = (b j).lo k := by
  have own (t : Bool) (m n : Fin 6) (h : edgePoint v k (endpoint t) ∈ carrier (b m))
      (g : edgePoint v k (endpoint t) ∈ carrier (b n)) : m=n := by
    rw [pt_update] at h g
    exact (corner_owner H _).unique h g
  have half (t : ℝ) (ht : t ∈ Icc 0 1) : t ≤ (b i).hi k ∨ (b j).lo k ≤ t := by
    let p := edgePoint v k t
    have ok : p ∈ Icc (0:Point) 1 := by
      constructor <;> intro n <;> by_cases e : n=k
      · simpa [p,edgePoint,e] using ht.1
      · simp [p,edgePoint,Function.update_of_ne,e,pt]; split <;> norm_num
      · simpa [p,edgePoint,e] using ht.2
      · simp [p,edgePoint,Function.update_of_ne,e,pt]; split <;> norm_num
    obtain ⟨m,hm⟩ := H.cover _ ok
    obtain ⟨w,hw⟩ := anchor m
    have g := mix_coord hm hw k
    have g' : edgePoint v k (endpoint (w k)) ∈ carrier (b m) := by
      simpa [p,edgePoint,endpoint,pt,Function.update_idem] using g
    cases e : w k
    · have a := own false m i (by simpa [e] using g') hi
      subst m
      exact Or.inl (by simpa [p,edgePoint] using hm.2 k)
    · have a := own true m j (by simpa [e] using g') hj
      subst m
      exact Or.inr (by simpa [p,edgePoint] using hm.1 k)
  obtain ⟨n,sepN⟩ := H.apart i j ne
  have le : (b i).hi k ≤ (b j).lo k := by
    have a := hi.1 n
    have b' := hi.2 n
    have c := hj.1 n
    have d := hj.2 n
    rcases H.good i n with ⟨lo,mid,high⟩
    rcases H.good j n with ⟨lo',mid',high'⟩
    by_cases e : n=k
    · subst n
      simp [edgePoint] at a b' c d
      rcases sepN with x|x <;> linarith
    · cases h : v n <;> simp [edgePoint,pt,e,h,Function.update_of_ne] at a b' c d <;>
        rcases sepN with x|x <;> linarith
  apply le_antisymm le
  rcases H.good i k with ⟨a,b',c⟩
  rcases H.good j k with ⟨d,e,f⟩
  have mid := half (((b i).hi k + (b j).lo k)/2) ⟨by linarith,by linarith⟩
  rcases mid with m|m <;> linarith

/-! The six-box construction of Castejón and Ostrovskii, including closed coverage and disjoint interiors. -/

def box (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : Brick :=
  ⟨![x₀,y₀,z₀], ![x₁,y₁,z₁]⟩

@[simp] theorem coord_two (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem box_mem {p : Point} {xl xh yl yh zl zh : ℝ} :
    p ∈ carrier (box xl xh yl yh zl zh) ↔
    xl ≤ p 0 ∧ p 0 ≤ xh ∧ yl ≤ p 1 ∧ p 1 ≤ yh ∧ zl ≤ p 2 ∧ p 2 ≤ zh := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a 0,b 0,a 1,b 1,a 2,b 2⟩
  · rintro ⟨a,b,c,d,e,f⟩
    constructor <;> intro k <;> fin_cases k <;> assumption

def witness : Fin 6 → Brick :=
  ![box 0 1 0 (1/2) (5/8) 1, box 0 1 (1/2) 1 (5/8) 1,
    box 0 (1/2) 0 (1/2) 0 (5/8), box (1/2) 1 0 (1/2) 0 (5/8),
    box 0 (1/2) (1/2) 1 0 (5/8), box (1/2) 1 (1/2) 1 0 (5/8)]

theorem witness_partition : Partition witness := by
  constructor
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [box, witness, Matrix.cons_val]
  · intro i j h
    fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
    all_goals
      solve
      | refine ⟨0, ?_⟩; norm_num [box, witness, Matrix.cons_val]
      | refine ⟨1, ?_⟩; norm_num [box, witness, Matrix.cons_val]
      | refine ⟨2, ?_⟩; norm_num [box, witness, Matrix.cons_val]
  · rintro p ⟨hp,hq⟩
    have bounds (k : Fin 3) : 0 ≤ p k ∧ p k ≤ 1 := ⟨hp k, hq k⟩
    rcases le_total (p 2) (5/8) with hz | hz
    · rcases le_total (p 1) (1/2) with hy | hy
      · rcases le_total (p 0) (1/2) with hx | hx
        · exact ⟨2, box_mem.mpr ⟨(bounds 0).1,hx,(bounds 1).1,hy,(bounds 2).1,hz⟩⟩
        · exact ⟨3, box_mem.mpr ⟨hx,(bounds 0).2,(bounds 1).1,hy,(bounds 2).1,hz⟩⟩
      · rcases le_total (p 0) (1/2) with hx | hx
        · exact ⟨4, box_mem.mpr ⟨(bounds 0).1,hx,hy,(bounds 1).2,(bounds 2).1,hz⟩⟩
        · exact ⟨5, box_mem.mpr ⟨hx,(bounds 0).2,hy,(bounds 1).2,(bounds 2).1,hz⟩⟩
    · rcases le_total (p 1) (1/2) with hy | hy
      · exact ⟨0, box_mem.mpr ⟨(bounds 0).1,(bounds 0).2,(bounds 1).1,hy,hz,(bounds 2).2⟩⟩
      · exact ⟨1, box_mem.mpr ⟨(bounds 0).1,(bounds 0).2,hy,(bounds 1).2,hz,(bounds 2).2⟩⟩

theorem witness_data (i : Fin 6) : area (witness i) = 7/8 ∧ vol (witness i) ≤ 1/2 := by
  fin_cases i <;> norm_num [area, vol, faces, side, box, witness, Fin.prod_univ_succ, Matrix.cons_val]

/-! The strip inequality and the layout with two perpendicular contained cube edges. -/

def ca (x y z : ℝ) := x*y+x*z+y*z

theorem strip_bound (h t p : ℝ) (hh : 1/2 ≤ h) :
    7/8 ≤ h+t ∨ 7/8 ≤ ca p (1-t) h ∨ 7/8 ≤ ca (1-p) (1-t) h := by
  by_contra! bad
  have ht : 5/8 < 1-t := by linarith [bad.1]
  rcases le_total (1/2 : ℝ) p with hp | hp
  · have l := long_corner hp hh ht
    unfold ca at bad
    linarith [bad.2.1]
  · have l := long_corner (show 1/2 ≤ 1-p by linarith) hh ht
    unfold ca at bad
    linarith [bad.2.2]

theorem box_sep {x X y Y z Z u U v V w W : ℝ}
    (h : sep (box x X y Y z Z) (box u U v V w W)) :
    (X≤u ∨ U≤x) ∨ (Y≤v ∨ V≤y) ∨ (Z≤w ∨ W≤z) := by
  obtain ⟨k,hk⟩ := h
  fin_cases k <;> first | exact Or.inl hk | exact Or.inr (Or.inl hk) | exact Or.inr (Or.inr hk)

theorem same_sides {x X y Y : ℝ} (hx : 0<x) (hy : 0<y) (h : x≤X) (k : y≤Y)
    (eq : x*y=X*Y) : x=X ∧ y=Y := by
  constructor
  · apply le_antisymm h
    by_contra! lt
    have lt₁ := mul_lt_mul_of_pos_right lt hy
    have le₁ := mul_le_mul_of_nonneg_left k (hx.le.trans h)
    linarith
  · apply le_antisymm k
    by_contra! lt
    have lt' := mul_lt_mul_of_pos_left lt hx
    have le' := mul_le_mul_of_nonneg_right h (hy.le.trans k)
    linarith

def skewLayout (a c d p q s : ℝ) : Fin 6 → Brick :=
  ![box 0 1 0 a d 1, box 0 c 0 1 0 d, box 0 p a 1 d 1,
    box p 1 a 1 s 1, box c 1 0 q 0 d, box c 1 q 1 0 s]

theorem skew_layout_bound {a c d p q s : ℝ}
    (ha : a ∈ Ioo 0 1) (hc : c ∈ Ioo 0 1) (hd : d ∈ Ioo 0 1)
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (H : Partition (skewLayout a c d p q s)) :
    ∃ i, 7/8 ≤ area (skewLayout a c d p q s i) := by
  by_contra! bad
  rcases ha with ⟨a₀,a₁⟩
  rcases hc with ⟨c₀,c₁⟩
  rcases hd with ⟨d₀,d₁⟩
  rcases hp with ⟨p₀,p₁⟩
  rcases hq with ⟨q₀,q₁⟩
  rcases hs with ⟨s₀,s₁⟩
  have t := bad 0
  change area (box 0 1 0 a d 1) < 7/8 at t
  have l := bad 1
  change area (box 0 c 0 1 0 d) < 7/8 at l
  have u := bad 2
  change area (box 0 p a 1 d 1) < 7/8 at u
  have v := bad 3
  change area (box p 1 a 1 s 1) < 7/8 at v
  have w := bad 4
  change area (box c 1 0 q 0 d) < 7/8 at w
  have x := bad 5
  change area (box c 1 q 1 0 s) < 7/8 at x
  norm_num [area,faces,side,box,a₀,a₁,c₀,c₁,d₀,d₁,p₀,p₁,q₀,q₁,s₀,s₁] at t l u v w x
  by_cases same : s=d
  · subst s
    rcases le_total (1/2 : ℝ) d with h | h
    · rcases strip_bound d c q h with j | j | j
      · linarith only [j,l]
      · unfold ca at j; nlinarith only [j,w]
      · unfold ca at j; nlinarith only [j,x]
    · rcases strip_bound (1-d) a p (by linarith) with j | j | j
      · linarith only [j,t]
      · unfold ca at j; nlinarith only [j,u]
      · unfold ca at j; nlinarith only [j,v]
  have total := sum_volume H
  norm_num [Fin.sum_univ_succ,vol,Fin.prod_univ_succ,side,skewLayout,box,Matrix.cons_val] at total
  have prod : (1-c)*(1-q)=(1-p)*(1-a) := by
    have fact : (s-d)*((1-c)*(1-q)-(1-p)*(1-a))=0 := by nlinarith only [total]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr same))
  have pq : p=c ∧ q=a := by
    rcases lt_or_gt_of_ne same with sd | ds
    · have pc : c ≤ p := by
        have z := H.apart 1 3 (by decide)
        change sep (box 0 c 0 1 0 d) (box p 1 a 1 s 1) at z
        rcases box_sep z with (g|g)|(g|g)|(g|g) <;> linarith
      have qa : q ≤ a := by
        have z := H.apart 4 3 (by decide)
        change sep (box c 1 0 q 0 d) (box p 1 a 1 s 1) at z
        rcases box_sep z with (g|g)|(g|g)|(g|g) <;> linarith
      obtain ⟨e,f⟩ := same_sides (show 0 < 1-p by linarith) (show 0 < 1-a by linarith)
        (sub_le_sub_left pc 1) (sub_le_sub_left qa 1) prod.symm
      constructor <;> linarith
    · have pc : p ≤ c := by
        have z := H.apart 2 5 (by decide)
        change sep (box 0 p a 1 d 1) (box c 1 q 1 0 s) at z
        rcases box_sep z with (g|g)|(g|g)|(g|g) <;> linarith
      have qa : a ≤ q := by
        have z := H.apart 0 5 (by decide)
        change sep (box 0 1 0 a d 1) (box c 1 q 1 0 s) at z
        rcases box_sep z with (g|g)|(g|g)|(g|g) <;> linarith
      obtain ⟨e,f⟩ := same_sides (show 0 < 1-c by linarith) (show 0 < 1-q by linarith)
        (sub_le_sub_left pc 1) (sub_le_sub_left qa 1) prod
      constructor <;> linarith
  obtain ⟨pc,qa⟩ := pq
  subst p
  subst q
  have ac : a+c ≤ 3/4 := by linarith
  rcases le_total (1/2:ℝ) s with hh|hh
  · nlinarith only [skew_corner a₀ c₀ ac hh,x]
  · nlinarith only [skew_corner a₀ c₀ ac (show 1/2 ≤ 1-s by linarith),v]

/-! Area additivity on either end face of the cube. -/

abbrev Plane := Fin 2 → ℝ
def yz (q : Point) : Plane := fun k => q k.succ
def meets (B : Brick) (t : ℝ) := B.lo 0 ≤ t ∧ t ≤ B.hi 0
def faceSlice (B : Brick) (t : ℝ) : Set Plane :=
  if meets B t then Icc (yz B.lo) (yz B.hi) else ∅

theorem face_sum {b : Fin 6 → Brick} (H : Partition b) {t : ℝ} (ht : t=0 ∨ t=1) :
    (∑ i, if meets (b i) t then side (b i) 1 * side (b i) 2 else 0) = 1 := by
  have cov : (⋃ i, faceSlice (b i) t) = Icc (0 : Plane) 1 := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      unfold faceSlice at hi
      split at hi
      · exact ⟨fun k => (H.good i k.succ).1.trans (hi.1 k),
               fun k => (hi.2 k).trans (H.good i k.succ).2.2⟩
      · exact False.elim hi
    · rintro ⟨a,c⟩
      let q : Point := Fin.cons t p
      have qin : q ∈ Icc (0 : Point) 1 := by
        constructor
        · intro k
          refine Fin.cases (motive := fun k => 0 ≤ q k) ?_ (fun n => a n) k
          change 0 ≤ t
          rcases ht with rfl|rfl <;> norm_num
        · intro k
          refine Fin.cases (motive := fun k => q k ≤ 1) ?_ (fun n => c n) k
          change t ≤ 1
          rcases ht with rfl|rfl <;> norm_num
      obtain ⟨i,hi⟩ := H.cover q qin
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [faceSlice, if_pos (show meets (b i) t from ⟨hi.1 0, hi.2 0⟩)]
      exact ⟨fun k => hi.1 k.succ, fun k => hi.2 k.succ⟩
  have ad : Pairwise (fun i j => AEDisjoint volume (faceSlice (b i) t) (faceSlice (b j) t)) := by
    intro i j ne
    unfold faceSlice
    split_ifs with h g g
    all_goals first | exact disjoint_bot_right.aedisjoint | exact disjoint_bot_left.aedisjoint | skip
    obtain ⟨k,hk⟩ := H.apart i j ne
    have d : ∃ k : Fin 2, (b i).hi k.succ ≤ (b j).lo k.succ ∨
        (b j).hi k.succ ≤ (b i).lo k.succ := by
      revert hk
      refine Fin.cases ?_ (fun n hn => ⟨n,hn⟩) k
      have gi := H.good i 0
      have gj := H.good j 0
      rcases h with ⟨a₀,a₁⟩
      rcases g with ⟨b₀,b₁⟩
      rcases gi with ⟨_,_,_⟩
      rcases gj with ⟨_,_,_⟩
      rcases ht with rfl|rfl <;> rintro (z|z) <;> exfalso <;> linarith
    let op (m : Fin 6) : Set Plane := univ.pi (fun n => Ioo ((b m).lo n.succ) ((b m).hi n.succ))
    have oe (m : Fin 6) : op m =ᵐ[volume] Icc (yz (b m).lo) (yz (b m).hi) :=
      Measure.univ_pi_Ioo_ae_eq_Icc
    have od : Disjoint (op i) (op j) := by
      obtain ⟨n,hn|hn⟩ := d <;> apply Set.disjoint_left.mpr <;> intro p a c
      · exact (not_lt_of_ge hn) ((c n (mem_univ _)).1.trans (a n (mem_univ _)).2)
      · exact (not_lt_of_ge hn) ((a n (mem_univ _)).1.trans (c n (mem_univ _)).2)
    exact od.aedisjoint.congr (oe i).symm (oe j).symm
  have measurable (i : Fin 6) : MeasurableSet (faceSlice (b i) t) := by
    unfold faceSlice
    split <;> simp
  have m := measure_iUnion₀ ad (fun i => (measurable i).nullMeasurableSet)
  rw [cov,tsum_fintype] at m
  have top (i : Fin 6) : volume (faceSlice (b i) t) ≠ ⊤ := by
    unfold faceSlice
    split
    · exact isCompact_Icc.measure_ne_top
    · simp
  have rat (i : Fin 6) : (volume (faceSlice (b i) t)).toReal =
      if meets (b i) t then side (b i) 1*side (b i) 2 else 0 := by
    unfold faceSlice
    split
    · rw [Real.volume_Icc_pi_toReal (a := yz (b i).lo) (b := yz (b i).hi) (fun k => (H.good i k.succ).2.1.le),Fin.prod_univ_two]
      rfl
    · simp
  have mr := congrArg ENNReal.toReal m
  rw [ENNReal.toReal_sum (fun i _ => top i), Real.volume_Icc_pi_toReal (zero_le_one : (0 : Plane) ≤ 1)] at mr
  simpa only [rat,Pi.one_apply,Pi.zero_apply,sub_zero,Finset.prod_const_one] using mr.symm

/-! The two layouts with parallel contained cube edges, allowing unequal splits on the end faces. -/

def diagonal (u v l r p q : ℝ) : Fin 6 → Brick :=
  ![box 0 1 0 u 0 l,
    box 0 1 v 1 r 1,
    box 0 p u 1 0 r,
    box p 1 u 1 0 r,
    box 0 q 0 v l 1,
    box q 1 0 v l 1]

theorem diagonal_bound {u v l r p q : ℝ}
    (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (H : Partition (diagonal u v l r p q)) : ∃ i, 7/8 ≤ area (diagonal u v l r p q i) := by
  by_contra! bad
  rcases hu with ⟨u₀,u₁⟩
  rcases hv with ⟨v₀,v₁⟩
  rcases hl with ⟨l₀,l₁⟩
  rcases hr with ⟨r₀,r₁⟩
  rcases hp with ⟨p₀,p₁⟩
  rcases hq with ⟨q₀,q₁⟩
  have h0 := bad 0
  change area (box 0 1 0 u 0 l) < 7/8 at h0
  have h1 := bad 1
  change area (box 0 1 v 1 r 1) < 7/8 at h1
  have h2 := bad 2
  change area (box 0 p u 1 0 r) < 7/8 at h2
  have h3 := bad 3
  change area (box p 1 u 1 0 r) < 7/8 at h3
  have h4 := bad 4
  change area (box 0 q 0 v l 1) < 7/8 at h4
  have h5 := bad 5
  change area (box q 1 0 v l 1) < 7/8 at h5
  norm_num [area,faces,side,box,u₀,u₁,v₀,v₁,l₀,l₁,r₀,r₁,p₀,p₁,q₀,q₁] at h0 h1 h2 h3 h4 h5
  have volEq := sum_volume H
  norm_num [Fin.sum_univ_succ,vol,Fin.prod_univ_succ,side,diagonal,box,Matrix.cons_val] at volEq
  rcases four_cut (u:=u) (v:=v) (l:=l) (r:=r) (by nlinarith only [volEq]) with e | e
  · subst v
    rcases le_total (1/2 : ℝ) u with hu | hu
    · rcases strip_bound u l q hu with j | j | j
      · linarith only [j,h0]
      · unfold ca at j; nlinarith only [j,h4]
      · unfold ca at j; nlinarith only [j,h5]
    · rcases strip_bound (1-u) (1-r) p (by linarith) with j | j | j
      · linarith only [j,h1]
      · unfold ca at j; nlinarith only [j,h2]
      · unfold ca at j; nlinarith only [j,h3]
  · subst r
    rcases le_total (1/2 : ℝ) l with hl | hl
    · rcases strip_bound l u p hl with j | j | j
      · linarith only [j,h0]
      · unfold ca at j; nlinarith only [j,h2]
      · unfold ca at j; nlinarith only [j,h3]
    · rcases strip_bound (1-l) (1-v) q (by linarith) with j | j | j
      · linarith only [j,h1]
      · unfold ca at j; nlinarith only [j,h4]
      · unfold ca at j; nlinarith only [j,h5]

def adjacent (u v V l r p q : ℝ) : Fin 6 → Brick :=
  ![box 0 1 0 u 0 l,
    box 0 1 u 1 0 r,
    box 0 p 0 v l 1,
    box p 1 0 V l 1,
    box 0 q v 1 r 1,
    box q 1 V 1 r 1]

theorem adjacent_bound {u v V l r p q : ℝ}
    (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (hV : V ∈ Ioo 0 1) (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (H : Partition (adjacent u v V l r p q)) : ∃ i, 7/8 ≤ area (adjacent u v V l r p q i) := by
  by_contra! bad
  rcases hu with ⟨u₀,u₁⟩
  rcases hv with ⟨v₀,v₁⟩
  rcases hV with ⟨V₀,V₁⟩
  rcases hl with ⟨l₀,l₁⟩
  rcases hr with ⟨r₀,r₁⟩
  rcases hp with ⟨p₀,p₁⟩
  rcases hq with ⟨q₀,q₁⟩
  have h0 := bad 0
  change area (box 0 1 0 u 0 l) < 7/8 at h0
  have h1 := bad 1
  change area (box 0 1 u 1 0 r) < 7/8 at h1
  have h2 := bad 2
  change area (box 0 p 0 v l 1) < 7/8 at h2
  have h3 := bad 3
  change area (box p 1 0 V l 1) < 7/8 at h3
  have h4 := bad 4
  change area (box 0 q v 1 r 1) < 7/8 at h4
  have h5 := bad 5
  change area (box q 1 V 1 r 1) < 7/8 at h5
  norm_num [area,faces,side,box,u₀,u₁,v₀,v₁,V₀,V₁,l₀,l₁,r₀,r₁,p₀,p₁,q₀,q₁] at h0 h1 h2 h3 h4 h5
  by_cases height : l=r
  · subst r
    have ht : 5/8 < 1-l := by rcases le_total (1/2:ℝ) u with h|h <;> linarith
    have center : ![(1/2 : ℝ),1/2,1] ∈ Icc (0:Point) 1 := by
      constructor <;> intro k <;> fin_cases k <;> norm_num [Matrix.cons_val]
    obtain ⟨i,hi⟩ := H.cover _ center
    fin_cases i
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box 0 1 0 u 0 l) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      linarith
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box 0 1 u 1 0 l) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      linarith
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box 0 p 0 v l 1) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      nlinarith only [h2,long_corner (show 1/2 ≤ p by linarith) (show 1/2 ≤ v by linarith) ht]
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box p 1 0 V l 1) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      nlinarith only [h3,long_corner (show 1/2 ≤ (1-p) by linarith) (show 1/2 ≤ V by linarith) ht]
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box 0 q v 1 l 1) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      nlinarith only [h4,long_corner (show 1/2 ≤ q by linarith) (show 1/2 ≤ (1-v) by linarith) ht]
    · change ![(1/2:ℝ),1/2,1] ∈ carrier (box q 1 V 1 l 1) at hi
      rcases box_mem.mp hi with ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩
      norm_num [Matrix.cons_val] at g₀ g₁ g₂ g₃ g₄ g₅
      nlinarith only [h5,long_corner (show 1/2 ≤ (1-q) by linarith) (show 1/2 ≤ (1-V) by linarith) ht]
  have f₀ := face_sum H (Or.inl rfl : (0:ℝ)=0 ∨ (0:ℝ)=1)
  have f₁ := face_sum H (Or.inr rfl : (1:ℝ)=0 ∨ (1:ℝ)=1)
  norm_num [Fin.sum_univ_succ,meets,side,adjacent,box,Matrix.cons_val,
    not_le.mpr p₀,not_le.mpr q₀,not_le.mpr p₁,not_le.mpr q₁,p₀.le,q₀.le,p₁.le,q₁.le] at f₀ f₁
  have uv := (four_cut (u:=u) (v:=v) (l:=l) (r:=r) (by nlinarith only [f₀])).resolve_right height
  have uV := (four_cut (u:=u) (v:=V) (l:=l) (r:=r) (by nlinarith only [f₁])).resolve_right height
  subst v
  subst V
  rcases le_total (1/2:ℝ) u with hw|hw
  · rcases strip_bound u l p hw with j | j | j
    · linarith only [j,h0]
    · unfold ca at j; nlinarith only [j,h2]
    · unfold ca at j; nlinarith only [j,h3]
  · rcases strip_bound (1-u) r q (by linarith) with j | j | j
    · linarith only [j,h1]
    · unfold ca at j; nlinarith only [j,h4]
    · unfold ca at j; nlinarith only [j,h5]

/-! Cube symmetries, the explicit remaining endpoint-classification statement and the conditional sharp minimum. -/

def reflectCoord (flip : Bool) (x : ℝ) := if flip then 1-x else x

def moved (s : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool) (B : Brick) : Brick where
  lo k := if f k then 1-B.hi (s k) else B.lo (s k)
  hi k := if f k then 1-B.lo (s k) else B.hi (s k)

theorem area_moved (s : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool) (B : Brick) :
    area (moved s f B) = area B := by
  have se (k) : side (moved s f B) k = side B (s k) := by
    cases e : f k <;> simp [side,moved,e]
  have fe (k) : faces (moved s f B) k = faces B (s k) := by
    have a : 0 < 1-B.hi (s k) ↔ B.hi (s k)<1 := by constructor <;> intro h <;> linarith
    have b : 1-B.lo (s k)<1 ↔ 0<B.lo (s k) := by constructor <;> intro h <;> linarith
    cases e : f k <;> simp [faces,moved,e,a,b,add_comm]
  simp only [area,se,fe]
  have h01 : s 0 ≠ s 1 := s.injective.ne (by decide)
  have h02 : s 0 ≠ s 2 := s.injective.ne (by decide)
  have h12 : s 1 ≠ s 2 := s.injective.ne (by decide)
  have choices (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by fin_cases k <;> decide
  rcases choices (s 0) with a | a | a <;>
    rcases choices (s 1) with b | b | b <;>
    rcases choices (s 2) with c | c | c <;>
    simp only [a,b,c] at h01 h02 h12 ⊢ <;> first | contradiction | ring

theorem partition_moved {b : Fin 6 → Brick} (H : Partition b) (π : Equiv.Perm (Fin 6))
    (s : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool) :
    Partition (fun i => moved s f (b (π i))) := by
  constructor
  · intro i k
    obtain ⟨a,c,d⟩ := H.good (π i) (s k)
    cases e : f k
    · simpa [moved,e] using And.intro a (And.intro c d)
    · simp only [moved,e, ↓reduceIte]
      exact ⟨by linarith,by linarith,by linarith⟩
  · intro i j ne
    obtain ⟨k,hk⟩ := H.apart _ _ (π.injective.ne ne)
    refine ⟨s.symm k,?_⟩
    cases e : f (s.symm k) <;> simp [moved,e] <;>
      rcases hk with h|h <;> first | exact Or.inl h | exact Or.inr h | left; linarith | right; linarith
  · intro p hp
    let q : Point := fun j => reflectCoord (f (s.symm j)) (p (s.symm j))
    have qin : q ∈ Icc (0:Point) 1 := by
      constructor <;> intro j <;>
        have a : 0 ≤ p (s.symm j) := hp.1 _ <;>
        have c : p (s.symm j) ≤ 1 := hp.2 _ <;>
        cases e : f (s.symm j) <;> simp [q,reflectCoord,e] <;> linarith
    obtain ⟨i,hi⟩ := H.cover _ qin
    refine ⟨π.symm i,?_⟩
    rw [π.apply_symm_apply]
    have lr (k : Fin 3) : (moved s f (b i)).lo k ≤ p k ∧ p k ≤ (moved s f (b i)).hi k := by
      have a := hi.1 (s k)
      have c := hi.2 (s k)
      cases e : f k <;> simp [moved,q,reflectCoord,e] at a c ⊢ <;> constructor <;> linarith
    exact ⟨fun k => (lr k).1,fun k => (lr k).2⟩

inductive Normal : (Fin 6 → Brick) → Prop where
  | diag {u v l r p q : ℝ} :
      u ∈ Ioo 0 1 → v ∈ Ioo 0 1 → l ∈ Ioo 0 1 → r ∈ Ioo 0 1 → p ∈ Ioo 0 1 → q ∈ Ioo 0 1 →
      Normal (diagonal u v l r p q)
  | adj {u v V l r p q : ℝ} :
      u ∈ Ioo 0 1 → v ∈ Ioo 0 1 → V ∈ Ioo 0 1 → l ∈ Ioo 0 1 → r ∈ Ioo 0 1 →
      p ∈ Ioo 0 1 → q ∈ Ioo 0 1 → Normal (adjacent u v V l r p q)
  | skew {a c d p q s : ℝ} :
      a ∈ Ioo 0 1 → c ∈ Ioo 0 1 → d ∈ Ioo 0 1 → p ∈ Ioo 0 1 → q ∈ Ioo 0 1 → s ∈ Ioo 0 1 →
      Normal (skewLayout a c d p q s)

theorem normal_bound {b : Fin 6 → Brick} (h : Normal b) (H : Partition b) :
    ∃ i, 7/8 ≤ area (b i) := by
  cases h
  · apply diagonal_bound <;> assumption
  · apply adjacent_bound <;> assumption
  · apply skew_layout_bound <;> assumption

/-- The remaining geometric input: order the pieces, permute the coordinates
    and reflect coordinate intervals to obtain one of the three explicit endpoint tables. -/
def Normalization : Prop := ∀ b : Fin 6 → Brick, Partition b →
  (∑ i, flag (vertices (b i)=1)) = 4 → (∑ i, flag (vertices (b i)=2)) = 2 →
  ∃ (π : Equiv.Perm (Fin 6)) (s : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
    Normal (fun i => moved s f (b (π i)))

theorem bound_of_normalization (N : Normalization) : Bound := by
  apply bound_iff_two_edge.mpr
  intro b H h₁ h₂
  obtain ⟨π,s,f,hn⟩ := N b H h₁ h₂
  obtain ⟨i,h⟩ := normal_bound hn (partition_moved H π s f)
  exact ⟨π i,by simpa [area_moved] using h⟩

def feasible := {t : ℝ | ∃ b : Fin 6 → Brick, Partition b ∧ ∀ i, area (b i) ≤ t}

theorem sharp_of_normalization (N : Normalization) : IsLeast feasible (7/8) := by
  refine ⟨⟨witness,witness_partition,fun i => (witness_data i).1.le⟩,?_⟩
  rintro t ⟨b,H,h⟩
  obtain ⟨i,hi⟩ := bound_of_normalization N b H
  exact hi.trans (h i)

#print axioms sum_volume
#print axioms corner_owner
#print axioms vertex_census
#print axioms midpoint_census
#print axioms two_edge_census
#print axioms bound_iff_two_edge
#print axioms bound_iff_balanced
#print axioms all_anchored
#print axioms edge_split
#print axioms witness_partition
#print axioms witness_data
#print axioms skew_layout_bound
#print axioms diagonal_bound
#print axioms adjacent_bound
#print axioms area_moved
#print axioms partition_moved
#print axioms normal_bound
#print axioms bound_of_normalization
#print axioms sharp_of_normalization
end Audit1087
