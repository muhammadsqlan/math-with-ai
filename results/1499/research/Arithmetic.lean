import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- The final algebra in the film. PROOF.md derives these hypotheses on any
actual odd board. The separate independent end-to-end check is recorded in the
private review entry. -/
namespace PeaceableQueensFilm

theorem parity_rule {v d : ℝ}
    (hv : v ≤ 1)
    (hm : v ≤ (10 + 2 * Real.sqrt (1 - v)) * d - 8 * d^2) :
    9*v-1 ≤ 80*d := by
  have hs : Real.sqrt (1-v)^2 = 1-v := Real.sq_sqrt (sub_nonneg.mpr hv)
  nlinarith only [hm,hs,sq_nonneg (Real.sqrt (1-v) - 8*d)]

theorem reviewed_bound {a v u d : ℝ}
    (hu : 0 ≤ u)
    (hpar : 9*v-1 ≤ 80*d)
    (hodd : 8*a ≤ v+u^2-d)
    (himb : 8*a ≤ v+u^2-u)
    (hvar : v ≤ 1-u^2/4)
    (hend : a*(8+2*u^2) ≤ v) :
    a ≤ 11357/100000 := by
  by_cases hs : u ≤ 1/10
  · have hsq := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1/10+u by linarith)
    nlinarith only [hpar,hodd,hvar,hsq]
  · have hlo : 1/10 ≤ u := le_of_lt (lt_of_not_ge hs)
    by_cases hm : u ≤ 1/2
    · have hf : 0 ≤ 1-3*(u+1/10)/4 := by linarith
      have hp := mul_nonneg (sub_nonneg.mpr hlo) hf
      nlinarith only [himb,hvar,hp]
    · have hl : 1/2 ≤ u := le_of_lt (lt_of_not_ge hm)
      have hsq := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ u+1/2 by linarith)
      have hpos : 0 < 8+2*u^2 := by nlinarith only [sq_nonneg u]
      by_contra! hg
      have hp := mul_pos (sub_pos.mpr hg) hpos
      nlinarith only [hp,hend,hvar,hsq]

#print axioms parity_rule
#print axioms reviewed_bound
end PeaceableQueensFilm
