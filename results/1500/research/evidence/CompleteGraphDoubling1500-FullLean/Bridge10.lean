import Graph
import SAT10
set_option maxHeartbeats 0
open scoped BigOperators
namespace Doubled1500
theorem bridge10none (g : Graph 10) (h : NoDoubling g) (hs : StrictMono (deg g.r)) : False := by
  let e : BitVec 45 := BitVec.ofBoolListLE [decide (0 < g.r 0 1), decide (0 < g.r 0 2), decide (0 < g.r 0 3), decide (0 < g.r 0 4), decide (0 < g.r 0 5), decide (0 < g.r 0 6), decide (0 < g.r 0 7), decide (0 < g.r 0 8), decide (0 < g.r 0 9), decide (0 < g.r 1 2), decide (0 < g.r 1 3), decide (0 < g.r 1 4), decide (0 < g.r 1 5), decide (0 < g.r 1 6), decide (0 < g.r 1 7), decide (0 < g.r 1 8), decide (0 < g.r 1 9), decide (0 < g.r 2 3), decide (0 < g.r 2 4), decide (0 < g.r 2 5), decide (0 < g.r 2 6), decide (0 < g.r 2 7), decide (0 < g.r 2 8), decide (0 < g.r 2 9), decide (0 < g.r 3 4), decide (0 < g.r 3 5), decide (0 < g.r 3 6), decide (0 < g.r 3 7), decide (0 < g.r 3 8), decide (0 < g.r 3 9), decide (0 < g.r 4 5), decide (0 < g.r 4 6), decide (0 < g.r 4 7), decide (0 < g.r 4 8), decide (0 < g.r 4 9), decide (0 < g.r 5 6), decide (0 < g.r 5 7), decide (0 < g.r 5 8), decide (0 < g.r 5 9), decide (0 < g.r 6 7), decide (0 < g.r 6 8), decide (0 < g.r 6 9), decide (0 < g.r 7 8), decide (0 < g.r 7 9), decide (0 < g.r 8 9)]
  have be0_1 : (e.getLsbD 0) = decide (0 < g.r 0 1) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_1 : g.r 0 1 + g.b 0 1 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 1
  have red0_1 : g.r 0 1 = (if (e.getLsbD 0) then 1 else 0) := by
    rw [be0_1]
    by_cases hp : 0 < g.r 0 1 <;> simp [hp] <;> omega
  have be0_2 : (e.getLsbD 1) = decide (0 < g.r 0 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_2 : g.r 0 2 + g.b 0 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 2
  have red0_2 : g.r 0 2 = (if (e.getLsbD 1) then 1 else 0) := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2 <;> simp [hp] <;> omega
  have be0_3 : (e.getLsbD 2) = decide (0 < g.r 0 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_3 : g.r 0 3 + g.b 0 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 3
  have red0_3 : g.r 0 3 = (if (e.getLsbD 2) then 1 else 0) := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3 <;> simp [hp] <;> omega
  have be0_4 : (e.getLsbD 3) = decide (0 < g.r 0 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_4 : g.r 0 4 + g.b 0 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 4
  have red0_4 : g.r 0 4 = (if (e.getLsbD 3) then 1 else 0) := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4 <;> simp [hp] <;> omega
  have be0_5 : (e.getLsbD 4) = decide (0 < g.r 0 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_5 : g.r 0 5 + g.b 0 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 5
  have red0_5 : g.r 0 5 = (if (e.getLsbD 4) then 1 else 0) := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5 <;> simp [hp] <;> omega
  have be0_6 : (e.getLsbD 5) = decide (0 < g.r 0 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_6 : g.r 0 6 + g.b 0 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 6
  have red0_6 : g.r 0 6 = (if (e.getLsbD 5) then 1 else 0) := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6 <;> simp [hp] <;> omega
  have be0_7 : (e.getLsbD 6) = decide (0 < g.r 0 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_7 : g.r 0 7 + g.b 0 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 7
  have red0_7 : g.r 0 7 = (if (e.getLsbD 6) then 1 else 0) := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7 <;> simp [hp] <;> omega
  have be0_8 : (e.getLsbD 7) = decide (0 < g.r 0 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_8 : g.r 0 8 + g.b 0 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 8
  have red0_8 : g.r 0 8 = (if (e.getLsbD 7) then 1 else 0) := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8 <;> simp [hp] <;> omega
  have be0_9 : (e.getLsbD 8) = decide (0 < g.r 0 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_9 : g.r 0 9 + g.b 0 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 9
  have red0_9 : g.r 0 9 = (if (e.getLsbD 8) then 1 else 0) := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9 <;> simp [hp] <;> omega
  have be1_2 : (e.getLsbD 9) = decide (0 < g.r 1 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_2 : g.r 1 2 + g.b 1 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 2
  have red1_2 : g.r 1 2 = (if (e.getLsbD 9) then 1 else 0) := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2 <;> simp [hp] <;> omega
  have be1_3 : (e.getLsbD 10) = decide (0 < g.r 1 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_3 : g.r 1 3 + g.b 1 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 3
  have red1_3 : g.r 1 3 = (if (e.getLsbD 10) then 1 else 0) := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3 <;> simp [hp] <;> omega
  have be1_4 : (e.getLsbD 11) = decide (0 < g.r 1 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_4 : g.r 1 4 + g.b 1 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 4
  have red1_4 : g.r 1 4 = (if (e.getLsbD 11) then 1 else 0) := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4 <;> simp [hp] <;> omega
  have be1_5 : (e.getLsbD 12) = decide (0 < g.r 1 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_5 : g.r 1 5 + g.b 1 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 5
  have red1_5 : g.r 1 5 = (if (e.getLsbD 12) then 1 else 0) := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5 <;> simp [hp] <;> omega
  have be1_6 : (e.getLsbD 13) = decide (0 < g.r 1 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_6 : g.r 1 6 + g.b 1 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 6
  have red1_6 : g.r 1 6 = (if (e.getLsbD 13) then 1 else 0) := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6 <;> simp [hp] <;> omega
  have be1_7 : (e.getLsbD 14) = decide (0 < g.r 1 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_7 : g.r 1 7 + g.b 1 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 7
  have red1_7 : g.r 1 7 = (if (e.getLsbD 14) then 1 else 0) := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7 <;> simp [hp] <;> omega
  have be1_8 : (e.getLsbD 15) = decide (0 < g.r 1 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_8 : g.r 1 8 + g.b 1 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 8
  have red1_8 : g.r 1 8 = (if (e.getLsbD 15) then 1 else 0) := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8 <;> simp [hp] <;> omega
  have be1_9 : (e.getLsbD 16) = decide (0 < g.r 1 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_9 : g.r 1 9 + g.b 1 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 9
  have red1_9 : g.r 1 9 = (if (e.getLsbD 16) then 1 else 0) := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9 <;> simp [hp] <;> omega
  have be2_3 : (e.getLsbD 17) = decide (0 < g.r 2 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_3 : g.r 2 3 + g.b 2 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 3
  have red2_3 : g.r 2 3 = (if (e.getLsbD 17) then 1 else 0) := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3 <;> simp [hp] <;> omega
  have be2_4 : (e.getLsbD 18) = decide (0 < g.r 2 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_4 : g.r 2 4 + g.b 2 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 4
  have red2_4 : g.r 2 4 = (if (e.getLsbD 18) then 1 else 0) := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4 <;> simp [hp] <;> omega
  have be2_5 : (e.getLsbD 19) = decide (0 < g.r 2 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_5 : g.r 2 5 + g.b 2 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 5
  have red2_5 : g.r 2 5 = (if (e.getLsbD 19) then 1 else 0) := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5 <;> simp [hp] <;> omega
  have be2_6 : (e.getLsbD 20) = decide (0 < g.r 2 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_6 : g.r 2 6 + g.b 2 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 6
  have red2_6 : g.r 2 6 = (if (e.getLsbD 20) then 1 else 0) := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6 <;> simp [hp] <;> omega
  have be2_7 : (e.getLsbD 21) = decide (0 < g.r 2 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_7 : g.r 2 7 + g.b 2 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 7
  have red2_7 : g.r 2 7 = (if (e.getLsbD 21) then 1 else 0) := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7 <;> simp [hp] <;> omega
  have be2_8 : (e.getLsbD 22) = decide (0 < g.r 2 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_8 : g.r 2 8 + g.b 2 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 8
  have red2_8 : g.r 2 8 = (if (e.getLsbD 22) then 1 else 0) := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8 <;> simp [hp] <;> omega
  have be2_9 : (e.getLsbD 23) = decide (0 < g.r 2 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_9 : g.r 2 9 + g.b 2 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 9
  have red2_9 : g.r 2 9 = (if (e.getLsbD 23) then 1 else 0) := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9 <;> simp [hp] <;> omega
  have be3_4 : (e.getLsbD 24) = decide (0 < g.r 3 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_4 : g.r 3 4 + g.b 3 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 4
  have red3_4 : g.r 3 4 = (if (e.getLsbD 24) then 1 else 0) := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4 <;> simp [hp] <;> omega
  have be3_5 : (e.getLsbD 25) = decide (0 < g.r 3 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_5 : g.r 3 5 + g.b 3 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 5
  have red3_5 : g.r 3 5 = (if (e.getLsbD 25) then 1 else 0) := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5 <;> simp [hp] <;> omega
  have be3_6 : (e.getLsbD 26) = decide (0 < g.r 3 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_6 : g.r 3 6 + g.b 3 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 6
  have red3_6 : g.r 3 6 = (if (e.getLsbD 26) then 1 else 0) := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6 <;> simp [hp] <;> omega
  have be3_7 : (e.getLsbD 27) = decide (0 < g.r 3 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_7 : g.r 3 7 + g.b 3 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 7
  have red3_7 : g.r 3 7 = (if (e.getLsbD 27) then 1 else 0) := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7 <;> simp [hp] <;> omega
  have be3_8 : (e.getLsbD 28) = decide (0 < g.r 3 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_8 : g.r 3 8 + g.b 3 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 8
  have red3_8 : g.r 3 8 = (if (e.getLsbD 28) then 1 else 0) := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8 <;> simp [hp] <;> omega
  have be3_9 : (e.getLsbD 29) = decide (0 < g.r 3 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_9 : g.r 3 9 + g.b 3 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 9
  have red3_9 : g.r 3 9 = (if (e.getLsbD 29) then 1 else 0) := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9 <;> simp [hp] <;> omega
  have be4_5 : (e.getLsbD 30) = decide (0 < g.r 4 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_5 : g.r 4 5 + g.b 4 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 5
  have red4_5 : g.r 4 5 = (if (e.getLsbD 30) then 1 else 0) := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5 <;> simp [hp] <;> omega
  have be4_6 : (e.getLsbD 31) = decide (0 < g.r 4 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_6 : g.r 4 6 + g.b 4 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 6
  have red4_6 : g.r 4 6 = (if (e.getLsbD 31) then 1 else 0) := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6 <;> simp [hp] <;> omega
  have be4_7 : (e.getLsbD 32) = decide (0 < g.r 4 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_7 : g.r 4 7 + g.b 4 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 7
  have red4_7 : g.r 4 7 = (if (e.getLsbD 32) then 1 else 0) := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7 <;> simp [hp] <;> omega
  have be4_8 : (e.getLsbD 33) = decide (0 < g.r 4 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_8 : g.r 4 8 + g.b 4 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 8
  have red4_8 : g.r 4 8 = (if (e.getLsbD 33) then 1 else 0) := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8 <;> simp [hp] <;> omega
  have be4_9 : (e.getLsbD 34) = decide (0 < g.r 4 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_9 : g.r 4 9 + g.b 4 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 9
  have red4_9 : g.r 4 9 = (if (e.getLsbD 34) then 1 else 0) := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9 <;> simp [hp] <;> omega
  have be5_6 : (e.getLsbD 35) = decide (0 < g.r 5 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_6 : g.r 5 6 + g.b 5 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 6
  have red5_6 : g.r 5 6 = (if (e.getLsbD 35) then 1 else 0) := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6 <;> simp [hp] <;> omega
  have be5_7 : (e.getLsbD 36) = decide (0 < g.r 5 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_7 : g.r 5 7 + g.b 5 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 7
  have red5_7 : g.r 5 7 = (if (e.getLsbD 36) then 1 else 0) := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7 <;> simp [hp] <;> omega
  have be5_8 : (e.getLsbD 37) = decide (0 < g.r 5 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_8 : g.r 5 8 + g.b 5 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 8
  have red5_8 : g.r 5 8 = (if (e.getLsbD 37) then 1 else 0) := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8 <;> simp [hp] <;> omega
  have be5_9 : (e.getLsbD 38) = decide (0 < g.r 5 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_9 : g.r 5 9 + g.b 5 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 9
  have red5_9 : g.r 5 9 = (if (e.getLsbD 38) then 1 else 0) := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9 <;> simp [hp] <;> omega
  have be6_7 : (e.getLsbD 39) = decide (0 < g.r 6 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_7 : g.r 6 7 + g.b 6 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 7
  have red6_7 : g.r 6 7 = (if (e.getLsbD 39) then 1 else 0) := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7 <;> simp [hp] <;> omega
  have be6_8 : (e.getLsbD 40) = decide (0 < g.r 6 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_8 : g.r 6 8 + g.b 6 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 8
  have red6_8 : g.r 6 8 = (if (e.getLsbD 40) then 1 else 0) := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8 <;> simp [hp] <;> omega
  have be6_9 : (e.getLsbD 41) = decide (0 < g.r 6 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_9 : g.r 6 9 + g.b 6 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 9
  have red6_9 : g.r 6 9 = (if (e.getLsbD 41) then 1 else 0) := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9 <;> simp [hp] <;> omega
  have be7_8 : (e.getLsbD 42) = decide (0 < g.r 7 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_8 : g.r 7 8 + g.b 7 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 8
  have red7_8 : g.r 7 8 = (if (e.getLsbD 42) then 1 else 0) := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8 <;> simp [hp] <;> omega
  have be7_9 : (e.getLsbD 43) = decide (0 < g.r 7 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_9 : g.r 7 9 + g.b 7 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 9
  have red7_9 : g.r 7 9 = (if (e.getLsbD 43) then 1 else 0) := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9 <;> simp [hp] <;> omega
  have be8_9 : (e.getLsbD 44) = decide (0 < g.r 8 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot8_9 : g.r 8 9 + g.b 8 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (8 : Fin 10) 9
  have red8_9 : g.r 8 9 = (if (e.getLsbD 44) then 1 else 0) := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9 <;> simp [hp] <;> omega
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0)
  have rd0 : BitVec.ofNat 4 (deg g.r 0) = d0 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 0 0 + (g.r 0 1 + (g.r 0 2 + (g.r 0 3 + (g.r 0 4 + (g.r 0 5 + (g.r 0 6 + (g.r 0 7 + (g.r 0 8 + (g.r 0 9 + (0))))))))))) = _
    simp only [g.rdiag, red0_1, red0_2, red0_3, red0_4, red0_5, red0_6, red0_7, red0_8, red0_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d0]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum0 : deg g.r 0 + deg g.b 0 = 9 := by
    exact degree_total_none g h 0
  have rh0 : deg g.r 0 < 16 := by omega
  have bh0 : deg g.b 0 < 16 := by omega
  have bd0 : (9 : BitVec 4) - d0 = BitVec.ofNat 4 (deg g.b 0) := by
    rw [← rd0]
    exact total_blue_bitvec sum0
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0)
  have rd1 : BitVec.ofNat 4 (deg g.r 1) = d1 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 1 0 + (g.r 1 1 + (g.r 1 2 + (g.r 1 3 + (g.r 1 4 + (g.r 1 5 + (g.r 1 6 + (g.r 1 7 + (g.r 1 8 + (g.r 1 9 + (0))))))))))) = _
    simp only [g.rsym 1 0, red0_1, g.rdiag, red1_2, red1_3, red1_4, red1_5, red1_6, red1_7, red1_8, red1_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d1]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum1 : deg g.r 1 + deg g.b 1 = 9 := by
    exact degree_total_none g h 1
  have rh1 : deg g.r 1 < 16 := by omega
  have bh1 : deg g.b 1 < 16 := by omega
  have bd1 : (9 : BitVec 4) - d1 = BitVec.ofNat 4 (deg g.b 1) := by
    rw [← rd1]
    exact total_blue_bitvec sum1
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  have rd2 : BitVec.ofNat 4 (deg g.r 2) = d2 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 2 0 + (g.r 2 1 + (g.r 2 2 + (g.r 2 3 + (g.r 2 4 + (g.r 2 5 + (g.r 2 6 + (g.r 2 7 + (g.r 2 8 + (g.r 2 9 + (0))))))))))) = _
    simp only [g.rsym 2 0, red0_2, g.rsym 2 1, red1_2, g.rdiag, red2_3, red2_4, red2_5, red2_6, red2_7, red2_8, red2_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d2]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum2 : deg g.r 2 + deg g.b 2 = 9 := by
    exact degree_total_none g h 2
  have rh2 : deg g.r 2 < 16 := by omega
  have bh2 : deg g.b 2 < 16 := by omega
  have bd2 : (9 : BitVec 4) - d2 = BitVec.ofNat 4 (deg g.b 2) := by
    rw [← rd2]
    exact total_blue_bitvec sum2
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  have rd3 : BitVec.ofNat 4 (deg g.r 3) = d3 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 3 0 + (g.r 3 1 + (g.r 3 2 + (g.r 3 3 + (g.r 3 4 + (g.r 3 5 + (g.r 3 6 + (g.r 3 7 + (g.r 3 8 + (g.r 3 9 + (0))))))))))) = _
    simp only [g.rsym 3 0, red0_3, g.rsym 3 1, red1_3, g.rsym 3 2, red2_3, g.rdiag, red3_4, red3_5, red3_6, red3_7, red3_8, red3_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d3]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum3 : deg g.r 3 + deg g.b 3 = 9 := by
    exact degree_total_none g h 3
  have rh3 : deg g.r 3 < 16 := by omega
  have bh3 : deg g.b 3 < 16 := by omega
  have bd3 : (9 : BitVec 4) - d3 = BitVec.ofNat 4 (deg g.b 3) := by
    rw [← rd3]
    exact total_blue_bitvec sum3
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  have rd4 : BitVec.ofNat 4 (deg g.r 4) = d4 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 4 0 + (g.r 4 1 + (g.r 4 2 + (g.r 4 3 + (g.r 4 4 + (g.r 4 5 + (g.r 4 6 + (g.r 4 7 + (g.r 4 8 + (g.r 4 9 + (0))))))))))) = _
    simp only [g.rsym 4 0, red0_4, g.rsym 4 1, red1_4, g.rsym 4 2, red2_4, g.rsym 4 3, red3_4, g.rdiag, red4_5, red4_6, red4_7, red4_8, red4_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d4]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum4 : deg g.r 4 + deg g.b 4 = 9 := by
    exact degree_total_none g h 4
  have rh4 : deg g.r 4 < 16 := by omega
  have bh4 : deg g.b 4 < 16 := by omega
  have bd4 : (9 : BitVec 4) - d4 = BitVec.ofNat 4 (deg g.b 4) := by
    rw [← rd4]
    exact total_blue_bitvec sum4
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  have rd5 : BitVec.ofNat 4 (deg g.r 5) = d5 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 5 0 + (g.r 5 1 + (g.r 5 2 + (g.r 5 3 + (g.r 5 4 + (g.r 5 5 + (g.r 5 6 + (g.r 5 7 + (g.r 5 8 + (g.r 5 9 + (0))))))))))) = _
    simp only [g.rsym 5 0, red0_5, g.rsym 5 1, red1_5, g.rsym 5 2, red2_5, g.rsym 5 3, red3_5, g.rsym 5 4, red4_5, g.rdiag, red5_6, red5_7, red5_8, red5_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d5]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum5 : deg g.r 5 + deg g.b 5 = 9 := by
    exact degree_total_none g h 5
  have rh5 : deg g.r 5 < 16 := by omega
  have bh5 : deg g.b 5 < 16 := by omega
  have bd5 : (9 : BitVec 4) - d5 = BitVec.ofNat 4 (deg g.b 5) := by
    rw [← rd5]
    exact total_blue_bitvec sum5
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  have rd6 : BitVec.ofNat 4 (deg g.r 6) = d6 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 6 0 + (g.r 6 1 + (g.r 6 2 + (g.r 6 3 + (g.r 6 4 + (g.r 6 5 + (g.r 6 6 + (g.r 6 7 + (g.r 6 8 + (g.r 6 9 + (0))))))))))) = _
    simp only [g.rsym 6 0, red0_6, g.rsym 6 1, red1_6, g.rsym 6 2, red2_6, g.rsym 6 3, red3_6, g.rsym 6 4, red4_6, g.rsym 6 5, red5_6, g.rdiag, red6_7, red6_8, red6_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d6]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum6 : deg g.r 6 + deg g.b 6 = 9 := by
    exact degree_total_none g h 6
  have rh6 : deg g.r 6 < 16 := by omega
  have bh6 : deg g.b 6 < 16 := by omega
  have bd6 : (9 : BitVec 4) - d6 = BitVec.ofNat 4 (deg g.b 6) := by
    rw [← rd6]
    exact total_blue_bitvec sum6
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  have rd7 : BitVec.ofNat 4 (deg g.r 7) = d7 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 7 0 + (g.r 7 1 + (g.r 7 2 + (g.r 7 3 + (g.r 7 4 + (g.r 7 5 + (g.r 7 6 + (g.r 7 7 + (g.r 7 8 + (g.r 7 9 + (0))))))))))) = _
    simp only [g.rsym 7 0, red0_7, g.rsym 7 1, red1_7, g.rsym 7 2, red2_7, g.rsym 7 3, red3_7, g.rsym 7 4, red4_7, g.rsym 7 5, red5_7, g.rsym 7 6, red6_7, g.rdiag, red7_8, red7_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d7]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum7 : deg g.r 7 + deg g.b 7 = 9 := by
    exact degree_total_none g h 7
  have rh7 : deg g.r 7 < 16 := by omega
  have bh7 : deg g.b 7 < 16 := by omega
  have bd7 : (9 : BitVec 4) - d7 = BitVec.ofNat 4 (deg g.b 7) := by
    rw [← rd7]
    exact total_blue_bitvec sum7
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd8 : BitVec.ofNat 4 (deg g.r 8) = d8 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 8 0 + (g.r 8 1 + (g.r 8 2 + (g.r 8 3 + (g.r 8 4 + (g.r 8 5 + (g.r 8 6 + (g.r 8 7 + (g.r 8 8 + (g.r 8 9 + (0))))))))))) = _
    simp only [g.rsym 8 0, red0_8, g.rsym 8 1, red1_8, g.rsym 8 2, red2_8, g.rsym 8 3, red3_8, g.rsym 8 4, red4_8, g.rsym 8 5, red5_8, g.rsym 8 6, red6_8, g.rsym 8 7, red7_8, g.rdiag, red8_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d8]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum8 : deg g.r 8 + deg g.b 8 = 9 := by
    exact degree_total_none g h 8
  have rh8 : deg g.r 8 < 16 := by omega
  have bh8 : deg g.b 8 < 16 := by omega
  have bd8 : (9 : BitVec 4) - d8 = BitVec.ofNat 4 (deg g.b 8) := by
    rw [← rd8]
    exact total_blue_bitvec sum8
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd9 : BitVec.ofNat 4 (deg g.r 9) = d9 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 9 0 + (g.r 9 1 + (g.r 9 2 + (g.r 9 3 + (g.r 9 4 + (g.r 9 5 + (g.r 9 6 + (g.r 9 7 + (g.r 9 8 + (g.r 9 9 + (0))))))))))) = _
    simp only [g.rsym 9 0, red0_9, g.rsym 9 1, red1_9, g.rsym 9 2, red2_9, g.rsym 9 3, red3_9, g.rsym 9 4, red4_9, g.rsym 9 5, red5_9, g.rsym 9 6, red6_9, g.rsym 9 7, red7_9, g.rsym 9 8, red8_9, g.rdiag, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d9]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum9 : deg g.r 9 + deg g.b 9 = 9 := by
    exact degree_total_none g h 9
  have rh9 : deg g.r 9 < 16 := by omega
  have bh9 : deg g.b 9 < 16 := by omega
  have bd9 : (9 : BitVec 4) - d9 = BitVec.ofNat 4 (deg g.b 9) := by
    rw [← rd9]
    exact total_blue_bitvec sum9
  have atom0_1 : (if (e.getLsbD 0) then d0 != d1 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d1)) = true := by
    rw [be0_1]
    by_cases hp : 0 < g.r 0 1
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd1]
      exact ofNat4_ne rh0 rh1 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd1]
      exact ofNat4_ne bh0 bh1 (g.blocal _ _ (by omega))
  have atom0_2 : (if (e.getLsbD 1) then d0 != d2 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d2)) = true := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd2]
      exact ofNat4_ne rh0 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd2]
      exact ofNat4_ne bh0 bh2 (g.blocal _ _ (by omega))
  have atom0_3 : (if (e.getLsbD 2) then d0 != d3 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d3)) = true := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd3]
      exact ofNat4_ne rh0 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd3]
      exact ofNat4_ne bh0 bh3 (g.blocal _ _ (by omega))
  have atom0_4 : (if (e.getLsbD 3) then d0 != d4 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d4)) = true := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd4]
      exact ofNat4_ne rh0 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd4]
      exact ofNat4_ne bh0 bh4 (g.blocal _ _ (by omega))
  have atom0_5 : (if (e.getLsbD 4) then d0 != d5 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d5)) = true := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd5]
      exact ofNat4_ne rh0 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd5]
      exact ofNat4_ne bh0 bh5 (g.blocal _ _ (by omega))
  have atom0_6 : (if (e.getLsbD 5) then d0 != d6 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d6)) = true := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd6]
      exact ofNat4_ne rh0 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd6]
      exact ofNat4_ne bh0 bh6 (g.blocal _ _ (by omega))
  have atom0_7 : (if (e.getLsbD 6) then d0 != d7 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d7)) = true := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd7]
      exact ofNat4_ne rh0 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd7]
      exact ofNat4_ne bh0 bh7 (g.blocal _ _ (by omega))
  have atom0_8 : (if (e.getLsbD 7) then d0 != d8 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d8)) = true := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd8]
      exact ofNat4_ne rh0 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd8]
      exact ofNat4_ne bh0 bh8 (g.blocal _ _ (by omega))
  have atom0_9 : (if (e.getLsbD 8) then d0 != d9 else ((9 : BitVec 4) - d0) != ((9 : BitVec 4) - d9)) = true := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd9]
      exact ofNat4_ne rh0 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd9]
      exact ofNat4_ne bh0 bh9 (g.blocal _ _ (by omega))
  have atom1_2 : (if (e.getLsbD 9) then d1 != d2 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d2)) = true := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd2]
      exact ofNat4_ne rh1 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd2]
      exact ofNat4_ne bh1 bh2 (g.blocal _ _ (by omega))
  have atom1_3 : (if (e.getLsbD 10) then d1 != d3 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d3)) = true := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd3]
      exact ofNat4_ne rh1 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd3]
      exact ofNat4_ne bh1 bh3 (g.blocal _ _ (by omega))
  have atom1_4 : (if (e.getLsbD 11) then d1 != d4 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d4)) = true := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd4]
      exact ofNat4_ne rh1 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd4]
      exact ofNat4_ne bh1 bh4 (g.blocal _ _ (by omega))
  have atom1_5 : (if (e.getLsbD 12) then d1 != d5 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d5)) = true := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd5]
      exact ofNat4_ne rh1 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd5]
      exact ofNat4_ne bh1 bh5 (g.blocal _ _ (by omega))
  have atom1_6 : (if (e.getLsbD 13) then d1 != d6 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d6)) = true := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd6]
      exact ofNat4_ne rh1 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd6]
      exact ofNat4_ne bh1 bh6 (g.blocal _ _ (by omega))
  have atom1_7 : (if (e.getLsbD 14) then d1 != d7 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d7)) = true := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd7]
      exact ofNat4_ne rh1 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd7]
      exact ofNat4_ne bh1 bh7 (g.blocal _ _ (by omega))
  have atom1_8 : (if (e.getLsbD 15) then d1 != d8 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d8)) = true := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd8]
      exact ofNat4_ne rh1 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd8]
      exact ofNat4_ne bh1 bh8 (g.blocal _ _ (by omega))
  have atom1_9 : (if (e.getLsbD 16) then d1 != d9 else ((9 : BitVec 4) - d1) != ((9 : BitVec 4) - d9)) = true := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd9]
      exact ofNat4_ne rh1 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd9]
      exact ofNat4_ne bh1 bh9 (g.blocal _ _ (by omega))
  have atom2_3 : (if (e.getLsbD 17) then d2 != d3 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d3)) = true := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd3]
      exact ofNat4_ne rh2 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd3]
      exact ofNat4_ne bh2 bh3 (g.blocal _ _ (by omega))
  have atom2_4 : (if (e.getLsbD 18) then d2 != d4 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d4)) = true := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd4]
      exact ofNat4_ne rh2 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd4]
      exact ofNat4_ne bh2 bh4 (g.blocal _ _ (by omega))
  have atom2_5 : (if (e.getLsbD 19) then d2 != d5 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d5)) = true := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd5]
      exact ofNat4_ne rh2 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd5]
      exact ofNat4_ne bh2 bh5 (g.blocal _ _ (by omega))
  have atom2_6 : (if (e.getLsbD 20) then d2 != d6 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d6)) = true := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd6]
      exact ofNat4_ne rh2 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd6]
      exact ofNat4_ne bh2 bh6 (g.blocal _ _ (by omega))
  have atom2_7 : (if (e.getLsbD 21) then d2 != d7 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d7)) = true := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd7]
      exact ofNat4_ne rh2 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd7]
      exact ofNat4_ne bh2 bh7 (g.blocal _ _ (by omega))
  have atom2_8 : (if (e.getLsbD 22) then d2 != d8 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d8)) = true := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd8]
      exact ofNat4_ne rh2 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd8]
      exact ofNat4_ne bh2 bh8 (g.blocal _ _ (by omega))
  have atom2_9 : (if (e.getLsbD 23) then d2 != d9 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d9)) = true := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd9]
      exact ofNat4_ne rh2 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd9]
      exact ofNat4_ne bh2 bh9 (g.blocal _ _ (by omega))
  have atom3_4 : (if (e.getLsbD 24) then d3 != d4 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d4)) = true := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd4]
      exact ofNat4_ne rh3 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd4]
      exact ofNat4_ne bh3 bh4 (g.blocal _ _ (by omega))
  have atom3_5 : (if (e.getLsbD 25) then d3 != d5 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d5)) = true := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd5]
      exact ofNat4_ne rh3 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd5]
      exact ofNat4_ne bh3 bh5 (g.blocal _ _ (by omega))
  have atom3_6 : (if (e.getLsbD 26) then d3 != d6 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d6)) = true := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd6]
      exact ofNat4_ne rh3 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd6]
      exact ofNat4_ne bh3 bh6 (g.blocal _ _ (by omega))
  have atom3_7 : (if (e.getLsbD 27) then d3 != d7 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d7)) = true := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd7]
      exact ofNat4_ne rh3 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd7]
      exact ofNat4_ne bh3 bh7 (g.blocal _ _ (by omega))
  have atom3_8 : (if (e.getLsbD 28) then d3 != d8 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d8)) = true := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd8]
      exact ofNat4_ne rh3 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd8]
      exact ofNat4_ne bh3 bh8 (g.blocal _ _ (by omega))
  have atom3_9 : (if (e.getLsbD 29) then d3 != d9 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d9)) = true := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd9]
      exact ofNat4_ne rh3 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd9]
      exact ofNat4_ne bh3 bh9 (g.blocal _ _ (by omega))
  have atom4_5 : (if (e.getLsbD 30) then d4 != d5 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d5)) = true := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd5]
      exact ofNat4_ne rh4 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd5]
      exact ofNat4_ne bh4 bh5 (g.blocal _ _ (by omega))
  have atom4_6 : (if (e.getLsbD 31) then d4 != d6 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d6)) = true := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd6]
      exact ofNat4_ne rh4 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd6]
      exact ofNat4_ne bh4 bh6 (g.blocal _ _ (by omega))
  have atom4_7 : (if (e.getLsbD 32) then d4 != d7 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d7)) = true := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd7]
      exact ofNat4_ne rh4 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd7]
      exact ofNat4_ne bh4 bh7 (g.blocal _ _ (by omega))
  have atom4_8 : (if (e.getLsbD 33) then d4 != d8 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d8)) = true := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd8]
      exact ofNat4_ne rh4 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd8]
      exact ofNat4_ne bh4 bh8 (g.blocal _ _ (by omega))
  have atom4_9 : (if (e.getLsbD 34) then d4 != d9 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d9)) = true := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd9]
      exact ofNat4_ne rh4 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd9]
      exact ofNat4_ne bh4 bh9 (g.blocal _ _ (by omega))
  have atom5_6 : (if (e.getLsbD 35) then d5 != d6 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d6)) = true := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd6]
      exact ofNat4_ne rh5 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd6]
      exact ofNat4_ne bh5 bh6 (g.blocal _ _ (by omega))
  have atom5_7 : (if (e.getLsbD 36) then d5 != d7 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d7)) = true := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd7]
      exact ofNat4_ne rh5 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd7]
      exact ofNat4_ne bh5 bh7 (g.blocal _ _ (by omega))
  have atom5_8 : (if (e.getLsbD 37) then d5 != d8 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d8)) = true := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd8]
      exact ofNat4_ne rh5 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd8]
      exact ofNat4_ne bh5 bh8 (g.blocal _ _ (by omega))
  have atom5_9 : (if (e.getLsbD 38) then d5 != d9 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d9)) = true := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd9]
      exact ofNat4_ne rh5 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd9]
      exact ofNat4_ne bh5 bh9 (g.blocal _ _ (by omega))
  have atom6_7 : (if (e.getLsbD 39) then d6 != d7 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d7)) = true := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd7]
      exact ofNat4_ne rh6 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd7]
      exact ofNat4_ne bh6 bh7 (g.blocal _ _ (by omega))
  have atom6_8 : (if (e.getLsbD 40) then d6 != d8 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d8)) = true := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd8]
      exact ofNat4_ne rh6 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd8]
      exact ofNat4_ne bh6 bh8 (g.blocal _ _ (by omega))
  have atom6_9 : (if (e.getLsbD 41) then d6 != d9 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d9)) = true := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd9]
      exact ofNat4_ne rh6 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd9]
      exact ofNat4_ne bh6 bh9 (g.blocal _ _ (by omega))
  have atom7_8 : (if (e.getLsbD 42) then d7 != d8 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d8)) = true := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd8]
      exact ofNat4_ne rh7 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd8]
      exact ofNat4_ne bh7 bh8 (g.blocal _ _ (by omega))
  have atom7_9 : (if (e.getLsbD 43) then d7 != d9 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d9)) = true := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd9]
      exact ofNat4_ne rh7 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd9]
      exact ofNat4_ne bh7 bh9 (g.blocal _ _ (by omega))
  have atom8_9 : (if (e.getLsbD 44) then d8 != d9 else ((9 : BitVec 4) - d8) != ((9 : BitVec 4) - d9)) = true := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd8, ← rd9]
      exact ofNat4_ne rh8 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd8, bd9]
      exact ofNat4_ne bh8 bh9 (g.blocal _ _ (by omega))
  have order0 : decide (d0 < d1) = true := by
    rw [decide_eq_true_eq, ← rd0, ← rd1]
    exact deg_lt_bv g rh0 rh1 (hs (a := 0) (b := 1) (by decide))
  have order1 : decide (d1 < d2) = true := by
    rw [decide_eq_true_eq, ← rd1, ← rd2]
    exact deg_lt_bv g rh1 rh2 (hs (a := 1) (b := 2) (by decide))
  have order2 : decide (d2 < d3) = true := by
    rw [decide_eq_true_eq, ← rd2, ← rd3]
    exact deg_lt_bv g rh2 rh3 (hs (a := 2) (b := 3) (by decide))
  have order3 : decide (d3 < d4) = true := by
    rw [decide_eq_true_eq, ← rd3, ← rd4]
    exact deg_lt_bv g rh3 rh4 (hs (a := 3) (b := 4) (by decide))
  have order4 : decide (d4 < d5) = true := by
    rw [decide_eq_true_eq, ← rd4, ← rd5]
    exact deg_lt_bv g rh4 rh5 (hs (a := 4) (b := 5) (by decide))
  have order5 : decide (d5 < d6) = true := by
    rw [decide_eq_true_eq, ← rd5, ← rd6]
    exact deg_lt_bv g rh5 rh6 (hs (a := 5) (b := 6) (by decide))
  have order6 : decide (d6 < d7) = true := by
    rw [decide_eq_true_eq, ← rd6, ← rd7]
    exact deg_lt_bv g rh6 rh7 (hs (a := 6) (b := 7) (by decide))
  have order7 : decide (d7 < d8) = true := by
    rw [decide_eq_true_eq, ← rd7, ← rd8]
    exact deg_lt_bv g rh7 rh8 (hs (a := 7) (b := 8) (by decide))
  have order8 : decide (d8 < d9) = true := by
    rw [decide_eq_true_eq, ← rd8, ← rd9]
    exact deg_lt_bv g rh8 rh9 (hs (a := 8) (b := 9) (by decide))
  have ok : DoubledSAT.ok10none e = true := by
    unfold DoubledSAT.ok10none
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨atom0_1,atom0_2⟩,atom0_3⟩,atom0_4⟩,atom0_5⟩,atom0_6⟩,atom0_7⟩,atom0_8⟩,atom0_9⟩,atom1_2⟩,atom1_3⟩,atom1_4⟩,atom1_5⟩,atom1_6⟩,atom1_7⟩,atom1_8⟩,atom1_9⟩,atom2_3⟩,atom2_4⟩,atom2_5⟩,atom2_6⟩,atom2_7⟩,atom2_8⟩,atom2_9⟩,atom3_4⟩,atom3_5⟩,atom3_6⟩,atom3_7⟩,atom3_8⟩,atom3_9⟩,atom4_5⟩,atom4_6⟩,atom4_7⟩,atom4_8⟩,atom4_9⟩,atom5_6⟩,atom5_7⟩,atom5_8⟩,atom5_9⟩,atom6_7⟩,atom6_8⟩,atom6_9⟩,atom7_8⟩,atom7_9⟩,atom8_9⟩,order0⟩,order1⟩,order2⟩,order3⟩,order4⟩,order5⟩,order6⟩,order7⟩,order8⟩
  rw [DoubledSAT.no10none e] at ok
  contradiction

theorem bridge10mono (g : Graph 10) (h : (∀ i j, g.r i j + g.b i j = totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) i j)) (hs : (∀ i j, i < j → (j.val < 2 ∨ 2 ≤ i.val) → deg g.r i < deg g.r j))
    (hmode : g.r 0 1 = 2) : False := by
  let e : BitVec 45 := BitVec.ofBoolListLE [decide (0 < g.r 0 1), decide (0 < g.r 0 2), decide (0 < g.r 0 3), decide (0 < g.r 0 4), decide (0 < g.r 0 5), decide (0 < g.r 0 6), decide (0 < g.r 0 7), decide (0 < g.r 0 8), decide (0 < g.r 0 9), decide (0 < g.r 1 2), decide (0 < g.r 1 3), decide (0 < g.r 1 4), decide (0 < g.r 1 5), decide (0 < g.r 1 6), decide (0 < g.r 1 7), decide (0 < g.r 1 8), decide (0 < g.r 1 9), decide (0 < g.r 2 3), decide (0 < g.r 2 4), decide (0 < g.r 2 5), decide (0 < g.r 2 6), decide (0 < g.r 2 7), decide (0 < g.r 2 8), decide (0 < g.r 2 9), decide (0 < g.r 3 4), decide (0 < g.r 3 5), decide (0 < g.r 3 6), decide (0 < g.r 3 7), decide (0 < g.r 3 8), decide (0 < g.r 3 9), decide (0 < g.r 4 5), decide (0 < g.r 4 6), decide (0 < g.r 4 7), decide (0 < g.r 4 8), decide (0 < g.r 4 9), decide (0 < g.r 5 6), decide (0 < g.r 5 7), decide (0 < g.r 5 8), decide (0 < g.r 5 9), decide (0 < g.r 6 7), decide (0 < g.r 6 8), decide (0 < g.r 6 9), decide (0 < g.r 7 8), decide (0 < g.r 7 9), decide (0 < g.r 8 9)]
  have be0_1 : (e.getLsbD 0) = decide (0 < g.r 0 1) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_1 : g.r 0 1 + g.b 0 1 = 2 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 1
  have edge01 : e.getLsbD 0 = true := by simp [be0_1, hmode]
  have be0_2 : (e.getLsbD 1) = decide (0 < g.r 0 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_2 : g.r 0 2 + g.b 0 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 2
  have red0_2 : g.r 0 2 = (if (e.getLsbD 1) then 1 else 0) := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2 <;> simp [hp] <;> omega
  have be0_3 : (e.getLsbD 2) = decide (0 < g.r 0 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_3 : g.r 0 3 + g.b 0 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 3
  have red0_3 : g.r 0 3 = (if (e.getLsbD 2) then 1 else 0) := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3 <;> simp [hp] <;> omega
  have be0_4 : (e.getLsbD 3) = decide (0 < g.r 0 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_4 : g.r 0 4 + g.b 0 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 4
  have red0_4 : g.r 0 4 = (if (e.getLsbD 3) then 1 else 0) := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4 <;> simp [hp] <;> omega
  have be0_5 : (e.getLsbD 4) = decide (0 < g.r 0 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_5 : g.r 0 5 + g.b 0 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 5
  have red0_5 : g.r 0 5 = (if (e.getLsbD 4) then 1 else 0) := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5 <;> simp [hp] <;> omega
  have be0_6 : (e.getLsbD 5) = decide (0 < g.r 0 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_6 : g.r 0 6 + g.b 0 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 6
  have red0_6 : g.r 0 6 = (if (e.getLsbD 5) then 1 else 0) := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6 <;> simp [hp] <;> omega
  have be0_7 : (e.getLsbD 6) = decide (0 < g.r 0 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_7 : g.r 0 7 + g.b 0 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 7
  have red0_7 : g.r 0 7 = (if (e.getLsbD 6) then 1 else 0) := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7 <;> simp [hp] <;> omega
  have be0_8 : (e.getLsbD 7) = decide (0 < g.r 0 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_8 : g.r 0 8 + g.b 0 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 8
  have red0_8 : g.r 0 8 = (if (e.getLsbD 7) then 1 else 0) := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8 <;> simp [hp] <;> omega
  have be0_9 : (e.getLsbD 8) = decide (0 < g.r 0 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_9 : g.r 0 9 + g.b 0 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 9
  have red0_9 : g.r 0 9 = (if (e.getLsbD 8) then 1 else 0) := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9 <;> simp [hp] <;> omega
  have be1_2 : (e.getLsbD 9) = decide (0 < g.r 1 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_2 : g.r 1 2 + g.b 1 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 2
  have red1_2 : g.r 1 2 = (if (e.getLsbD 9) then 1 else 0) := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2 <;> simp [hp] <;> omega
  have be1_3 : (e.getLsbD 10) = decide (0 < g.r 1 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_3 : g.r 1 3 + g.b 1 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 3
  have red1_3 : g.r 1 3 = (if (e.getLsbD 10) then 1 else 0) := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3 <;> simp [hp] <;> omega
  have be1_4 : (e.getLsbD 11) = decide (0 < g.r 1 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_4 : g.r 1 4 + g.b 1 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 4
  have red1_4 : g.r 1 4 = (if (e.getLsbD 11) then 1 else 0) := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4 <;> simp [hp] <;> omega
  have be1_5 : (e.getLsbD 12) = decide (0 < g.r 1 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_5 : g.r 1 5 + g.b 1 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 5
  have red1_5 : g.r 1 5 = (if (e.getLsbD 12) then 1 else 0) := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5 <;> simp [hp] <;> omega
  have be1_6 : (e.getLsbD 13) = decide (0 < g.r 1 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_6 : g.r 1 6 + g.b 1 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 6
  have red1_6 : g.r 1 6 = (if (e.getLsbD 13) then 1 else 0) := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6 <;> simp [hp] <;> omega
  have be1_7 : (e.getLsbD 14) = decide (0 < g.r 1 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_7 : g.r 1 7 + g.b 1 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 7
  have red1_7 : g.r 1 7 = (if (e.getLsbD 14) then 1 else 0) := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7 <;> simp [hp] <;> omega
  have be1_8 : (e.getLsbD 15) = decide (0 < g.r 1 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_8 : g.r 1 8 + g.b 1 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 8
  have red1_8 : g.r 1 8 = (if (e.getLsbD 15) then 1 else 0) := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8 <;> simp [hp] <;> omega
  have be1_9 : (e.getLsbD 16) = decide (0 < g.r 1 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_9 : g.r 1 9 + g.b 1 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 9
  have red1_9 : g.r 1 9 = (if (e.getLsbD 16) then 1 else 0) := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9 <;> simp [hp] <;> omega
  have be2_3 : (e.getLsbD 17) = decide (0 < g.r 2 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_3 : g.r 2 3 + g.b 2 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 3
  have red2_3 : g.r 2 3 = (if (e.getLsbD 17) then 1 else 0) := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3 <;> simp [hp] <;> omega
  have be2_4 : (e.getLsbD 18) = decide (0 < g.r 2 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_4 : g.r 2 4 + g.b 2 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 4
  have red2_4 : g.r 2 4 = (if (e.getLsbD 18) then 1 else 0) := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4 <;> simp [hp] <;> omega
  have be2_5 : (e.getLsbD 19) = decide (0 < g.r 2 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_5 : g.r 2 5 + g.b 2 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 5
  have red2_5 : g.r 2 5 = (if (e.getLsbD 19) then 1 else 0) := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5 <;> simp [hp] <;> omega
  have be2_6 : (e.getLsbD 20) = decide (0 < g.r 2 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_6 : g.r 2 6 + g.b 2 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 6
  have red2_6 : g.r 2 6 = (if (e.getLsbD 20) then 1 else 0) := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6 <;> simp [hp] <;> omega
  have be2_7 : (e.getLsbD 21) = decide (0 < g.r 2 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_7 : g.r 2 7 + g.b 2 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 7
  have red2_7 : g.r 2 7 = (if (e.getLsbD 21) then 1 else 0) := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7 <;> simp [hp] <;> omega
  have be2_8 : (e.getLsbD 22) = decide (0 < g.r 2 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_8 : g.r 2 8 + g.b 2 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 8
  have red2_8 : g.r 2 8 = (if (e.getLsbD 22) then 1 else 0) := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8 <;> simp [hp] <;> omega
  have be2_9 : (e.getLsbD 23) = decide (0 < g.r 2 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_9 : g.r 2 9 + g.b 2 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 9
  have red2_9 : g.r 2 9 = (if (e.getLsbD 23) then 1 else 0) := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9 <;> simp [hp] <;> omega
  have be3_4 : (e.getLsbD 24) = decide (0 < g.r 3 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_4 : g.r 3 4 + g.b 3 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 4
  have red3_4 : g.r 3 4 = (if (e.getLsbD 24) then 1 else 0) := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4 <;> simp [hp] <;> omega
  have be3_5 : (e.getLsbD 25) = decide (0 < g.r 3 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_5 : g.r 3 5 + g.b 3 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 5
  have red3_5 : g.r 3 5 = (if (e.getLsbD 25) then 1 else 0) := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5 <;> simp [hp] <;> omega
  have be3_6 : (e.getLsbD 26) = decide (0 < g.r 3 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_6 : g.r 3 6 + g.b 3 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 6
  have red3_6 : g.r 3 6 = (if (e.getLsbD 26) then 1 else 0) := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6 <;> simp [hp] <;> omega
  have be3_7 : (e.getLsbD 27) = decide (0 < g.r 3 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_7 : g.r 3 7 + g.b 3 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 7
  have red3_7 : g.r 3 7 = (if (e.getLsbD 27) then 1 else 0) := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7 <;> simp [hp] <;> omega
  have be3_8 : (e.getLsbD 28) = decide (0 < g.r 3 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_8 : g.r 3 8 + g.b 3 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 8
  have red3_8 : g.r 3 8 = (if (e.getLsbD 28) then 1 else 0) := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8 <;> simp [hp] <;> omega
  have be3_9 : (e.getLsbD 29) = decide (0 < g.r 3 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_9 : g.r 3 9 + g.b 3 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 9
  have red3_9 : g.r 3 9 = (if (e.getLsbD 29) then 1 else 0) := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9 <;> simp [hp] <;> omega
  have be4_5 : (e.getLsbD 30) = decide (0 < g.r 4 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_5 : g.r 4 5 + g.b 4 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 5
  have red4_5 : g.r 4 5 = (if (e.getLsbD 30) then 1 else 0) := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5 <;> simp [hp] <;> omega
  have be4_6 : (e.getLsbD 31) = decide (0 < g.r 4 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_6 : g.r 4 6 + g.b 4 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 6
  have red4_6 : g.r 4 6 = (if (e.getLsbD 31) then 1 else 0) := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6 <;> simp [hp] <;> omega
  have be4_7 : (e.getLsbD 32) = decide (0 < g.r 4 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_7 : g.r 4 7 + g.b 4 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 7
  have red4_7 : g.r 4 7 = (if (e.getLsbD 32) then 1 else 0) := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7 <;> simp [hp] <;> omega
  have be4_8 : (e.getLsbD 33) = decide (0 < g.r 4 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_8 : g.r 4 8 + g.b 4 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 8
  have red4_8 : g.r 4 8 = (if (e.getLsbD 33) then 1 else 0) := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8 <;> simp [hp] <;> omega
  have be4_9 : (e.getLsbD 34) = decide (0 < g.r 4 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_9 : g.r 4 9 + g.b 4 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 9
  have red4_9 : g.r 4 9 = (if (e.getLsbD 34) then 1 else 0) := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9 <;> simp [hp] <;> omega
  have be5_6 : (e.getLsbD 35) = decide (0 < g.r 5 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_6 : g.r 5 6 + g.b 5 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 6
  have red5_6 : g.r 5 6 = (if (e.getLsbD 35) then 1 else 0) := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6 <;> simp [hp] <;> omega
  have be5_7 : (e.getLsbD 36) = decide (0 < g.r 5 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_7 : g.r 5 7 + g.b 5 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 7
  have red5_7 : g.r 5 7 = (if (e.getLsbD 36) then 1 else 0) := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7 <;> simp [hp] <;> omega
  have be5_8 : (e.getLsbD 37) = decide (0 < g.r 5 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_8 : g.r 5 8 + g.b 5 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 8
  have red5_8 : g.r 5 8 = (if (e.getLsbD 37) then 1 else 0) := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8 <;> simp [hp] <;> omega
  have be5_9 : (e.getLsbD 38) = decide (0 < g.r 5 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_9 : g.r 5 9 + g.b 5 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 9
  have red5_9 : g.r 5 9 = (if (e.getLsbD 38) then 1 else 0) := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9 <;> simp [hp] <;> omega
  have be6_7 : (e.getLsbD 39) = decide (0 < g.r 6 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_7 : g.r 6 7 + g.b 6 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 7
  have red6_7 : g.r 6 7 = (if (e.getLsbD 39) then 1 else 0) := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7 <;> simp [hp] <;> omega
  have be6_8 : (e.getLsbD 40) = decide (0 < g.r 6 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_8 : g.r 6 8 + g.b 6 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 8
  have red6_8 : g.r 6 8 = (if (e.getLsbD 40) then 1 else 0) := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8 <;> simp [hp] <;> omega
  have be6_9 : (e.getLsbD 41) = decide (0 < g.r 6 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_9 : g.r 6 9 + g.b 6 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 9
  have red6_9 : g.r 6 9 = (if (e.getLsbD 41) then 1 else 0) := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9 <;> simp [hp] <;> omega
  have be7_8 : (e.getLsbD 42) = decide (0 < g.r 7 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_8 : g.r 7 8 + g.b 7 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 8
  have red7_8 : g.r 7 8 = (if (e.getLsbD 42) then 1 else 0) := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8 <;> simp [hp] <;> omega
  have be7_9 : (e.getLsbD 43) = decide (0 < g.r 7 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_9 : g.r 7 9 + g.b 7 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 9
  have red7_9 : g.r 7 9 = (if (e.getLsbD 43) then 1 else 0) := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9 <;> simp [hp] <;> omega
  have be8_9 : (e.getLsbD 44) = decide (0 < g.r 8 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot8_9 : g.r 8 9 + g.b 8 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (8 : Fin 10) 9
  have red8_9 : g.r 8 9 = (if (e.getLsbD 44) then 1 else 0) := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9 <;> simp [hp] <;> omega
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + 1
  have rd0 : BitVec.ofNat 4 (deg g.r 0) = d0 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 0 0 + (g.r 0 1 + (g.r 0 2 + (g.r 0 3 + (g.r 0 4 + (g.r 0 5 + (g.r 0 6 + (g.r 0 7 + (g.r 0 8 + (g.r 0 9 + (0))))))))))) = _
    simp only [g.rdiag, hmode, red0_2, red0_3, red0_4, red0_5, red0_6, red0_7, red0_8, red0_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d0]
    rw [edge01]
    simp only [ite_true, if_pos rfl]
    rw [show BitVec.ofNat 4 2 = (1 : BitVec 4) + 1 by rfl]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum0 : deg g.r 0 + deg g.b 0 = 10 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 0
    exact ht
  have rh0 : deg g.r 0 < 16 := by omega
  have bh0 : deg g.b 0 < 16 := by omega
  have bd0 : (10 : BitVec 4) - d0 = BitVec.ofNat 4 (deg g.b 0) := by
    rw [← rd0]
    exact total_blue_bitvec sum0
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + 1
  have rd1 : BitVec.ofNat 4 (deg g.r 1) = d1 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 1 0 + (g.r 1 1 + (g.r 1 2 + (g.r 1 3 + (g.r 1 4 + (g.r 1 5 + (g.r 1 6 + (g.r 1 7 + (g.r 1 8 + (g.r 1 9 + (0))))))))))) = _
    simp only [g.rsym 1 0, hmode, g.rdiag, red1_2, red1_3, red1_4, red1_5, red1_6, red1_7, red1_8, red1_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d1]
    rw [edge01]
    simp only [ite_true, if_pos rfl]
    rw [show BitVec.ofNat 4 2 = (1 : BitVec 4) + 1 by rfl]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum1 : deg g.r 1 + deg g.b 1 = 10 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 1
    exact ht
  have rh1 : deg g.r 1 < 16 := by omega
  have bh1 : deg g.b 1 < 16 := by omega
  have bd1 : (10 : BitVec 4) - d1 = BitVec.ofNat 4 (deg g.b 1) := by
    rw [← rd1]
    exact total_blue_bitvec sum1
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  have rd2 : BitVec.ofNat 4 (deg g.r 2) = d2 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 2 0 + (g.r 2 1 + (g.r 2 2 + (g.r 2 3 + (g.r 2 4 + (g.r 2 5 + (g.r 2 6 + (g.r 2 7 + (g.r 2 8 + (g.r 2 9 + (0))))))))))) = _
    simp only [g.rsym 2 0, red0_2, g.rsym 2 1, red1_2, g.rdiag, red2_3, red2_4, red2_5, red2_6, red2_7, red2_8, red2_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d2]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum2 : deg g.r 2 + deg g.b 2 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 2
    exact ht
  have rh2 : deg g.r 2 < 16 := by omega
  have bh2 : deg g.b 2 < 16 := by omega
  have bd2 : (9 : BitVec 4) - d2 = BitVec.ofNat 4 (deg g.b 2) := by
    rw [← rd2]
    exact total_blue_bitvec sum2
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  have rd3 : BitVec.ofNat 4 (deg g.r 3) = d3 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 3 0 + (g.r 3 1 + (g.r 3 2 + (g.r 3 3 + (g.r 3 4 + (g.r 3 5 + (g.r 3 6 + (g.r 3 7 + (g.r 3 8 + (g.r 3 9 + (0))))))))))) = _
    simp only [g.rsym 3 0, red0_3, g.rsym 3 1, red1_3, g.rsym 3 2, red2_3, g.rdiag, red3_4, red3_5, red3_6, red3_7, red3_8, red3_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d3]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum3 : deg g.r 3 + deg g.b 3 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 3
    exact ht
  have rh3 : deg g.r 3 < 16 := by omega
  have bh3 : deg g.b 3 < 16 := by omega
  have bd3 : (9 : BitVec 4) - d3 = BitVec.ofNat 4 (deg g.b 3) := by
    rw [← rd3]
    exact total_blue_bitvec sum3
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  have rd4 : BitVec.ofNat 4 (deg g.r 4) = d4 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 4 0 + (g.r 4 1 + (g.r 4 2 + (g.r 4 3 + (g.r 4 4 + (g.r 4 5 + (g.r 4 6 + (g.r 4 7 + (g.r 4 8 + (g.r 4 9 + (0))))))))))) = _
    simp only [g.rsym 4 0, red0_4, g.rsym 4 1, red1_4, g.rsym 4 2, red2_4, g.rsym 4 3, red3_4, g.rdiag, red4_5, red4_6, red4_7, red4_8, red4_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d4]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum4 : deg g.r 4 + deg g.b 4 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 4
    exact ht
  have rh4 : deg g.r 4 < 16 := by omega
  have bh4 : deg g.b 4 < 16 := by omega
  have bd4 : (9 : BitVec 4) - d4 = BitVec.ofNat 4 (deg g.b 4) := by
    rw [← rd4]
    exact total_blue_bitvec sum4
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  have rd5 : BitVec.ofNat 4 (deg g.r 5) = d5 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 5 0 + (g.r 5 1 + (g.r 5 2 + (g.r 5 3 + (g.r 5 4 + (g.r 5 5 + (g.r 5 6 + (g.r 5 7 + (g.r 5 8 + (g.r 5 9 + (0))))))))))) = _
    simp only [g.rsym 5 0, red0_5, g.rsym 5 1, red1_5, g.rsym 5 2, red2_5, g.rsym 5 3, red3_5, g.rsym 5 4, red4_5, g.rdiag, red5_6, red5_7, red5_8, red5_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d5]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum5 : deg g.r 5 + deg g.b 5 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 5
    exact ht
  have rh5 : deg g.r 5 < 16 := by omega
  have bh5 : deg g.b 5 < 16 := by omega
  have bd5 : (9 : BitVec 4) - d5 = BitVec.ofNat 4 (deg g.b 5) := by
    rw [← rd5]
    exact total_blue_bitvec sum5
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  have rd6 : BitVec.ofNat 4 (deg g.r 6) = d6 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 6 0 + (g.r 6 1 + (g.r 6 2 + (g.r 6 3 + (g.r 6 4 + (g.r 6 5 + (g.r 6 6 + (g.r 6 7 + (g.r 6 8 + (g.r 6 9 + (0))))))))))) = _
    simp only [g.rsym 6 0, red0_6, g.rsym 6 1, red1_6, g.rsym 6 2, red2_6, g.rsym 6 3, red3_6, g.rsym 6 4, red4_6, g.rsym 6 5, red5_6, g.rdiag, red6_7, red6_8, red6_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d6]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum6 : deg g.r 6 + deg g.b 6 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 6
    exact ht
  have rh6 : deg g.r 6 < 16 := by omega
  have bh6 : deg g.b 6 < 16 := by omega
  have bd6 : (9 : BitVec 4) - d6 = BitVec.ofNat 4 (deg g.b 6) := by
    rw [← rd6]
    exact total_blue_bitvec sum6
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  have rd7 : BitVec.ofNat 4 (deg g.r 7) = d7 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 7 0 + (g.r 7 1 + (g.r 7 2 + (g.r 7 3 + (g.r 7 4 + (g.r 7 5 + (g.r 7 6 + (g.r 7 7 + (g.r 7 8 + (g.r 7 9 + (0))))))))))) = _
    simp only [g.rsym 7 0, red0_7, g.rsym 7 1, red1_7, g.rsym 7 2, red2_7, g.rsym 7 3, red3_7, g.rsym 7 4, red4_7, g.rsym 7 5, red5_7, g.rsym 7 6, red6_7, g.rdiag, red7_8, red7_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d7]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum7 : deg g.r 7 + deg g.b 7 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 7
    exact ht
  have rh7 : deg g.r 7 < 16 := by omega
  have bh7 : deg g.b 7 < 16 := by omega
  have bd7 : (9 : BitVec 4) - d7 = BitVec.ofNat 4 (deg g.b 7) := by
    rw [← rd7]
    exact total_blue_bitvec sum7
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd8 : BitVec.ofNat 4 (deg g.r 8) = d8 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 8 0 + (g.r 8 1 + (g.r 8 2 + (g.r 8 3 + (g.r 8 4 + (g.r 8 5 + (g.r 8 6 + (g.r 8 7 + (g.r 8 8 + (g.r 8 9 + (0))))))))))) = _
    simp only [g.rsym 8 0, red0_8, g.rsym 8 1, red1_8, g.rsym 8 2, red2_8, g.rsym 8 3, red3_8, g.rsym 8 4, red4_8, g.rsym 8 5, red5_8, g.rsym 8 6, red6_8, g.rsym 8 7, red7_8, g.rdiag, red8_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d8]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum8 : deg g.r 8 + deg g.b 8 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 8
    exact ht
  have rh8 : deg g.r 8 < 16 := by omega
  have bh8 : deg g.b 8 < 16 := by omega
  have bd8 : (9 : BitVec 4) - d8 = BitVec.ofNat 4 (deg g.b 8) := by
    rw [← rd8]
    exact total_blue_bitvec sum8
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd9 : BitVec.ofNat 4 (deg g.r 9) = d9 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 9 0 + (g.r 9 1 + (g.r 9 2 + (g.r 9 3 + (g.r 9 4 + (g.r 9 5 + (g.r 9 6 + (g.r 9 7 + (g.r 9 8 + (g.r 9 9 + (0))))))))))) = _
    simp only [g.rsym 9 0, red0_9, g.rsym 9 1, red1_9, g.rsym 9 2, red2_9, g.rsym 9 3, red3_9, g.rsym 9 4, red4_9, g.rsym 9 5, red5_9, g.rsym 9 6, red6_9, g.rsym 9 7, red7_9, g.rsym 9 8, red8_9, g.rdiag, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d9]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum9 : deg g.r 9 + deg g.b 9 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 9
    exact ht
  have rh9 : deg g.r 9 < 16 := by omega
  have bh9 : deg g.b 9 < 16 := by omega
  have bd9 : (9 : BitVec 4) - d9 = BitVec.ofNat 4 (deg g.b 9) := by
    rw [← rd9]
    exact total_blue_bitvec sum9
  have atom0_1 : (if (e.getLsbD 0) then d0 != d1 else ((10 : BitVec 4) - d0) != ((10 : BitVec 4) - d1)) = true := by
    rw [be0_1]
    by_cases hp : 0 < g.r 0 1
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd1]
      exact ofNat4_ne rh0 rh1 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd1]
      exact ofNat4_ne bh0 bh1 (g.blocal _ _ (by omega))
  have atom0_2 : (if (e.getLsbD 1) then d0 != d2 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d2)) = true := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd2]
      exact ofNat4_ne rh0 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd2]
      exact ofNat4_ne bh0 bh2 (g.blocal _ _ (by omega))
  have atom0_3 : (if (e.getLsbD 2) then d0 != d3 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d3)) = true := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd3]
      exact ofNat4_ne rh0 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd3]
      exact ofNat4_ne bh0 bh3 (g.blocal _ _ (by omega))
  have atom0_4 : (if (e.getLsbD 3) then d0 != d4 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d4)) = true := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd4]
      exact ofNat4_ne rh0 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd4]
      exact ofNat4_ne bh0 bh4 (g.blocal _ _ (by omega))
  have atom0_5 : (if (e.getLsbD 4) then d0 != d5 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d5)) = true := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd5]
      exact ofNat4_ne rh0 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd5]
      exact ofNat4_ne bh0 bh5 (g.blocal _ _ (by omega))
  have atom0_6 : (if (e.getLsbD 5) then d0 != d6 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d6)) = true := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd6]
      exact ofNat4_ne rh0 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd6]
      exact ofNat4_ne bh0 bh6 (g.blocal _ _ (by omega))
  have atom0_7 : (if (e.getLsbD 6) then d0 != d7 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d7)) = true := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd7]
      exact ofNat4_ne rh0 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd7]
      exact ofNat4_ne bh0 bh7 (g.blocal _ _ (by omega))
  have atom0_8 : (if (e.getLsbD 7) then d0 != d8 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d8)) = true := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd8]
      exact ofNat4_ne rh0 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd8]
      exact ofNat4_ne bh0 bh8 (g.blocal _ _ (by omega))
  have atom0_9 : (if (e.getLsbD 8) then d0 != d9 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d9)) = true := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd9]
      exact ofNat4_ne rh0 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd9]
      exact ofNat4_ne bh0 bh9 (g.blocal _ _ (by omega))
  have atom1_2 : (if (e.getLsbD 9) then d1 != d2 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d2)) = true := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd2]
      exact ofNat4_ne rh1 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd2]
      exact ofNat4_ne bh1 bh2 (g.blocal _ _ (by omega))
  have atom1_3 : (if (e.getLsbD 10) then d1 != d3 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d3)) = true := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd3]
      exact ofNat4_ne rh1 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd3]
      exact ofNat4_ne bh1 bh3 (g.blocal _ _ (by omega))
  have atom1_4 : (if (e.getLsbD 11) then d1 != d4 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d4)) = true := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd4]
      exact ofNat4_ne rh1 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd4]
      exact ofNat4_ne bh1 bh4 (g.blocal _ _ (by omega))
  have atom1_5 : (if (e.getLsbD 12) then d1 != d5 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d5)) = true := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd5]
      exact ofNat4_ne rh1 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd5]
      exact ofNat4_ne bh1 bh5 (g.blocal _ _ (by omega))
  have atom1_6 : (if (e.getLsbD 13) then d1 != d6 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d6)) = true := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd6]
      exact ofNat4_ne rh1 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd6]
      exact ofNat4_ne bh1 bh6 (g.blocal _ _ (by omega))
  have atom1_7 : (if (e.getLsbD 14) then d1 != d7 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d7)) = true := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd7]
      exact ofNat4_ne rh1 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd7]
      exact ofNat4_ne bh1 bh7 (g.blocal _ _ (by omega))
  have atom1_8 : (if (e.getLsbD 15) then d1 != d8 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d8)) = true := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd8]
      exact ofNat4_ne rh1 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd8]
      exact ofNat4_ne bh1 bh8 (g.blocal _ _ (by omega))
  have atom1_9 : (if (e.getLsbD 16) then d1 != d9 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d9)) = true := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd9]
      exact ofNat4_ne rh1 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd9]
      exact ofNat4_ne bh1 bh9 (g.blocal _ _ (by omega))
  have atom2_3 : (if (e.getLsbD 17) then d2 != d3 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d3)) = true := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd3]
      exact ofNat4_ne rh2 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd3]
      exact ofNat4_ne bh2 bh3 (g.blocal _ _ (by omega))
  have atom2_4 : (if (e.getLsbD 18) then d2 != d4 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d4)) = true := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd4]
      exact ofNat4_ne rh2 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd4]
      exact ofNat4_ne bh2 bh4 (g.blocal _ _ (by omega))
  have atom2_5 : (if (e.getLsbD 19) then d2 != d5 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d5)) = true := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd5]
      exact ofNat4_ne rh2 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd5]
      exact ofNat4_ne bh2 bh5 (g.blocal _ _ (by omega))
  have atom2_6 : (if (e.getLsbD 20) then d2 != d6 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d6)) = true := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd6]
      exact ofNat4_ne rh2 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd6]
      exact ofNat4_ne bh2 bh6 (g.blocal _ _ (by omega))
  have atom2_7 : (if (e.getLsbD 21) then d2 != d7 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d7)) = true := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd7]
      exact ofNat4_ne rh2 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd7]
      exact ofNat4_ne bh2 bh7 (g.blocal _ _ (by omega))
  have atom2_8 : (if (e.getLsbD 22) then d2 != d8 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d8)) = true := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd8]
      exact ofNat4_ne rh2 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd8]
      exact ofNat4_ne bh2 bh8 (g.blocal _ _ (by omega))
  have atom2_9 : (if (e.getLsbD 23) then d2 != d9 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d9)) = true := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd9]
      exact ofNat4_ne rh2 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd9]
      exact ofNat4_ne bh2 bh9 (g.blocal _ _ (by omega))
  have atom3_4 : (if (e.getLsbD 24) then d3 != d4 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d4)) = true := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd4]
      exact ofNat4_ne rh3 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd4]
      exact ofNat4_ne bh3 bh4 (g.blocal _ _ (by omega))
  have atom3_5 : (if (e.getLsbD 25) then d3 != d5 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d5)) = true := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd5]
      exact ofNat4_ne rh3 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd5]
      exact ofNat4_ne bh3 bh5 (g.blocal _ _ (by omega))
  have atom3_6 : (if (e.getLsbD 26) then d3 != d6 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d6)) = true := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd6]
      exact ofNat4_ne rh3 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd6]
      exact ofNat4_ne bh3 bh6 (g.blocal _ _ (by omega))
  have atom3_7 : (if (e.getLsbD 27) then d3 != d7 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d7)) = true := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd7]
      exact ofNat4_ne rh3 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd7]
      exact ofNat4_ne bh3 bh7 (g.blocal _ _ (by omega))
  have atom3_8 : (if (e.getLsbD 28) then d3 != d8 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d8)) = true := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd8]
      exact ofNat4_ne rh3 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd8]
      exact ofNat4_ne bh3 bh8 (g.blocal _ _ (by omega))
  have atom3_9 : (if (e.getLsbD 29) then d3 != d9 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d9)) = true := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd9]
      exact ofNat4_ne rh3 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd9]
      exact ofNat4_ne bh3 bh9 (g.blocal _ _ (by omega))
  have atom4_5 : (if (e.getLsbD 30) then d4 != d5 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d5)) = true := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd5]
      exact ofNat4_ne rh4 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd5]
      exact ofNat4_ne bh4 bh5 (g.blocal _ _ (by omega))
  have atom4_6 : (if (e.getLsbD 31) then d4 != d6 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d6)) = true := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd6]
      exact ofNat4_ne rh4 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd6]
      exact ofNat4_ne bh4 bh6 (g.blocal _ _ (by omega))
  have atom4_7 : (if (e.getLsbD 32) then d4 != d7 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d7)) = true := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd7]
      exact ofNat4_ne rh4 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd7]
      exact ofNat4_ne bh4 bh7 (g.blocal _ _ (by omega))
  have atom4_8 : (if (e.getLsbD 33) then d4 != d8 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d8)) = true := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd8]
      exact ofNat4_ne rh4 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd8]
      exact ofNat4_ne bh4 bh8 (g.blocal _ _ (by omega))
  have atom4_9 : (if (e.getLsbD 34) then d4 != d9 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d9)) = true := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd9]
      exact ofNat4_ne rh4 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd9]
      exact ofNat4_ne bh4 bh9 (g.blocal _ _ (by omega))
  have atom5_6 : (if (e.getLsbD 35) then d5 != d6 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d6)) = true := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd6]
      exact ofNat4_ne rh5 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd6]
      exact ofNat4_ne bh5 bh6 (g.blocal _ _ (by omega))
  have atom5_7 : (if (e.getLsbD 36) then d5 != d7 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d7)) = true := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd7]
      exact ofNat4_ne rh5 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd7]
      exact ofNat4_ne bh5 bh7 (g.blocal _ _ (by omega))
  have atom5_8 : (if (e.getLsbD 37) then d5 != d8 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d8)) = true := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd8]
      exact ofNat4_ne rh5 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd8]
      exact ofNat4_ne bh5 bh8 (g.blocal _ _ (by omega))
  have atom5_9 : (if (e.getLsbD 38) then d5 != d9 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d9)) = true := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd9]
      exact ofNat4_ne rh5 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd9]
      exact ofNat4_ne bh5 bh9 (g.blocal _ _ (by omega))
  have atom6_7 : (if (e.getLsbD 39) then d6 != d7 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d7)) = true := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd7]
      exact ofNat4_ne rh6 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd7]
      exact ofNat4_ne bh6 bh7 (g.blocal _ _ (by omega))
  have atom6_8 : (if (e.getLsbD 40) then d6 != d8 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d8)) = true := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd8]
      exact ofNat4_ne rh6 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd8]
      exact ofNat4_ne bh6 bh8 (g.blocal _ _ (by omega))
  have atom6_9 : (if (e.getLsbD 41) then d6 != d9 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d9)) = true := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd9]
      exact ofNat4_ne rh6 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd9]
      exact ofNat4_ne bh6 bh9 (g.blocal _ _ (by omega))
  have atom7_8 : (if (e.getLsbD 42) then d7 != d8 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d8)) = true := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd8]
      exact ofNat4_ne rh7 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd8]
      exact ofNat4_ne bh7 bh8 (g.blocal _ _ (by omega))
  have atom7_9 : (if (e.getLsbD 43) then d7 != d9 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d9)) = true := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd9]
      exact ofNat4_ne rh7 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd9]
      exact ofNat4_ne bh7 bh9 (g.blocal _ _ (by omega))
  have atom8_9 : (if (e.getLsbD 44) then d8 != d9 else ((9 : BitVec 4) - d8) != ((9 : BitVec 4) - d9)) = true := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd8, ← rd9]
      exact ofNat4_ne rh8 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd8, bd9]
      exact ofNat4_ne bh8 bh9 (g.blocal _ _ (by omega))
  have order0 : decide (d0 < d1) = true := by
    rw [decide_eq_true_eq, ← rd0, ← rd1]
    exact deg_lt_bv g rh0 rh1 (hs 0 1 (by decide) (by decide))
  have order2 : decide (d2 < d3) = true := by
    rw [decide_eq_true_eq, ← rd2, ← rd3]
    exact deg_lt_bv g rh2 rh3 (hs 2 3 (by decide) (by decide))
  have order3 : decide (d3 < d4) = true := by
    rw [decide_eq_true_eq, ← rd3, ← rd4]
    exact deg_lt_bv g rh3 rh4 (hs 3 4 (by decide) (by decide))
  have order4 : decide (d4 < d5) = true := by
    rw [decide_eq_true_eq, ← rd4, ← rd5]
    exact deg_lt_bv g rh4 rh5 (hs 4 5 (by decide) (by decide))
  have order5 : decide (d5 < d6) = true := by
    rw [decide_eq_true_eq, ← rd5, ← rd6]
    exact deg_lt_bv g rh5 rh6 (hs 5 6 (by decide) (by decide))
  have order6 : decide (d6 < d7) = true := by
    rw [decide_eq_true_eq, ← rd6, ← rd7]
    exact deg_lt_bv g rh6 rh7 (hs 6 7 (by decide) (by decide))
  have order7 : decide (d7 < d8) = true := by
    rw [decide_eq_true_eq, ← rd7, ← rd8]
    exact deg_lt_bv g rh7 rh8 (hs 7 8 (by decide) (by decide))
  have order8 : decide (d8 < d9) = true := by
    rw [decide_eq_true_eq, ← rd8, ← rd9]
    exact deg_lt_bv g rh8 rh9 (hs 8 9 (by decide) (by decide))
  have ok : DoubledSAT.ok10mono e = true := by
    unfold DoubledSAT.ok10mono
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨atom0_1,edge01⟩,atom0_2⟩,atom0_3⟩,atom0_4⟩,atom0_5⟩,atom0_6⟩,atom0_7⟩,atom0_8⟩,atom0_9⟩,atom1_2⟩,atom1_3⟩,atom1_4⟩,atom1_5⟩,atom1_6⟩,atom1_7⟩,atom1_8⟩,atom1_9⟩,atom2_3⟩,atom2_4⟩,atom2_5⟩,atom2_6⟩,atom2_7⟩,atom2_8⟩,atom2_9⟩,atom3_4⟩,atom3_5⟩,atom3_6⟩,atom3_7⟩,atom3_8⟩,atom3_9⟩,atom4_5⟩,atom4_6⟩,atom4_7⟩,atom4_8⟩,atom4_9⟩,atom5_6⟩,atom5_7⟩,atom5_8⟩,atom5_9⟩,atom6_7⟩,atom6_8⟩,atom6_9⟩,atom7_8⟩,atom7_9⟩,atom8_9⟩,order0⟩,order2⟩,order3⟩,order4⟩,order5⟩,order6⟩,order7⟩,order8⟩
  rw [DoubledSAT.no10mono e] at ok
  contradiction

theorem bridge10mixed (g : Graph 10) (h : (∀ i j, g.r i j + g.b i j = totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) i j)) (hs : (∀ i j, i < j → (j.val < 2 ∨ 2 ≤ i.val) → deg g.r i < deg g.r j))
    (hmode : g.r 0 1 = 1) : False := by
  let e : BitVec 45 := BitVec.ofBoolListLE [decide (0 < g.r 0 1), decide (0 < g.r 0 2), decide (0 < g.r 0 3), decide (0 < g.r 0 4), decide (0 < g.r 0 5), decide (0 < g.r 0 6), decide (0 < g.r 0 7), decide (0 < g.r 0 8), decide (0 < g.r 0 9), decide (0 < g.r 1 2), decide (0 < g.r 1 3), decide (0 < g.r 1 4), decide (0 < g.r 1 5), decide (0 < g.r 1 6), decide (0 < g.r 1 7), decide (0 < g.r 1 8), decide (0 < g.r 1 9), decide (0 < g.r 2 3), decide (0 < g.r 2 4), decide (0 < g.r 2 5), decide (0 < g.r 2 6), decide (0 < g.r 2 7), decide (0 < g.r 2 8), decide (0 < g.r 2 9), decide (0 < g.r 3 4), decide (0 < g.r 3 5), decide (0 < g.r 3 6), decide (0 < g.r 3 7), decide (0 < g.r 3 8), decide (0 < g.r 3 9), decide (0 < g.r 4 5), decide (0 < g.r 4 6), decide (0 < g.r 4 7), decide (0 < g.r 4 8), decide (0 < g.r 4 9), decide (0 < g.r 5 6), decide (0 < g.r 5 7), decide (0 < g.r 5 8), decide (0 < g.r 5 9), decide (0 < g.r 6 7), decide (0 < g.r 6 8), decide (0 < g.r 6 9), decide (0 < g.r 7 8), decide (0 < g.r 7 9), decide (0 < g.r 8 9)]
  have be0_1 : (e.getLsbD 0) = decide (0 < g.r 0 1) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_1 : g.r 0 1 + g.b 0 1 = 2 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 1
  have edge01 : e.getLsbD 0 = true := by simp [be0_1, hmode]
  have be0_2 : (e.getLsbD 1) = decide (0 < g.r 0 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_2 : g.r 0 2 + g.b 0 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 2
  have red0_2 : g.r 0 2 = (if (e.getLsbD 1) then 1 else 0) := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2 <;> simp [hp] <;> omega
  have be0_3 : (e.getLsbD 2) = decide (0 < g.r 0 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_3 : g.r 0 3 + g.b 0 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 3
  have red0_3 : g.r 0 3 = (if (e.getLsbD 2) then 1 else 0) := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3 <;> simp [hp] <;> omega
  have be0_4 : (e.getLsbD 3) = decide (0 < g.r 0 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_4 : g.r 0 4 + g.b 0 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 4
  have red0_4 : g.r 0 4 = (if (e.getLsbD 3) then 1 else 0) := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4 <;> simp [hp] <;> omega
  have be0_5 : (e.getLsbD 4) = decide (0 < g.r 0 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_5 : g.r 0 5 + g.b 0 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 5
  have red0_5 : g.r 0 5 = (if (e.getLsbD 4) then 1 else 0) := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5 <;> simp [hp] <;> omega
  have be0_6 : (e.getLsbD 5) = decide (0 < g.r 0 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_6 : g.r 0 6 + g.b 0 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 6
  have red0_6 : g.r 0 6 = (if (e.getLsbD 5) then 1 else 0) := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6 <;> simp [hp] <;> omega
  have be0_7 : (e.getLsbD 6) = decide (0 < g.r 0 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_7 : g.r 0 7 + g.b 0 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 7
  have red0_7 : g.r 0 7 = (if (e.getLsbD 6) then 1 else 0) := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7 <;> simp [hp] <;> omega
  have be0_8 : (e.getLsbD 7) = decide (0 < g.r 0 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_8 : g.r 0 8 + g.b 0 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 8
  have red0_8 : g.r 0 8 = (if (e.getLsbD 7) then 1 else 0) := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8 <;> simp [hp] <;> omega
  have be0_9 : (e.getLsbD 8) = decide (0 < g.r 0 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot0_9 : g.r 0 9 + g.b 0 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (0 : Fin 10) 9
  have red0_9 : g.r 0 9 = (if (e.getLsbD 8) then 1 else 0) := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9 <;> simp [hp] <;> omega
  have be1_2 : (e.getLsbD 9) = decide (0 < g.r 1 2) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_2 : g.r 1 2 + g.b 1 2 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 2
  have red1_2 : g.r 1 2 = (if (e.getLsbD 9) then 1 else 0) := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2 <;> simp [hp] <;> omega
  have be1_3 : (e.getLsbD 10) = decide (0 < g.r 1 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_3 : g.r 1 3 + g.b 1 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 3
  have red1_3 : g.r 1 3 = (if (e.getLsbD 10) then 1 else 0) := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3 <;> simp [hp] <;> omega
  have be1_4 : (e.getLsbD 11) = decide (0 < g.r 1 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_4 : g.r 1 4 + g.b 1 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 4
  have red1_4 : g.r 1 4 = (if (e.getLsbD 11) then 1 else 0) := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4 <;> simp [hp] <;> omega
  have be1_5 : (e.getLsbD 12) = decide (0 < g.r 1 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_5 : g.r 1 5 + g.b 1 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 5
  have red1_5 : g.r 1 5 = (if (e.getLsbD 12) then 1 else 0) := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5 <;> simp [hp] <;> omega
  have be1_6 : (e.getLsbD 13) = decide (0 < g.r 1 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_6 : g.r 1 6 + g.b 1 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 6
  have red1_6 : g.r 1 6 = (if (e.getLsbD 13) then 1 else 0) := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6 <;> simp [hp] <;> omega
  have be1_7 : (e.getLsbD 14) = decide (0 < g.r 1 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_7 : g.r 1 7 + g.b 1 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 7
  have red1_7 : g.r 1 7 = (if (e.getLsbD 14) then 1 else 0) := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7 <;> simp [hp] <;> omega
  have be1_8 : (e.getLsbD 15) = decide (0 < g.r 1 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_8 : g.r 1 8 + g.b 1 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 8
  have red1_8 : g.r 1 8 = (if (e.getLsbD 15) then 1 else 0) := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8 <;> simp [hp] <;> omega
  have be1_9 : (e.getLsbD 16) = decide (0 < g.r 1 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot1_9 : g.r 1 9 + g.b 1 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (1 : Fin 10) 9
  have red1_9 : g.r 1 9 = (if (e.getLsbD 16) then 1 else 0) := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9 <;> simp [hp] <;> omega
  have be2_3 : (e.getLsbD 17) = decide (0 < g.r 2 3) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_3 : g.r 2 3 + g.b 2 3 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 3
  have red2_3 : g.r 2 3 = (if (e.getLsbD 17) then 1 else 0) := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3 <;> simp [hp] <;> omega
  have be2_4 : (e.getLsbD 18) = decide (0 < g.r 2 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_4 : g.r 2 4 + g.b 2 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 4
  have red2_4 : g.r 2 4 = (if (e.getLsbD 18) then 1 else 0) := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4 <;> simp [hp] <;> omega
  have be2_5 : (e.getLsbD 19) = decide (0 < g.r 2 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_5 : g.r 2 5 + g.b 2 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 5
  have red2_5 : g.r 2 5 = (if (e.getLsbD 19) then 1 else 0) := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5 <;> simp [hp] <;> omega
  have be2_6 : (e.getLsbD 20) = decide (0 < g.r 2 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_6 : g.r 2 6 + g.b 2 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 6
  have red2_6 : g.r 2 6 = (if (e.getLsbD 20) then 1 else 0) := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6 <;> simp [hp] <;> omega
  have be2_7 : (e.getLsbD 21) = decide (0 < g.r 2 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_7 : g.r 2 7 + g.b 2 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 7
  have red2_7 : g.r 2 7 = (if (e.getLsbD 21) then 1 else 0) := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7 <;> simp [hp] <;> omega
  have be2_8 : (e.getLsbD 22) = decide (0 < g.r 2 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_8 : g.r 2 8 + g.b 2 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 8
  have red2_8 : g.r 2 8 = (if (e.getLsbD 22) then 1 else 0) := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8 <;> simp [hp] <;> omega
  have be2_9 : (e.getLsbD 23) = decide (0 < g.r 2 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot2_9 : g.r 2 9 + g.b 2 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (2 : Fin 10) 9
  have red2_9 : g.r 2 9 = (if (e.getLsbD 23) then 1 else 0) := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9 <;> simp [hp] <;> omega
  have be3_4 : (e.getLsbD 24) = decide (0 < g.r 3 4) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_4 : g.r 3 4 + g.b 3 4 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 4
  have red3_4 : g.r 3 4 = (if (e.getLsbD 24) then 1 else 0) := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4 <;> simp [hp] <;> omega
  have be3_5 : (e.getLsbD 25) = decide (0 < g.r 3 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_5 : g.r 3 5 + g.b 3 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 5
  have red3_5 : g.r 3 5 = (if (e.getLsbD 25) then 1 else 0) := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5 <;> simp [hp] <;> omega
  have be3_6 : (e.getLsbD 26) = decide (0 < g.r 3 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_6 : g.r 3 6 + g.b 3 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 6
  have red3_6 : g.r 3 6 = (if (e.getLsbD 26) then 1 else 0) := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6 <;> simp [hp] <;> omega
  have be3_7 : (e.getLsbD 27) = decide (0 < g.r 3 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_7 : g.r 3 7 + g.b 3 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 7
  have red3_7 : g.r 3 7 = (if (e.getLsbD 27) then 1 else 0) := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7 <;> simp [hp] <;> omega
  have be3_8 : (e.getLsbD 28) = decide (0 < g.r 3 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_8 : g.r 3 8 + g.b 3 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 8
  have red3_8 : g.r 3 8 = (if (e.getLsbD 28) then 1 else 0) := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8 <;> simp [hp] <;> omega
  have be3_9 : (e.getLsbD 29) = decide (0 < g.r 3 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot3_9 : g.r 3 9 + g.b 3 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (3 : Fin 10) 9
  have red3_9 : g.r 3 9 = (if (e.getLsbD 29) then 1 else 0) := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9 <;> simp [hp] <;> omega
  have be4_5 : (e.getLsbD 30) = decide (0 < g.r 4 5) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_5 : g.r 4 5 + g.b 4 5 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 5
  have red4_5 : g.r 4 5 = (if (e.getLsbD 30) then 1 else 0) := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5 <;> simp [hp] <;> omega
  have be4_6 : (e.getLsbD 31) = decide (0 < g.r 4 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_6 : g.r 4 6 + g.b 4 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 6
  have red4_6 : g.r 4 6 = (if (e.getLsbD 31) then 1 else 0) := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6 <;> simp [hp] <;> omega
  have be4_7 : (e.getLsbD 32) = decide (0 < g.r 4 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_7 : g.r 4 7 + g.b 4 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 7
  have red4_7 : g.r 4 7 = (if (e.getLsbD 32) then 1 else 0) := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7 <;> simp [hp] <;> omega
  have be4_8 : (e.getLsbD 33) = decide (0 < g.r 4 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_8 : g.r 4 8 + g.b 4 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 8
  have red4_8 : g.r 4 8 = (if (e.getLsbD 33) then 1 else 0) := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8 <;> simp [hp] <;> omega
  have be4_9 : (e.getLsbD 34) = decide (0 < g.r 4 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot4_9 : g.r 4 9 + g.b 4 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (4 : Fin 10) 9
  have red4_9 : g.r 4 9 = (if (e.getLsbD 34) then 1 else 0) := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9 <;> simp [hp] <;> omega
  have be5_6 : (e.getLsbD 35) = decide (0 < g.r 5 6) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_6 : g.r 5 6 + g.b 5 6 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 6
  have red5_6 : g.r 5 6 = (if (e.getLsbD 35) then 1 else 0) := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6 <;> simp [hp] <;> omega
  have be5_7 : (e.getLsbD 36) = decide (0 < g.r 5 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_7 : g.r 5 7 + g.b 5 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 7
  have red5_7 : g.r 5 7 = (if (e.getLsbD 36) then 1 else 0) := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7 <;> simp [hp] <;> omega
  have be5_8 : (e.getLsbD 37) = decide (0 < g.r 5 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_8 : g.r 5 8 + g.b 5 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 8
  have red5_8 : g.r 5 8 = (if (e.getLsbD 37) then 1 else 0) := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8 <;> simp [hp] <;> omega
  have be5_9 : (e.getLsbD 38) = decide (0 < g.r 5 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot5_9 : g.r 5 9 + g.b 5 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (5 : Fin 10) 9
  have red5_9 : g.r 5 9 = (if (e.getLsbD 38) then 1 else 0) := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9 <;> simp [hp] <;> omega
  have be6_7 : (e.getLsbD 39) = decide (0 < g.r 6 7) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_7 : g.r 6 7 + g.b 6 7 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 7
  have red6_7 : g.r 6 7 = (if (e.getLsbD 39) then 1 else 0) := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7 <;> simp [hp] <;> omega
  have be6_8 : (e.getLsbD 40) = decide (0 < g.r 6 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_8 : g.r 6 8 + g.b 6 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 8
  have red6_8 : g.r 6 8 = (if (e.getLsbD 40) then 1 else 0) := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8 <;> simp [hp] <;> omega
  have be6_9 : (e.getLsbD 41) = decide (0 < g.r 6 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot6_9 : g.r 6 9 + g.b 6 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (6 : Fin 10) 9
  have red6_9 : g.r 6 9 = (if (e.getLsbD 41) then 1 else 0) := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9 <;> simp [hp] <;> omega
  have be7_8 : (e.getLsbD 42) = decide (0 < g.r 7 8) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_8 : g.r 7 8 + g.b 7 8 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 8
  have red7_8 : g.r 7 8 = (if (e.getLsbD 42) then 1 else 0) := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8 <;> simp [hp] <;> omega
  have be7_9 : (e.getLsbD 43) = decide (0 < g.r 7 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot7_9 : g.r 7 9 + g.b 7 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (7 : Fin 10) 9
  have red7_9 : g.r 7 9 = (if (e.getLsbD 43) then 1 else 0) := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9 <;> simp [hp] <;> omega
  have be8_9 : (e.getLsbD 44) = decide (0 < g.r 8 9) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot8_9 : g.r 8 9 + g.b 8 9 = 1 := by
    simpa [totalBound, Fin.ext_iff] using h (8 : Fin 10) 9
  have red8_9 : g.r 8 9 = (if (e.getLsbD 44) then 1 else 0) := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9 <;> simp [hp] <;> omega
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0)
  have rd0 : BitVec.ofNat 4 (deg g.r 0) = d0 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 0 0 + (g.r 0 1 + (g.r 0 2 + (g.r 0 3 + (g.r 0 4 + (g.r 0 5 + (g.r 0 6 + (g.r 0 7 + (g.r 0 8 + (g.r 0 9 + (0))))))))))) = _
    simp only [g.rdiag, hmode, red0_2, red0_3, red0_4, red0_5, red0_6, red0_7, red0_8, red0_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d0]
    rw [edge01]
    simp only [ite_true, if_pos rfl]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum0 : deg g.r 0 + deg g.b 0 = 10 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 0
    exact ht
  have rh0 : deg g.r 0 < 16 := by omega
  have bh0 : deg g.b 0 < 16 := by omega
  have bd0 : (10 : BitVec 4) - d0 = BitVec.ofNat 4 (deg g.b 0) := by
    rw [← rd0]
    exact total_blue_bitvec sum0
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0)
  have rd1 : BitVec.ofNat 4 (deg g.r 1) = d1 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 1 0 + (g.r 1 1 + (g.r 1 2 + (g.r 1 3 + (g.r 1 4 + (g.r 1 5 + (g.r 1 6 + (g.r 1 7 + (g.r 1 8 + (g.r 1 9 + (0))))))))))) = _
    simp only [g.rsym 1 0, hmode, g.rdiag, red1_2, red1_3, red1_4, red1_5, red1_6, red1_7, red1_8, red1_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d1]
    rw [edge01]
    simp only [ite_true, if_pos rfl]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum1 : deg g.r 1 + deg g.b 1 = 10 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 1
    exact ht
  have rh1 : deg g.r 1 < 16 := by omega
  have bh1 : deg g.b 1 < 16 := by omega
  have bd1 : (10 : BitVec 4) - d1 = BitVec.ofNat 4 (deg g.b 1) := by
    rw [← rd1]
    exact total_blue_bitvec sum1
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  have rd2 : BitVec.ofNat 4 (deg g.r 2) = d2 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 2 0 + (g.r 2 1 + (g.r 2 2 + (g.r 2 3 + (g.r 2 4 + (g.r 2 5 + (g.r 2 6 + (g.r 2 7 + (g.r 2 8 + (g.r 2 9 + (0))))))))))) = _
    simp only [g.rsym 2 0, red0_2, g.rsym 2 1, red1_2, g.rdiag, red2_3, red2_4, red2_5, red2_6, red2_7, red2_8, red2_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d2]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum2 : deg g.r 2 + deg g.b 2 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 2
    exact ht
  have rh2 : deg g.r 2 < 16 := by omega
  have bh2 : deg g.b 2 < 16 := by omega
  have bd2 : (9 : BitVec 4) - d2 = BitVec.ofNat 4 (deg g.b 2) := by
    rw [← rd2]
    exact total_blue_bitvec sum2
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  have rd3 : BitVec.ofNat 4 (deg g.r 3) = d3 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 3 0 + (g.r 3 1 + (g.r 3 2 + (g.r 3 3 + (g.r 3 4 + (g.r 3 5 + (g.r 3 6 + (g.r 3 7 + (g.r 3 8 + (g.r 3 9 + (0))))))))))) = _
    simp only [g.rsym 3 0, red0_3, g.rsym 3 1, red1_3, g.rsym 3 2, red2_3, g.rdiag, red3_4, red3_5, red3_6, red3_7, red3_8, red3_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d3]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum3 : deg g.r 3 + deg g.b 3 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 3
    exact ht
  have rh3 : deg g.r 3 < 16 := by omega
  have bh3 : deg g.b 3 < 16 := by omega
  have bd3 : (9 : BitVec 4) - d3 = BitVec.ofNat 4 (deg g.b 3) := by
    rw [← rd3]
    exact total_blue_bitvec sum3
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  have rd4 : BitVec.ofNat 4 (deg g.r 4) = d4 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 4 0 + (g.r 4 1 + (g.r 4 2 + (g.r 4 3 + (g.r 4 4 + (g.r 4 5 + (g.r 4 6 + (g.r 4 7 + (g.r 4 8 + (g.r 4 9 + (0))))))))))) = _
    simp only [g.rsym 4 0, red0_4, g.rsym 4 1, red1_4, g.rsym 4 2, red2_4, g.rsym 4 3, red3_4, g.rdiag, red4_5, red4_6, red4_7, red4_8, red4_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d4]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum4 : deg g.r 4 + deg g.b 4 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 4
    exact ht
  have rh4 : deg g.r 4 < 16 := by omega
  have bh4 : deg g.b 4 < 16 := by omega
  have bd4 : (9 : BitVec 4) - d4 = BitVec.ofNat 4 (deg g.b 4) := by
    rw [← rd4]
    exact total_blue_bitvec sum4
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  have rd5 : BitVec.ofNat 4 (deg g.r 5) = d5 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 5 0 + (g.r 5 1 + (g.r 5 2 + (g.r 5 3 + (g.r 5 4 + (g.r 5 5 + (g.r 5 6 + (g.r 5 7 + (g.r 5 8 + (g.r 5 9 + (0))))))))))) = _
    simp only [g.rsym 5 0, red0_5, g.rsym 5 1, red1_5, g.rsym 5 2, red2_5, g.rsym 5 3, red3_5, g.rsym 5 4, red4_5, g.rdiag, red5_6, red5_7, red5_8, red5_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d5]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum5 : deg g.r 5 + deg g.b 5 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 5
    exact ht
  have rh5 : deg g.r 5 < 16 := by omega
  have bh5 : deg g.b 5 < 16 := by omega
  have bd5 : (9 : BitVec 4) - d5 = BitVec.ofNat 4 (deg g.b 5) := by
    rw [← rd5]
    exact total_blue_bitvec sum5
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  have rd6 : BitVec.ofNat 4 (deg g.r 6) = d6 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 6 0 + (g.r 6 1 + (g.r 6 2 + (g.r 6 3 + (g.r 6 4 + (g.r 6 5 + (g.r 6 6 + (g.r 6 7 + (g.r 6 8 + (g.r 6 9 + (0))))))))))) = _
    simp only [g.rsym 6 0, red0_6, g.rsym 6 1, red1_6, g.rsym 6 2, red2_6, g.rsym 6 3, red3_6, g.rsym 6 4, red4_6, g.rsym 6 5, red5_6, g.rdiag, red6_7, red6_8, red6_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d6]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum6 : deg g.r 6 + deg g.b 6 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 6
    exact ht
  have rh6 : deg g.r 6 < 16 := by omega
  have bh6 : deg g.b 6 < 16 := by omega
  have bd6 : (9 : BitVec 4) - d6 = BitVec.ofNat 4 (deg g.b 6) := by
    rw [← rd6]
    exact total_blue_bitvec sum6
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  have rd7 : BitVec.ofNat 4 (deg g.r 7) = d7 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 7 0 + (g.r 7 1 + (g.r 7 2 + (g.r 7 3 + (g.r 7 4 + (g.r 7 5 + (g.r 7 6 + (g.r 7 7 + (g.r 7 8 + (g.r 7 9 + (0))))))))))) = _
    simp only [g.rsym 7 0, red0_7, g.rsym 7 1, red1_7, g.rsym 7 2, red2_7, g.rsym 7 3, red3_7, g.rsym 7 4, red4_7, g.rsym 7 5, red5_7, g.rsym 7 6, red6_7, g.rdiag, red7_8, red7_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d7]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum7 : deg g.r 7 + deg g.b 7 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 7
    exact ht
  have rh7 : deg g.r 7 < 16 := by omega
  have bh7 : deg g.b 7 < 16 := by omega
  have bd7 : (9 : BitVec 4) - d7 = BitVec.ofNat 4 (deg g.b 7) := by
    rw [← rd7]
    exact total_blue_bitvec sum7
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd8 : BitVec.ofNat 4 (deg g.r 8) = d8 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 8 0 + (g.r 8 1 + (g.r 8 2 + (g.r 8 3 + (g.r 8 4 + (g.r 8 5 + (g.r 8 6 + (g.r 8 7 + (g.r 8 8 + (g.r 8 9 + (0))))))))))) = _
    simp only [g.rsym 8 0, red0_8, g.rsym 8 1, red1_8, g.rsym 8 2, red2_8, g.rsym 8 3, red3_8, g.rsym 8 4, red4_8, g.rsym 8 5, red5_8, g.rsym 8 6, red6_8, g.rsym 8 7, red7_8, g.rdiag, red8_9, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d8]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum8 : deg g.r 8 + deg g.b 8 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 8
    exact ht
  have rh8 : deg g.r 8 < 16 := by omega
  have bh8 : deg g.b 8 < 16 := by omega
  have bd8 : (9 : BitVec 4) - d8 = BitVec.ofNat 4 (deg g.b 8) := by
    rw [← rd8]
    exact total_blue_bitvec sum8
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  have rd9 : BitVec.ofNat 4 (deg g.r 9) = d9 := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 (g.r 9 0 + (g.r 9 1 + (g.r 9 2 + (g.r 9 3 + (g.r 9 4 + (g.r 9 5 + (g.r 9 6 + (g.r 9 7 + (g.r 9 8 + (g.r 9 9 + (0))))))))))) = _
    simp only [g.rsym 9 0, red0_9, g.rsym 9 1, red1_9, g.rsym 9 2, red2_9, g.rsym 9 3, red3_9, g.rsym 9 4, red4_9, g.rsym 9 5, red5_9, g.rsym 9 6, red6_9, g.rsym 9 7, red7_9, g.rsym 9 8, red8_9, g.rdiag, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d9]
    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]
    first | (simp only [BitVec.add_assoc]; done) | ac_rfl
  have sum9 : deg g.r 9 + deg g.b 9 = 9 := by
    have h' : OneDoubling g (0 : Fin 10) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin 10, totalBound (fun i j : Fin 10 => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' 9
    exact ht
  have rh9 : deg g.r 9 < 16 := by omega
  have bh9 : deg g.b 9 < 16 := by omega
  have bd9 : (9 : BitVec 4) - d9 = BitVec.ofNat 4 (deg g.b 9) := by
    rw [← rd9]
    exact total_blue_bitvec sum9
  have atom0_1 : (if (e.getLsbD 0) then d0 != d1 else ((10 : BitVec 4) - d0) != ((10 : BitVec 4) - d1)) = true := by
    rw [be0_1]
    by_cases hp : 0 < g.r 0 1
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd1]
      exact ofNat4_ne rh0 rh1 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd1]
      exact ofNat4_ne bh0 bh1 (g.blocal _ _ (by omega))
  have extraBlue : (((10 : BitVec 4) - d0) != ((10 : BitVec 4) - d1)) = true := by
    simp only [bne_iff_ne, bd0, bd1]
    exact ofNat4_ne bh0 bh1 (g.blocal _ _ (by omega))
  have atom0_2 : (if (e.getLsbD 1) then d0 != d2 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d2)) = true := by
    rw [be0_2]
    by_cases hp : 0 < g.r 0 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd2]
      exact ofNat4_ne rh0 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd2]
      exact ofNat4_ne bh0 bh2 (g.blocal _ _ (by omega))
  have atom0_3 : (if (e.getLsbD 2) then d0 != d3 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d3)) = true := by
    rw [be0_3]
    by_cases hp : 0 < g.r 0 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd3]
      exact ofNat4_ne rh0 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd3]
      exact ofNat4_ne bh0 bh3 (g.blocal _ _ (by omega))
  have atom0_4 : (if (e.getLsbD 3) then d0 != d4 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d4)) = true := by
    rw [be0_4]
    by_cases hp : 0 < g.r 0 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd4]
      exact ofNat4_ne rh0 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd4]
      exact ofNat4_ne bh0 bh4 (g.blocal _ _ (by omega))
  have atom0_5 : (if (e.getLsbD 4) then d0 != d5 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d5)) = true := by
    rw [be0_5]
    by_cases hp : 0 < g.r 0 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd5]
      exact ofNat4_ne rh0 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd5]
      exact ofNat4_ne bh0 bh5 (g.blocal _ _ (by omega))
  have atom0_6 : (if (e.getLsbD 5) then d0 != d6 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d6)) = true := by
    rw [be0_6]
    by_cases hp : 0 < g.r 0 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd6]
      exact ofNat4_ne rh0 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd6]
      exact ofNat4_ne bh0 bh6 (g.blocal _ _ (by omega))
  have atom0_7 : (if (e.getLsbD 6) then d0 != d7 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d7)) = true := by
    rw [be0_7]
    by_cases hp : 0 < g.r 0 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd7]
      exact ofNat4_ne rh0 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd7]
      exact ofNat4_ne bh0 bh7 (g.blocal _ _ (by omega))
  have atom0_8 : (if (e.getLsbD 7) then d0 != d8 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d8)) = true := by
    rw [be0_8]
    by_cases hp : 0 < g.r 0 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd8]
      exact ofNat4_ne rh0 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd8]
      exact ofNat4_ne bh0 bh8 (g.blocal _ _ (by omega))
  have atom0_9 : (if (e.getLsbD 8) then d0 != d9 else ((10 : BitVec 4) - d0) != ((9 : BitVec 4) - d9)) = true := by
    rw [be0_9]
    by_cases hp : 0 < g.r 0 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd0, ← rd9]
      exact ofNat4_ne rh0 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd0, bd9]
      exact ofNat4_ne bh0 bh9 (g.blocal _ _ (by omega))
  have atom1_2 : (if (e.getLsbD 9) then d1 != d2 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d2)) = true := by
    rw [be1_2]
    by_cases hp : 0 < g.r 1 2
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd2]
      exact ofNat4_ne rh1 rh2 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd2]
      exact ofNat4_ne bh1 bh2 (g.blocal _ _ (by omega))
  have atom1_3 : (if (e.getLsbD 10) then d1 != d3 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d3)) = true := by
    rw [be1_3]
    by_cases hp : 0 < g.r 1 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd3]
      exact ofNat4_ne rh1 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd3]
      exact ofNat4_ne bh1 bh3 (g.blocal _ _ (by omega))
  have atom1_4 : (if (e.getLsbD 11) then d1 != d4 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d4)) = true := by
    rw [be1_4]
    by_cases hp : 0 < g.r 1 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd4]
      exact ofNat4_ne rh1 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd4]
      exact ofNat4_ne bh1 bh4 (g.blocal _ _ (by omega))
  have atom1_5 : (if (e.getLsbD 12) then d1 != d5 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d5)) = true := by
    rw [be1_5]
    by_cases hp : 0 < g.r 1 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd5]
      exact ofNat4_ne rh1 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd5]
      exact ofNat4_ne bh1 bh5 (g.blocal _ _ (by omega))
  have atom1_6 : (if (e.getLsbD 13) then d1 != d6 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d6)) = true := by
    rw [be1_6]
    by_cases hp : 0 < g.r 1 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd6]
      exact ofNat4_ne rh1 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd6]
      exact ofNat4_ne bh1 bh6 (g.blocal _ _ (by omega))
  have atom1_7 : (if (e.getLsbD 14) then d1 != d7 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d7)) = true := by
    rw [be1_7]
    by_cases hp : 0 < g.r 1 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd7]
      exact ofNat4_ne rh1 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd7]
      exact ofNat4_ne bh1 bh7 (g.blocal _ _ (by omega))
  have atom1_8 : (if (e.getLsbD 15) then d1 != d8 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d8)) = true := by
    rw [be1_8]
    by_cases hp : 0 < g.r 1 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd8]
      exact ofNat4_ne rh1 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd8]
      exact ofNat4_ne bh1 bh8 (g.blocal _ _ (by omega))
  have atom1_9 : (if (e.getLsbD 16) then d1 != d9 else ((10 : BitVec 4) - d1) != ((9 : BitVec 4) - d9)) = true := by
    rw [be1_9]
    by_cases hp : 0 < g.r 1 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd1, ← rd9]
      exact ofNat4_ne rh1 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd1, bd9]
      exact ofNat4_ne bh1 bh9 (g.blocal _ _ (by omega))
  have atom2_3 : (if (e.getLsbD 17) then d2 != d3 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d3)) = true := by
    rw [be2_3]
    by_cases hp : 0 < g.r 2 3
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd3]
      exact ofNat4_ne rh2 rh3 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd3]
      exact ofNat4_ne bh2 bh3 (g.blocal _ _ (by omega))
  have atom2_4 : (if (e.getLsbD 18) then d2 != d4 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d4)) = true := by
    rw [be2_4]
    by_cases hp : 0 < g.r 2 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd4]
      exact ofNat4_ne rh2 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd4]
      exact ofNat4_ne bh2 bh4 (g.blocal _ _ (by omega))
  have atom2_5 : (if (e.getLsbD 19) then d2 != d5 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d5)) = true := by
    rw [be2_5]
    by_cases hp : 0 < g.r 2 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd5]
      exact ofNat4_ne rh2 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd5]
      exact ofNat4_ne bh2 bh5 (g.blocal _ _ (by omega))
  have atom2_6 : (if (e.getLsbD 20) then d2 != d6 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d6)) = true := by
    rw [be2_6]
    by_cases hp : 0 < g.r 2 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd6]
      exact ofNat4_ne rh2 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd6]
      exact ofNat4_ne bh2 bh6 (g.blocal _ _ (by omega))
  have atom2_7 : (if (e.getLsbD 21) then d2 != d7 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d7)) = true := by
    rw [be2_7]
    by_cases hp : 0 < g.r 2 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd7]
      exact ofNat4_ne rh2 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd7]
      exact ofNat4_ne bh2 bh7 (g.blocal _ _ (by omega))
  have atom2_8 : (if (e.getLsbD 22) then d2 != d8 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d8)) = true := by
    rw [be2_8]
    by_cases hp : 0 < g.r 2 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd8]
      exact ofNat4_ne rh2 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd8]
      exact ofNat4_ne bh2 bh8 (g.blocal _ _ (by omega))
  have atom2_9 : (if (e.getLsbD 23) then d2 != d9 else ((9 : BitVec 4) - d2) != ((9 : BitVec 4) - d9)) = true := by
    rw [be2_9]
    by_cases hp : 0 < g.r 2 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd2, ← rd9]
      exact ofNat4_ne rh2 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd2, bd9]
      exact ofNat4_ne bh2 bh9 (g.blocal _ _ (by omega))
  have atom3_4 : (if (e.getLsbD 24) then d3 != d4 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d4)) = true := by
    rw [be3_4]
    by_cases hp : 0 < g.r 3 4
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd4]
      exact ofNat4_ne rh3 rh4 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd4]
      exact ofNat4_ne bh3 bh4 (g.blocal _ _ (by omega))
  have atom3_5 : (if (e.getLsbD 25) then d3 != d5 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d5)) = true := by
    rw [be3_5]
    by_cases hp : 0 < g.r 3 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd5]
      exact ofNat4_ne rh3 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd5]
      exact ofNat4_ne bh3 bh5 (g.blocal _ _ (by omega))
  have atom3_6 : (if (e.getLsbD 26) then d3 != d6 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d6)) = true := by
    rw [be3_6]
    by_cases hp : 0 < g.r 3 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd6]
      exact ofNat4_ne rh3 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd6]
      exact ofNat4_ne bh3 bh6 (g.blocal _ _ (by omega))
  have atom3_7 : (if (e.getLsbD 27) then d3 != d7 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d7)) = true := by
    rw [be3_7]
    by_cases hp : 0 < g.r 3 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd7]
      exact ofNat4_ne rh3 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd7]
      exact ofNat4_ne bh3 bh7 (g.blocal _ _ (by omega))
  have atom3_8 : (if (e.getLsbD 28) then d3 != d8 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d8)) = true := by
    rw [be3_8]
    by_cases hp : 0 < g.r 3 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd8]
      exact ofNat4_ne rh3 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd8]
      exact ofNat4_ne bh3 bh8 (g.blocal _ _ (by omega))
  have atom3_9 : (if (e.getLsbD 29) then d3 != d9 else ((9 : BitVec 4) - d3) != ((9 : BitVec 4) - d9)) = true := by
    rw [be3_9]
    by_cases hp : 0 < g.r 3 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd3, ← rd9]
      exact ofNat4_ne rh3 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd3, bd9]
      exact ofNat4_ne bh3 bh9 (g.blocal _ _ (by omega))
  have atom4_5 : (if (e.getLsbD 30) then d4 != d5 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d5)) = true := by
    rw [be4_5]
    by_cases hp : 0 < g.r 4 5
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd5]
      exact ofNat4_ne rh4 rh5 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd5]
      exact ofNat4_ne bh4 bh5 (g.blocal _ _ (by omega))
  have atom4_6 : (if (e.getLsbD 31) then d4 != d6 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d6)) = true := by
    rw [be4_6]
    by_cases hp : 0 < g.r 4 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd6]
      exact ofNat4_ne rh4 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd6]
      exact ofNat4_ne bh4 bh6 (g.blocal _ _ (by omega))
  have atom4_7 : (if (e.getLsbD 32) then d4 != d7 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d7)) = true := by
    rw [be4_7]
    by_cases hp : 0 < g.r 4 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd7]
      exact ofNat4_ne rh4 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd7]
      exact ofNat4_ne bh4 bh7 (g.blocal _ _ (by omega))
  have atom4_8 : (if (e.getLsbD 33) then d4 != d8 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d8)) = true := by
    rw [be4_8]
    by_cases hp : 0 < g.r 4 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd8]
      exact ofNat4_ne rh4 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd8]
      exact ofNat4_ne bh4 bh8 (g.blocal _ _ (by omega))
  have atom4_9 : (if (e.getLsbD 34) then d4 != d9 else ((9 : BitVec 4) - d4) != ((9 : BitVec 4) - d9)) = true := by
    rw [be4_9]
    by_cases hp : 0 < g.r 4 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd4, ← rd9]
      exact ofNat4_ne rh4 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd4, bd9]
      exact ofNat4_ne bh4 bh9 (g.blocal _ _ (by omega))
  have atom5_6 : (if (e.getLsbD 35) then d5 != d6 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d6)) = true := by
    rw [be5_6]
    by_cases hp : 0 < g.r 5 6
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd6]
      exact ofNat4_ne rh5 rh6 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd6]
      exact ofNat4_ne bh5 bh6 (g.blocal _ _ (by omega))
  have atom5_7 : (if (e.getLsbD 36) then d5 != d7 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d7)) = true := by
    rw [be5_7]
    by_cases hp : 0 < g.r 5 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd7]
      exact ofNat4_ne rh5 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd7]
      exact ofNat4_ne bh5 bh7 (g.blocal _ _ (by omega))
  have atom5_8 : (if (e.getLsbD 37) then d5 != d8 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d8)) = true := by
    rw [be5_8]
    by_cases hp : 0 < g.r 5 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd8]
      exact ofNat4_ne rh5 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd8]
      exact ofNat4_ne bh5 bh8 (g.blocal _ _ (by omega))
  have atom5_9 : (if (e.getLsbD 38) then d5 != d9 else ((9 : BitVec 4) - d5) != ((9 : BitVec 4) - d9)) = true := by
    rw [be5_9]
    by_cases hp : 0 < g.r 5 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd5, ← rd9]
      exact ofNat4_ne rh5 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd5, bd9]
      exact ofNat4_ne bh5 bh9 (g.blocal _ _ (by omega))
  have atom6_7 : (if (e.getLsbD 39) then d6 != d7 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d7)) = true := by
    rw [be6_7]
    by_cases hp : 0 < g.r 6 7
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd7]
      exact ofNat4_ne rh6 rh7 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd7]
      exact ofNat4_ne bh6 bh7 (g.blocal _ _ (by omega))
  have atom6_8 : (if (e.getLsbD 40) then d6 != d8 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d8)) = true := by
    rw [be6_8]
    by_cases hp : 0 < g.r 6 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd8]
      exact ofNat4_ne rh6 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd8]
      exact ofNat4_ne bh6 bh8 (g.blocal _ _ (by omega))
  have atom6_9 : (if (e.getLsbD 41) then d6 != d9 else ((9 : BitVec 4) - d6) != ((9 : BitVec 4) - d9)) = true := by
    rw [be6_9]
    by_cases hp : 0 < g.r 6 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd6, ← rd9]
      exact ofNat4_ne rh6 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd6, bd9]
      exact ofNat4_ne bh6 bh9 (g.blocal _ _ (by omega))
  have atom7_8 : (if (e.getLsbD 42) then d7 != d8 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d8)) = true := by
    rw [be7_8]
    by_cases hp : 0 < g.r 7 8
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd8]
      exact ofNat4_ne rh7 rh8 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd8]
      exact ofNat4_ne bh7 bh8 (g.blocal _ _ (by omega))
  have atom7_9 : (if (e.getLsbD 43) then d7 != d9 else ((9 : BitVec 4) - d7) != ((9 : BitVec 4) - d9)) = true := by
    rw [be7_9]
    by_cases hp : 0 < g.r 7 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd7, ← rd9]
      exact ofNat4_ne rh7 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd7, bd9]
      exact ofNat4_ne bh7 bh9 (g.blocal _ _ (by omega))
  have atom8_9 : (if (e.getLsbD 44) then d8 != d9 else ((9 : BitVec 4) - d8) != ((9 : BitVec 4) - d9)) = true := by
    rw [be8_9]
    by_cases hp : 0 < g.r 8 9
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd8, ← rd9]
      exact ofNat4_ne rh8 rh9 (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd8, bd9]
      exact ofNat4_ne bh8 bh9 (g.blocal _ _ (by omega))
  have order0 : decide (d0 < d1) = true := by
    rw [decide_eq_true_eq, ← rd0, ← rd1]
    exact deg_lt_bv g rh0 rh1 (hs 0 1 (by decide) (by decide))
  have order2 : decide (d2 < d3) = true := by
    rw [decide_eq_true_eq, ← rd2, ← rd3]
    exact deg_lt_bv g rh2 rh3 (hs 2 3 (by decide) (by decide))
  have order3 : decide (d3 < d4) = true := by
    rw [decide_eq_true_eq, ← rd3, ← rd4]
    exact deg_lt_bv g rh3 rh4 (hs 3 4 (by decide) (by decide))
  have order4 : decide (d4 < d5) = true := by
    rw [decide_eq_true_eq, ← rd4, ← rd5]
    exact deg_lt_bv g rh4 rh5 (hs 4 5 (by decide) (by decide))
  have order5 : decide (d5 < d6) = true := by
    rw [decide_eq_true_eq, ← rd5, ← rd6]
    exact deg_lt_bv g rh5 rh6 (hs 5 6 (by decide) (by decide))
  have order6 : decide (d6 < d7) = true := by
    rw [decide_eq_true_eq, ← rd6, ← rd7]
    exact deg_lt_bv g rh6 rh7 (hs 6 7 (by decide) (by decide))
  have order7 : decide (d7 < d8) = true := by
    rw [decide_eq_true_eq, ← rd7, ← rd8]
    exact deg_lt_bv g rh7 rh8 (hs 7 8 (by decide) (by decide))
  have order8 : decide (d8 < d9) = true := by
    rw [decide_eq_true_eq, ← rd8, ← rd9]
    exact deg_lt_bv g rh8 rh9 (hs 8 9 (by decide) (by decide))
  have ok : DoubledSAT.ok10mixed e = true := by
    unfold DoubledSAT.ok10mixed
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨atom0_1,edge01⟩,extraBlue⟩,atom0_2⟩,atom0_3⟩,atom0_4⟩,atom0_5⟩,atom0_6⟩,atom0_7⟩,atom0_8⟩,atom0_9⟩,atom1_2⟩,atom1_3⟩,atom1_4⟩,atom1_5⟩,atom1_6⟩,atom1_7⟩,atom1_8⟩,atom1_9⟩,atom2_3⟩,atom2_4⟩,atom2_5⟩,atom2_6⟩,atom2_7⟩,atom2_8⟩,atom2_9⟩,atom3_4⟩,atom3_5⟩,atom3_6⟩,atom3_7⟩,atom3_8⟩,atom3_9⟩,atom4_5⟩,atom4_6⟩,atom4_7⟩,atom4_8⟩,atom4_9⟩,atom5_6⟩,atom5_7⟩,atom5_8⟩,atom5_9⟩,atom6_7⟩,atom6_8⟩,atom6_9⟩,atom7_8⟩,atom7_9⟩,atom8_9⟩,order0⟩,order2⟩,order3⟩,order4⟩,order5⟩,order6⟩,order7⟩,order8⟩
  rw [DoubledSAT.no10mixed e] at ok
  contradiction

end Doubled1500
