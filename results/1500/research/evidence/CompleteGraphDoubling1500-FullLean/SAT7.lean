import Std.Tactic.BVDecide
set_option maxHeartbeats 0
namespace DoubledSAT
def ok7none (e : BitVec 21) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0)
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0)
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d1)) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (6 : BitVec 4) - d0) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d1 != d2 else ( (6 : BitVec 4) - d1) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 7) then d1 != d3 else ( (6 : BitVec 4) - d1) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 8) then d1 != d4 else ( (6 : BitVec 4) - d1) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 9) then d1 != d5 else ( (6 : BitVec 4) - d1) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 10) then d1 != d6 else ( (6 : BitVec 4) - d1) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 11) then d2 != d3 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 12) then d2 != d4 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 13) then d2 != d5 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 14) then d2 != d6 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 15) then d3 != d4 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 16) then d3 != d5 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 17) then d3 != d6 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 18) then d4 != d5 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 19) then d4 != d6 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 20) then d5 != d6 else ( (6 : BitVec 4) - d5) != ( (6 : BitVec 4) - d6)) &&
  (d0 < d1) &&
  (d1 < d2) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6)

theorem no7none (e : BitVec 21) : ok7none e = false := by
  unfold ok7none
  bv_decide (config := { timeout := 30 })

#print axioms no7none

def ok7mono (e : BitVec 21) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + 1
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + 1
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (7 : BitVec 4) - d0) != ( (7 : BitVec 4) - d1)) &&
  (e.getLsbD 0) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d1 != d2 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 7) then d1 != d3 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 8) then d1 != d4 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 9) then d1 != d5 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 10) then d1 != d6 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 11) then d2 != d3 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 12) then d2 != d4 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 13) then d2 != d5 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 14) then d2 != d6 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 15) then d3 != d4 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 16) then d3 != d5 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 17) then d3 != d6 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 18) then d4 != d5 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 19) then d4 != d6 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 20) then d5 != d6 else ( (6 : BitVec 4) - d5) != ( (6 : BitVec 4) - d6)) &&
  (d0 < d1) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6)

theorem no7mono (e : BitVec 21) : ok7mono e = false := by
  unfold ok7mono
  bv_decide (config := { timeout := 30 })

#print axioms no7mono

def ok7mixed (e : BitVec 21) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0)
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0)
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (7 : BitVec 4) - d0) != ( (7 : BitVec 4) - d1)) &&
  (e.getLsbD 0) &&
  ( (7 : BitVec 4) - d0) != ( (7 : BitVec 4) - d1) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (7 : BitVec 4) - d0) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d1 != d2 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d2)) &&
  (if (e.getLsbD 7) then d1 != d3 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 8) then d1 != d4 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 9) then d1 != d5 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 10) then d1 != d6 else ( (7 : BitVec 4) - d1) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 11) then d2 != d3 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d3)) &&
  (if (e.getLsbD 12) then d2 != d4 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 13) then d2 != d5 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 14) then d2 != d6 else ( (6 : BitVec 4) - d2) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 15) then d3 != d4 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d4)) &&
  (if (e.getLsbD 16) then d3 != d5 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 17) then d3 != d6 else ( (6 : BitVec 4) - d3) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 18) then d4 != d5 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d5)) &&
  (if (e.getLsbD 19) then d4 != d6 else ( (6 : BitVec 4) - d4) != ( (6 : BitVec 4) - d6)) &&
  (if (e.getLsbD 20) then d5 != d6 else ( (6 : BitVec 4) - d5) != ( (6 : BitVec 4) - d6)) &&
  (d0 < d1) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6)

theorem no7mixed (e : BitVec 21) : ok7mixed e = false := by
  unfold ok7mixed
  bv_decide (config := { timeout := 30 })

#print axioms no7mixed

end DoubledSAT
