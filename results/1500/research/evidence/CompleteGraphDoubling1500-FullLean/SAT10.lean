import Std.Tactic.BVDecide
set_option maxHeartbeats 0
namespace DoubledSAT
def ok10none (e : BitVec 45) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0)
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0)
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d1)) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d0 != d7 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 7) then d0 != d8 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 8) then d0 != d9 else ( (9 : BitVec 4) - d0) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 9) then d1 != d2 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 10) then d1 != d3 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 11) then d1 != d4 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 12) then d1 != d5 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 13) then d1 != d6 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 14) then d1 != d7 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 15) then d1 != d8 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 16) then d1 != d9 else ( (9 : BitVec 4) - d1) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 17) then d2 != d3 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 18) then d2 != d4 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 19) then d2 != d5 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 20) then d2 != d6 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 21) then d2 != d7 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 22) then d2 != d8 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 23) then d2 != d9 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 24) then d3 != d4 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 25) then d3 != d5 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 26) then d3 != d6 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 27) then d3 != d7 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 28) then d3 != d8 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 29) then d3 != d9 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 30) then d4 != d5 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 31) then d4 != d6 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 32) then d4 != d7 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 33) then d4 != d8 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 34) then d4 != d9 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 35) then d5 != d6 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 36) then d5 != d7 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 37) then d5 != d8 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 38) then d5 != d9 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 39) then d6 != d7 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 40) then d6 != d8 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 41) then d6 != d9 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 42) then d7 != d8 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 43) then d7 != d9 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 44) then d8 != d9 else ( (9 : BitVec 4) - d8) != ( (9 : BitVec 4) - d9)) &&
  (d0 < d1) &&
  (d1 < d2) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6) &&
  (d6 < d7) &&
  (d7 < d8) &&
  (d8 < d9)

theorem no10none (e : BitVec 45) : ok10none e = false := by
  unfold ok10none
  bv_decide (config := { timeout := 30 })

#print axioms no10none

def ok10mono (e : BitVec 45) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0) + 1
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + 1
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (10 : BitVec 4) - d0) != ( (10 : BitVec 4) - d1)) &&
  (e.getLsbD 0) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d0 != d7 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 7) then d0 != d8 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 8) then d0 != d9 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 9) then d1 != d2 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 10) then d1 != d3 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 11) then d1 != d4 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 12) then d1 != d5 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 13) then d1 != d6 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 14) then d1 != d7 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 15) then d1 != d8 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 16) then d1 != d9 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 17) then d2 != d3 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 18) then d2 != d4 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 19) then d2 != d5 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 20) then d2 != d6 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 21) then d2 != d7 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 22) then d2 != d8 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 23) then d2 != d9 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 24) then d3 != d4 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 25) then d3 != d5 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 26) then d3 != d6 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 27) then d3 != d7 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 28) then d3 != d8 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 29) then d3 != d9 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 30) then d4 != d5 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 31) then d4 != d6 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 32) then d4 != d7 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 33) then d4 != d8 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 34) then d4 != d9 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 35) then d5 != d6 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 36) then d5 != d7 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 37) then d5 != d8 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 38) then d5 != d9 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 39) then d6 != d7 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 40) then d6 != d8 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 41) then d6 != d9 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 42) then d7 != d8 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 43) then d7 != d9 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 44) then d8 != d9 else ( (9 : BitVec 4) - d8) != ( (9 : BitVec 4) - d9)) &&
  (d0 < d1) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6) &&
  (d6 < d7) &&
  (d7 < d8) &&
  (d8 < d9)

theorem no10mono (e : BitVec 45) : ok10mono e = false := by
  unfold ok10mono
  bv_decide (config := { timeout := 30 })

#print axioms no10mono

def ok10mixed (e : BitVec 45) : Bool :=
  let d0 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 8) then 1 else 0)
  let d1 : BitVec 4 := (if (e.getLsbD 0) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0)
  let d2 : BitVec 4 := (if (e.getLsbD 1) then 1 else 0) + (if (e.getLsbD 9) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0)
  let d3 : BitVec 4 := (if (e.getLsbD 2) then 1 else 0) + (if (e.getLsbD 10) then 1 else 0) + (if (e.getLsbD 17) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0)
  let d4 : BitVec 4 := (if (e.getLsbD 3) then 1 else 0) + (if (e.getLsbD 11) then 1 else 0) + (if (e.getLsbD 18) then 1 else 0) + (if (e.getLsbD 24) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0)
  let d5 : BitVec 4 := (if (e.getLsbD 4) then 1 else 0) + (if (e.getLsbD 12) then 1 else 0) + (if (e.getLsbD 19) then 1 else 0) + (if (e.getLsbD 25) then 1 else 0) + (if (e.getLsbD 30) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0)
  let d6 : BitVec 4 := (if (e.getLsbD 5) then 1 else 0) + (if (e.getLsbD 13) then 1 else 0) + (if (e.getLsbD 20) then 1 else 0) + (if (e.getLsbD 26) then 1 else 0) + (if (e.getLsbD 31) then 1 else 0) + (if (e.getLsbD 35) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0)
  let d7 : BitVec 4 := (if (e.getLsbD 6) then 1 else 0) + (if (e.getLsbD 14) then 1 else 0) + (if (e.getLsbD 21) then 1 else 0) + (if (e.getLsbD 27) then 1 else 0) + (if (e.getLsbD 32) then 1 else 0) + (if (e.getLsbD 36) then 1 else 0) + (if (e.getLsbD 39) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0)
  let d8 : BitVec 4 := (if (e.getLsbD 7) then 1 else 0) + (if (e.getLsbD 15) then 1 else 0) + (if (e.getLsbD 22) then 1 else 0) + (if (e.getLsbD 28) then 1 else 0) + (if (e.getLsbD 33) then 1 else 0) + (if (e.getLsbD 37) then 1 else 0) + (if (e.getLsbD 40) then 1 else 0) + (if (e.getLsbD 42) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  let d9 : BitVec 4 := (if (e.getLsbD 8) then 1 else 0) + (if (e.getLsbD 16) then 1 else 0) + (if (e.getLsbD 23) then 1 else 0) + (if (e.getLsbD 29) then 1 else 0) + (if (e.getLsbD 34) then 1 else 0) + (if (e.getLsbD 38) then 1 else 0) + (if (e.getLsbD 41) then 1 else 0) + (if (e.getLsbD 43) then 1 else 0) + (if (e.getLsbD 44) then 1 else 0)
  (if (e.getLsbD 0) then d0 != d1 else ( (10 : BitVec 4) - d0) != ( (10 : BitVec 4) - d1)) &&
  (e.getLsbD 0) &&
  ( (10 : BitVec 4) - d0) != ( (10 : BitVec 4) - d1) &&
  (if (e.getLsbD 1) then d0 != d2 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 2) then d0 != d3 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 3) then d0 != d4 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 4) then d0 != d5 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 5) then d0 != d6 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 6) then d0 != d7 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 7) then d0 != d8 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 8) then d0 != d9 else ( (10 : BitVec 4) - d0) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 9) then d1 != d2 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d2)) &&
  (if (e.getLsbD 10) then d1 != d3 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 11) then d1 != d4 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 12) then d1 != d5 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 13) then d1 != d6 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 14) then d1 != d7 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 15) then d1 != d8 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 16) then d1 != d9 else ( (10 : BitVec 4) - d1) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 17) then d2 != d3 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d3)) &&
  (if (e.getLsbD 18) then d2 != d4 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 19) then d2 != d5 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 20) then d2 != d6 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 21) then d2 != d7 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 22) then d2 != d8 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 23) then d2 != d9 else ( (9 : BitVec 4) - d2) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 24) then d3 != d4 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d4)) &&
  (if (e.getLsbD 25) then d3 != d5 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 26) then d3 != d6 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 27) then d3 != d7 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 28) then d3 != d8 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 29) then d3 != d9 else ( (9 : BitVec 4) - d3) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 30) then d4 != d5 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d5)) &&
  (if (e.getLsbD 31) then d4 != d6 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 32) then d4 != d7 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 33) then d4 != d8 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 34) then d4 != d9 else ( (9 : BitVec 4) - d4) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 35) then d5 != d6 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d6)) &&
  (if (e.getLsbD 36) then d5 != d7 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 37) then d5 != d8 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 38) then d5 != d9 else ( (9 : BitVec 4) - d5) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 39) then d6 != d7 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d7)) &&
  (if (e.getLsbD 40) then d6 != d8 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 41) then d6 != d9 else ( (9 : BitVec 4) - d6) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 42) then d7 != d8 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d8)) &&
  (if (e.getLsbD 43) then d7 != d9 else ( (9 : BitVec 4) - d7) != ( (9 : BitVec 4) - d9)) &&
  (if (e.getLsbD 44) then d8 != d9 else ( (9 : BitVec 4) - d8) != ( (9 : BitVec 4) - d9)) &&
  (d0 < d1) &&
  (d2 < d3) &&
  (d3 < d4) &&
  (d4 < d5) &&
  (d5 < d6) &&
  (d6 < d7) &&
  (d7 < d8) &&
  (d8 < d9)

theorem no10mixed (e : BitVec 45) : ok10mixed e = false := by
  unfold ok10mixed
  bv_decide (config := { timeout := 30 })

#print axioms no10mixed

end DoubledSAT
