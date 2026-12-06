import Std

namespace MixedDegreeProfiles

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | i :: rest => (rest.map fun j => (i,j)) ++ pairs rest

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, i :: rest => (choose k rest).map (i :: ·) ++ choose (k+1) rest

def countIn (xs : List Nat) (s : Nat) : Nat :=
  (xs.filter fun i => s.testBit i).length

/-- Degrees of endpoints of the mixed doubled edge appear first.
    The remaining degrees are ordered by red degree. -/
def profiles (n : Nat) : List (List Nat) :=
  (pairs ((List.range (n-1)).map (·+1))).flatMap fun (r0,r1) =>
    (choose (n-2) (List.range n)).map (r0 :: r1 :: ·)

def colorBlue (n i r : Nat) : Nat :=
  n-1+(if i<2 then 1 else 0)-r

def survives (n : Nat) (red : List Nat) : Bool := Id.run do
  let mut d := red.toArray.map Int.ofNat
  let mut edges := Array.replicate n ([] : List Nat)
  for (i,j) in pairs (List.range n) do
    let ri := red[i]!
    let rj := red[j]!
    let bi := colorBlue n i ri
    let bj := colorBlue n j rj
    if ri == rj && (j == 1 || bi == bj) then return false
    if j == 1 || (ri != rj && bi == bj) then
      d := (d.modify i (·-1)).modify j (·-1)
    else if ri != rj then
      edges := (edges.modify i (j :: ·)).modify j (i :: ·)
  for i in [:n] do
    if d[i]! < 0 || edges[i]!.length < d[i]!.toNat then return false
  if d.toList.sum % 2 != 0 then return false
  for s in [1:2^n] do
    let mut need := 0
    let mut cap := 0
    for i in [:n] do
      let r := d[i]!.toNat
      let t := countIn edges[i]! s
      if s.testBit i then
        need := need+r
        cap := cap+t
      else
        cap := cap+min r t
    if need > cap then return false
  return true

theorem noSurvivors : (List.range' 6 5).map
      (fun n => (profiles n).filter (survives n) |>.length) = [0,0,0,0,0] := by
  native_decide

theorem profileCounts : (List.range' 6 5).map
      (fun n => (profiles n).length) = [150,315,588,1008,1620] := by
  native_decide

#print axioms noSurvivors
#print axioms profileCounts

end MixedDegreeProfiles
