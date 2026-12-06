import Init

namespace ConnectedSubtraction386

def lengths : List Nat := [1, 4, 5]

def pathVal (n : Nat) : Nat :=
  (#[0,1,0,1,2,3,2,3] : Array Nat).getD (n % 8) 0

def starVal (a b k : Nat) : Nat :=
  if a = 2 ∧ b = 2 then
    (#[3,2,1,0,1,0,3,2] : Array Nat).getD (k % 8) 0
  else if a = 4 ∧ b = 4 then
    (#[1,0,1,2,0,2,3,0,1,3,1,2,3,2,0,4] : Array Nat).getD (k % 16) 0
  else pathVal (1+a+b+k)

def pathOpts (n : Nat) : List Nat :=
  lengths.flatMap fun d => if d ≤ n then [pathVal (n-d)] else []

def starOpts (a b k : Nat) : List Nat :=
  let n := 1+a+b+k
  lengths.flatMap fun d =>
    (if d ≤ a then [starVal (a-d) b k] else []) ++
    (if d ≤ b then [starVal a (b-d) k] else []) ++
    (if d ≤ k then [starVal a b (k-d)] else []) ++
    (if d ≤ n ∧ n-d ≤ max k (max a b) then [pathVal (n-d)] else [])

def isMex (v : Nat) (opts : List Nat) : Bool :=
  !opts.contains v && (List.range v).all (fun i => opts.contains i)

def smallPaths : Bool :=
  (List.range 13).all fun n => isMex (pathVal n) (pathOpts n)

def smallStars : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 21).all fun k => isMex (starVal a b k) (starOpts a b k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finiteCertificate : smallPaths = true ∧ smallStars = true := by decide

#print axioms finiteCertificate

end ConnectedSubtraction386
