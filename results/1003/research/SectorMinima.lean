import Init

namespace Pentahex597

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def one (a b c : Nat) : Nat :=
  4 * choose2 a + 4 * (choose2 (a / 2) + choose2 (a - a / 2)) +
  6*a*b + 10*a*c + 9*choose2 b + 15*b*c + 25*choose2 c
def idx (a b c : Nat) : Nat := 20*a + 4*b + c
def sixBins : Array Nat := Id.run do
  let mut prev := Array.replicate 200 0
  for a in [0:10] do
    for b in [0:5] do
      for c in [0:4] do
        prev := prev.set! (idx a b c) (one a b c)
  for _ in [1:6] do
    let mut next := Array.replicate 200 0
    for a in [0:10] do
      for b in [0:5] do
        for c in [0:4] do
          let mut best := 100000
          for i in [0:a+1] do
            for j in [0:b+1] do
              for k in [0:c+1] do
                let v := one i j k + prev[idx (a-i) (b-j) (c-k)]!
                best := min best v
          next := next.set! (idx a b c) best
    prev := next
  return prev
def costs : List Nat := (List.range 5).map (fun b => sixBins[idx (9-b) b 3]!)
#eval costs
#guard costs == [42, 44, 46, 48, 51]
end Pentahex597
