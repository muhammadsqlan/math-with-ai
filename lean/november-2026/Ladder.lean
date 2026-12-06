import Std
namespace Workings.Ladder

abbrev Pred := Array Nat
def bit (i : Nat) := 1 <<< i
def subset (a b : Nat) := (a &&& b) == a

/-- Transitive predecessor masks for the two rails and all unbroken rungs. -/
def base : Pred := Id.run do
  let mut p := #[]
  for v in [:14] do
    let mut down := 0
    for s in [2, 3] do
      if s ≤ v && (s == 2 || (v-s != 1 && v-s != 9)) then
        down := down ||| bit (v-s) ||| p[v-s]!
    p := p.push down
  return p

/-- A state consists of prefixes of the two rails and a subset of the new labels. -/
def rail (i parity : Nat) := (List.range i).foldl (fun m k => m ||| bit (2*k+parity)) 0
def mask (s : Nat) := rail (s%8) 0 ||| rail (s/8%8) 1 ||| ((s/64) <<< 14)
def masks := (Array.range 256).map mask
def space (p : Pred) := 64 * bit (p.size-14)
def isIdeal (p : Pred) (m : Nat) : Bool := (Array.range p.size).all fun i =>
  !m.testBit i || subset p[i]! m

/-- All choices of strict lower and upper sets for one new labeled point. -/
def extensions (p : Pred) : Array Pred := Id.run do
  let full := bit p.size - 1
  let ideals := ((Array.range (space p)).map (fun s => masks[s]!)).filter (isIdeal p)
  let mut out := #[]
  for rest in ideals do
    let upper := full ^^^ rest
    let mut eligible := rest
    for u in [:p.size] do
      if upper.testBit u then eligible := eligible &&& p[u]!
    for lower in ideals do
      if subset lower eligible then
        let mut p' := p
        for u in [:p.size] do
          if upper.testBit u then p' := p'.set! u (p[u]! ||| bit p.size)
        out := out.push (p'.push lower)
  return out

def options (n s : Nat) : List (Nat × Nat) := Id.run do
  let mut a := []
  let i := s%8
  let j := s/8%8
  if i<7 then a := (2*i, s+1)::a
  if j<7 then a := (2*j+1, s+8)::a
  if n>14 && !s.testBit 6 then a := (14, s+64)::a
  if n>15 && !s.testBit 7 then a := (15, s+128)::a
  return a

def choices := (Array.range 3).map fun k => (Array.range 256).map (options (14+k))

structure Stat where
  width : Nat
  best : Nat
  orders : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Counts paths through ideals. F[s] B[t] counts orders taking step s → t. -/
def balance (p : Pred) : Stat := Id.run do
  let n := p.size
  let lim := space p
  let mut next := Array.replicate lim ([] : List (Nat × Nat))
  let mut f := (Array.replicate lim 0).set! 0 1
  let mut width := 0
  for s in [:lim] do
    let ways := f[s]!
    if ways != 0 then
      let avail := choices[n-14]![s]!.filter fun (v,_) => subset p[v]! masks[s]!
      width := max width avail.length
      next := next.set! s avail
      for (_,t) in avail do f := f.modify t (·+ways)
  let allOrders := f[lim-1]!
  let mut b := (Array.replicate lim 0).set! (lim-1) 1
  let mut counts := Array.replicate (n*n) 0
  for j in [:lim-1] do
    let s := lim-2-j
    let mut sum := 0
    for (v,t) in next[s]! do
      let completions := b[t]!
      let ways := f[s]! * completions
      sum := sum + completions
      -- Only the orientation x before v, for x<v, is needed.
      for x in [:v] do
        if masks[s]!.testBit x then counts := counts.modify (v*n+x) (·+ways)
    b := b.set! s sum
  let best := counts.foldl (fun best a => max best (min a (allOrders-a))) 0
  return ⟨width,best,allOrders⟩

structure Row where
  count : Nat := 0
  num : Nat := 0
  den : Nat := 1
  attained : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def record (rows : Array Row) (s : Stat) : Array Row := Id.run do
  let r := rows[s.width]!
  let left := s.best*r.den
  let right := r.num*s.orders
  let mut a := { r with count := r.count+1 }
  if r.count == 0 || left < right then
    let g := Nat.gcd s.best s.orders
    a := { a with num := s.best/g, den := s.orders/g, attained := 1 }
  else if left == right then a := { a with attained := r.attained+1 }
  return rows.set! s.width a

def census (two : Bool) := Id.run do
  let mut rows := Array.replicate 5 ({} : Row)
  for p in extensions base do
    if two then
      for q in extensions p do rows := record rows (balance q)
    else rows := record rows (balance p)
  return rows.extract 2 (if two then 5 else 4)

def oneExpected : Array Row := #[⟨50,254,725,2⟩,⟨289,1219,3186,2⟩]
def twoExpected : Array Row := #[⟨2702,254,725,6⟩,⟨98748,10,27,4⟩,⟨57785,6713,17533,2⟩]
end Workings.Ladder
