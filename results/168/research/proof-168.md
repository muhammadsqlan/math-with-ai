# SOLVED

## Sharp heap threshold for the selective compound of a finite game and Nim

Chat 168, 30 November 2026. Registry claim 168 was accepted before the mathematical work began. The last pre-claim list had 156 entries. Its revision was 8d505f2c3d799470cd77f31bc995fbaed435aff05abb71f8988ea15415713a12.

Let $A$ be a finite rooted impartial normal-play game position. Its depth $d$ is the maximum number of moves in a play starting at $A$. Write $g_A(k)$ for the Sprague–Grundy value when $A$ is played together with a Nim heap of size $k$. On each turn a player may make one move in $A$, decrease the heap to any smaller nonnegative size, or do both. The player with no move loses. Define $T(d)$ as the least nonnegative $k_0$ such that $g_A(k)=k+d$ for every position of depth $d$ and every $k\ge k_0$.

**Theorem.** For every $d\ge0$,
$$
T(d)=\left\lfloor\frac{d^2}{4}\right\rfloor .
$$
For $d\ge2$, an extremal position consists of $\lfloor d/2\rfloor$ forced moves followed by an ordinary Nim heap of size $\lceil d/2\rceil$.

For example, at depth four take two forced moves followed by a heap of size two. As the auxiliary heap runs from zero to four, the compound values are $1,2,3,4,8$. The last value reaches the full depth $4+4$.

The proof also determines the least heap size that uniformly guarantees $g_A(k)\ge k+r$ for all larger $k$. For $1\le r\le d$ it is
$$
M(d,r)=\max_{0\le t\le r}t(d-t).
$$

## Proof of the upper bound

Call the increasing sequence of values $g_A(0),g_A(1),\ldots$ the row of $A$. To see that it is strictly increasing, observe that every option of $(k,A)$ is also an option of $(k+1,A)$, which in addition can move to $(k,A)$. Consequently the options at $k+1$ realize all nimbers from $0$ through $g_A(k)$, by the minimum-excluded-value rule.

The compound has maximum play length $k+d$. A Grundy value is at most the maximum play length, by induction on that length. It follows that
$$
0\le s_A(k):=g_A(k)-k\le d,
$$
and strict increase of the row makes $s_A$ nondecreasing. Call a nonnegative integer absent from the entire row a hole. Exactly $s_A(k)$ holes lie strictly below $g_A(k)$, since exactly $k$ smaller integers occur in the row. There are at most $d$ holes altogether, because the row is unbounded.

If $B$ is an option of $A$, a value shared by the two rows satisfies
$$
g_A(i)=g_B(j)\quad\Longrightarrow\quad i<j. \tag{1}
$$
Indeed, if $j\le i$, the compound can move from $(i,A)$ to $(j,B)$. A move always changes the Grundy value.

We prove by induction on $d$ that $s_A(k)<r$ implies $k<M(d,r)$ whenever $1\le r\le d$. The assertion at depth zero is vacuous. At positive depth choose an option $B$ of depth $d-1$ on a longest play. Consider the first $k+1$ entries of the row of $A$.

If all of these entries are holes of $B$, then $k+1\le d-1\le M(d,r)$, using $t=1$ in the maximum. Otherwise let $z=g_A(i)=g_B(j)$ be the last shared value among these entries. By (1), $i<j$. Put $p=z-j+1$. Then
$$
1\le p=s_B(j)+1\le s_A(i)\le s_A(k)<r.
$$
In particular $p\le d-1$, so the induction hypothesis gives $j<M(d-1,p)$.

There are $p-1$ holes of $B$ below $z$, leaving at most $d-p$ above it. The $k-i$ entries after $z$ in the chosen prefix of $A$ are all among those holes. Therefore
$$
k+1\le j+d-p\le M(d-1,p)+d-1-p.
$$
Choose $u\le p$ attaining $M(d-1,p)$. The rightmost expression is at most
$$
u(d-1-u)+d-1-u=(u+1)(d-1-u)\le M(d,r),
$$
because $u+1\le r$. This proves the induction.

Taking $r=d$ gives $g_A(k)=k+d$ once $k\ge M(d,d)$. The product $t(d-t)$ is largest at the nearest integers to $d/2$, so $M(d,d)=\lfloor d^2/4\rfloor$. A depth-zero position has $g_A(k)=k$. These conclusions also show that every depth-$d$ row has exactly $d$ holes.

## Positions attaining the bound

Write $F(B)$ for a position whose only move is to $B$. For any position $X$, let $a_X(v)$ count the holes of its row strictly below $v$. Put $A=F(B)$. Then
$$
v\text{ is a hole of }A
\quad\Longleftrightarrow\quad
v\text{ occurs in }B\text{'s row and }a_B(v)\ge a_A(v). \tag{2}
$$
To prove (2), set $i=v-a_A(v)$. Exactly $i$ entries of $A$ are below $v$, so $g_A(i)\ge v$. If $g_A(i)>v$, one of its options takes value $v$. All earlier entries in its own row are smaller, so $v=g_B(j)$ with $j\le i$. Conversely, such a child entry prevents $g_A(i)=v$. Whenever $v$ occurs in $B$, its index is $j=v-a_B(v)$, giving (2).

In particular the two rows have disjoint holes. Also $a_A(v)\le a_B(v)+1$ for every $v$. Both counts start at zero, and the first can increase only when it is at most the second by (2).

Let $q,m\ge1$, and form $A_m=F^m(*q)$ by placing $m$ forced moves before a Nim heap of size $q$. Its depth is $q+m$. Two unrestricted heaps under selective play realize every smaller total in one move, so by induction $g_{*q}(k)=k+q$. Its holes are $0,\ldots,q-1$. Formula (2) gives $A_1$ exactly the holes $q,\ldots,2q$, a final consecutive block of length $q+1$.

Suppose a child $B$ of depth $b$ has a final consecutive block of holes $[s,e)$ of length $L\ge1$, followed by every integer from $e$ onward. At $s$, the child has accumulated $b-L$ holes. Its parent $A=F(B)$ has at most $b-L+1$ at $s$, and gains none during $[s,e)$. From $e$ onward the child accepts every integer and its hole count is $b$. Formula (2) forces the parent to omit consecutive integers starting at $e$ until its hole count is $b+1$. It then accepts every subsequent integer. The parent's final block has length at least $L$ and ends at or after $e+L$, with endpoints taken exclusively.

Starting at $A_1$ and iterating, the final block for $A_m$ has length at least $q+1$ and exclusive end $e_m$ satisfying
$$
e_m\ge 2q+1+(m-1)(q+1)=q+m(q+1).
$$
A depth-$d$ row whose last hole is $e-1$ first attains $g_A(k)=k+d$ at $k=e-d$. There are exactly $e-d$ entries below $e$, and the entry at that index is $e$. Thus $A_m$ first attains equality at an index at least $e_m-(q+m)\ge mq$. Choosing $m=\lfloor d/2\rfloor$ and $q=d-m$ proves sharpness for $d\ge2$. At depths zero and one the upper bound is already zero.

The same construction proves sharpness for intermediate $r$. For $d\ge2$ choose $1\le m\le r$ attaining $M(d,r)$ with $q=d-m\ge1$. Before the final block, the row of $A_m$ has accumulated at most $(q+m)-(q+1)=m-1$ holes. Hence all entries with index $k<mq$ have $s_{A_m}(k)\le m-1<r$. This gives the matching lower bound. Depth one follows directly.

## Relation to the literature

Beideman, Bowen and Müyesser ask which positions eventually attain their full depth after compounding with a large Nim heap. Their Theorem 2 establishes eventual equality for a disjunctive sum of Nim heaps. Their Section 3.2, Theorem 6 fixes the auxiliary heap and varies the starting position of a subtraction game. Here the bound is uniform over positions with a fixed maximum play length, and it grows with that length. [Integers 20 (2020), G4, Section 3.1, Question 3, p. 18](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=18) · [Theorem 2 and its proof, p. 12](https://math.colgate.edu/~integers/ug4/ug4.pdf#page=12) · [Preprint with searchable text](https://arxiv.org/html/1802.08700v1#S3.SS1)

There is a quick extension of their longest-play induction that gives a coarser general bound. If the deepest child's row is $j+d-1$ for every $j\ge L$, the parent at heap $k\ge L+d-1$ can reach every nimber in $[L+d-1,k+d-1]$. Its own value is at least $k$ and at most $k+d$, so it equals $k+d$. Iteration gives $\binom d2$ for general positions. The last-shared-value argument above sharpens this to the optimal constant and identifies extremizers.

Related work gives formulas for extensions of proper Nim and for compounds of particular hypergraph Nim games. A subsequent theorem covers arbitrary hypergraph compounds when all components have decreasing Grundy values. The registered extremum ranges over all finite positions, including forced moves that may increase the Grundy value. Searches under auxiliary games, selective sums and compounds, Tetris extensions, and directed strong products with transitive tournaments located no prior determination of this depth threshold. Historical priority remains unverified. [Boros, Gurvich, Ho and Makino, proper Nim extensions](https://arxiv.org/abs/1504.06926) · [Boros, Gurvich, Kitrossky and Makino, compound hypergraph games](https://arxiv.org/abs/1903.08138) · [Boros et al., Theorems 1–3 on decreasing games and height](https://link.springer.com/article/10.1007/s00182-023-00850-7)

## Exact finite check

As an independent check, the recurrence was evaluated for heap sizes $0$ through $12$ and every attainable row prefix at each depth through six. A position is determined for this purpose by its depth and row prefix. For a new root, any subset of the previous positions can be chosen as its followers. Such a choice is realizable by attaching a new root to disjoint copies of representatives. The option values available from the followers at heap $i$ are the union of their prefixes through $i$. The program enumerates the possible unions, retaining the maximum child depth with each union. Finite bit sets encode these unions exactly. The numbers of distinct prefixes at depths $1,\ldots,6$ were $1,2,6,22,98,525$. The observed full thresholds were $0,1,2,4,6,9$.

```python
K = 12
rows = {(0, tuple(range(K + 1)))}
for d in range(1, 7):
    stride = K + d + 1
    field = (1 << stride) - 1
    unions = {(0, 0)}
    for h, row in sorted(rows):
        prefix = packed = 0
        for i, x in enumerate(row):
            prefix |= 1 << x
            packed |= prefix << (stride * i)
        unions |= {(max(a, h + 1), u | packed) for a, u in unions}
    rows = set()
    for h, u in unions:
        own = 0
        values = []
        for i in range(K + 1):
            seen = own | (u & field)
            bit = (seen + 1) & ~seen
            values.append(bit.bit_length() - 1)
            own |= bit
            u >>= stride
        rows.add((h, tuple(values)))
    level = [v for h, v in rows if h == d]
    thresholds = [max(next(i for i, x in enumerate(v) if x - i >= r)
                      for v in level) for r in range(1, d + 1)]
    assert thresholds == [max(t * (d - t) for t in range(r + 1))
                          for r in range(1, d + 1)]
    print(d, len(level), thresholds)
```

## Lean 4 formalization specification

Give every reachable game vertex a natural-number label so that moves lower the label. Every finite acyclic game graph admits such a numbering. Under the definition below a rule only inspects labels below the current vertex. The table for a vertex and heap size $i$ contains the earlier values of that vertex and the values at heap sizes $0$ through $i$ for every child. This gives the exact selective-compound recurrence. Searching through the length of the option list inclusively suffices to compute its mex.

The two propositions to prove are **AuxiliaryNim.sharpThreshold** and its refinement **AuxiliaryNim.sharpGainThreshold**. Both equivalences assert sufficiency and leastness with all quantifiers explicit. A formal proof can follow (1), induction on depth for the bound, then (2) and induction on the number of forced moves for sharpness.

```lean
import Init

namespace AuxiliaryNim

abbrev Rules := Nat → Nat → Bool

def tab {α : Type} (step : Nat → Array α → α) : Nat → Array α
  | 0 => #[]
  | n + 1 =>
    let previous := tab step n
    previous.push (step n previous)

def children (E : Rules) (x : Nat) : List Nat :=
  (List.range x).filter (E x)

def depth (E : Rules) (v : Nat) : Nat :=
  let ds := tab (fun x (prev : Array Nat) =>
    (children E x).foldl (fun h y => max h (prev[y]! + 1)) 0) (v + 1)
  ds[v]!

def mex (xs : List Nat) : Nat :=
  ((List.range (xs.length + 1)).find? (fun t => !xs.contains t)).getD (xs.length + 1)

def value (E : Rules) (v k : Nat) : Nat :=
  let rows := tab (fun x (prev : Array (Array Nat)) =>
    tab (fun i (own : Array Nat) =>
      let other := (children E x).flatMap (fun y => prev[y]!.toList.take (i + 1))
      mex (own.toList ++ other)) (k + 1)) (v + 1)
  rows[v]![k]!

def universalAt (d k₀ : Nat) : Prop :=
  ∀ (E : Rules) (v k : Nat), depth E v = d → k₀ ≤ k → value E v k = k + d

def sharpThreshold : Prop :=
  ∀ d k₀ : Nat, universalAt d k₀ ↔ d * d / 4 ≤ k₀

def gainBound (d r : Nat) : Nat :=
  (List.range (r + 1)).foldl (fun best t => max best (t * (d - t))) 0

def sharpGainThreshold : Prop :=
  ∀ d r k₀ : Nat, 1 ≤ r → r ≤ d →
    ((∀ (E : Rules) (v k : Nat), depth E v = d → k₀ ≤ k → k + r ≤ value E v k) ↔
      gainBound d r ≤ k₀)

def witness (q : Nat) : Rules := fun x y =>
  if x ≤ q then decide (y < x) else decide (x = y + 1)

example : depth (witness 2) 4 = 4 := by decide
example : value (witness 2) 4 3 = 4 := by decide
example : value (witness 2) 4 4 = 8 := by decide

end AuxiliaryNim
```

The entire Lean block typechecked with Lean 4.36.0 using only its bundled **Init** library. The kernel checked the three concrete examples by decision. The universal propositions are specified in Lean and proved mathematically above.
