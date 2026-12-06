SOLVED

For every $q\ge2$, put $n=4q+2$. Among all simple $(n-4)$-regular graphs $G$ on $n$ vertices, the maximum number $N(G)$ of nonempty connected induced vertex sets is


$$
\boxed{\max_G N(G)=2^{4q+2}-11q-22.}
$$


The maximizer is **unique up to isomorphism**. Its complement consists of $q-1$ copies of $K_4$ and one triangular prism. Equivalently, construct $G$ from one six-cycle and $q-1$ independent sets of four vertices each, adding every edge between different parts.

This settles the registered case of Cambie, Goedgebeur and Jooken’s Conjecture 1.1. Their Proposition 2.3 covers the case $n-d\mid n$. Here $n-d=4$ and $n\equiv2\pmod4$. [Original conjecture and divisible case](https://arxiv.org/pdf/2311.00075v2)

## Proof

Write $H=\overline G$, so $H$ is cubic. Let $D(H)$ count the nonempty vertex sets $S$ for which $\overline H[S]$ is disconnected. Then


$$
N(G)=2^n-1-D(H).
$$


If $S$ meets two or more components of $H$, all edges between those components are present in $\overline H$, so $\overline H[S]$ is connected. Consequently $D$ is additive over the components of $H$. A $K_4$ component contributes $6+4+1=11$, one for every subset of size at least two.

Remove all $k$ components isomorphic to $K_4$, leaving a cubic graph $R$ on $m=4r+2$ vertices, where $r=q-k$. Every copy of $K_4$ in a cubic graph is a component, so $R$ is $K_4$-free. Also $r\ge1$, since a simple cubic graph cannot have two vertices.

**The bound for $m\ge10$.** In $R$, two intersecting triangles must share an edge, since meeting only at one vertex would give that vertex four neighbors. Two triangles sharing an edge form a diamond, $K_4$ with one edge removed. The two vertices on the shared edge already have all three neighbors in the diamond. Each of the other two has just one neighbor outside it. Thus no further triangle meets that diamond.

The triangles therefore occur in vertex-disjoint groups consisting of one triangle or one diamond. Let $a$ count the single triangles, $b$ the diamonds, $u$ the vertices in neither, and $T$ all triangles. Then


$$
m=3a+4b+u,\qquad T=a+2b,\qquad 2T=m-a-u.
$$


Since $m\equiv2\pmod4$, at least one of $a,u$ is positive. Hence $T\le2r$ and $b\le r$.

The following three counts concern different subset sizes and can be added.

| Size | Sets counted by $D(R)$ | Lower bound |
|---|---|---:|
| 2 | Each edge of $R$ gives a disconnected pair in the complement. | $3m/2=6r+3$ |
| 3 | Choose a vertex and two of its three neighbors. Every disconnected triple in the complement arises this way, once unless it is a triangle in $R$, when it arises three times. | $3m-2T\ge8r+6$ |
| 4 | Each closed neighborhood $N_R[v]$ isolates $v$ in the induced complement. Two different vertices have equal closed neighborhoods exactly when they are the two degree-three vertices of a diamond. | $m-b\ge3r+2$ |

For the last row, equal closed neighborhoods force the two vertices to be adjacent with the same two other neighbors. Those other neighbors cannot be adjacent, since $R$ is $K_4$-free. This accounts for precisely one repeated neighborhood per diamond.

It follows that $D(R)\ge17r+11$. If $r\ge2$, then


$$
D(H)\ge11k+17r+11
       =11q+21+(6r-10)>11q+21.
$$



**The six-vertex remainder.** When $r=1$, $\overline R$ is a simple 2-regular graph on six vertices. Its only possibilities are $C_6$ and $K_3\sqcup K_3$.

In $C_6$, there are six connected subsets of each size from one through five, and one of size six. Thus $D(R)=63-31=32$. In $K_3\sqcup K_3$, a connected set lies in one triangle, giving $D(R)=63-2(2^3-1)=49$.

Therefore the unique minimizing remainder is $R=\overline{C_6}$, the triangular prism. With $k=q-1$, this gives $D(H)=11(q-1)+32=11q+21$. Substitution proves both the maximum and its equality characterization. ∎

## Verification and prior work

An independent exhaustive enumeration at $n=10$ gave **980** connected sets for the maximizer and **978** for the runner-up. The enumeration processed cubic-graph vertices in discovery order, trying every eligible subset of previously discovered neighbors and assigning consecutive labels to new neighbors. This generated 649 encodings covering every isomorphism type, with repetitions. Every nonempty subset of each complement was tested by graph traversal.

I also searched the equivalent node-reliability problem. With independent vertex survival probability $1/2$ and the nonempty convention, reliability equals $N(G)/2^n$. The related results I located establish optimality for particular complete multipartite families. I found no earlier proof of this cubic-complement residue class in the sources checked. [Brown and Mol on node reliability](https://arxiv.org/abs/1703.10573) · [Yu, Shao and Meng on multipartite optima](https://doi.org/10.1016/j.disc.2009.08.006)

**Lean status.** Lean 4.36.0 checked the three terminal graph counts, the arithmetic lower bound, and the strict gap using only `Init`. The block below also gives a type-checked specification of the full theorem. The graph decomposition and double-counting arguments are proved above and remain to be formalized. The shared results mount was read-only, so this reply is the portable report for `results/407.md`.

<details>
<summary>Exact Lean 4 certificate and full theorem specification</summary>

```lean
import Init
namespace Chat407

abbrev Edge := Nat → Nat → Bool

def count (n : Nat) (g : Edge) : Nat :=
  (List.range (2^n)).countP fun s =>
    let vs := (List.range n).filter (fun i => s.testBit i)
    !vs.isEmpty && (List.range (2^n)).all (fun a =>
      let l := vs.filter (fun i => a.testBit i)
      let r := vs.filter (fun i => !(a.testBit i))
      l.isEmpty || r.isEmpty || l.any (fun i => r.any (g i)))

def cycle6 (i j : Nat) : Bool :=
  (i+1)%6 == j || (j+1)%6 == i

def twoTriangles (i j : Nat) : Bool :=
  i != j && i/3 == j/3

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem terminals :
    count 4 (fun _ _ => false) = 4 ∧
    count 6 cycle6 = 31 ∧ count 6 twoTriangles = 14 := by decide

theorem coreBound (r a b u e t z : Nat)
    (h1 : 3*a + 4*b + u = 4*r + 2) (h2 : e = 6*r + 3)
    (h3 : t + 2*(a + 2*b) = 3*(4*r + 2))
    (h4 : 4*r + 2 ≤ z + b) : 17*r + 11 ≤ e + t + z := by
  have ht : a + 2*b ≤ 2*r := by omega
  omega

theorem strictGap (k r : Nat) (hr : 2 ≤ r) :
    11*(k+r) + 21 < 11*k + (17*r + 11) := by omega

def extremal (i j : Nat) : Bool :=
  if i < 6 ∧ j < 6 then cycle6 i j
  else if i < 6 ∨ j < 6 then true
  else (i-6)/4 != (j-6)/4

def regular (n d : Nat) (g : Edge) : Prop :=
  (∀ i : Fin n, g i i = false) ∧
  (∀ i j : Fin n, g i j = g j i) ∧
  (∀ i : Fin n, (List.range n).countP (g i) = d)

def isomorphic (n : Nat) (g h : Edge) : Prop :=
  ∃ p : Fin n → Fin n,
    (∀ i j, p i = p j → i = j) ∧ (∀ j, ∃ i, p i = j) ∧
    ∀ i j : Fin n, g i j = h (p i) (p j)

def fullStatement : Prop :=
  ∀ q : Nat, 2 ≤ q →
    let n := 4*q + 2
    regular n (n-4) extremal ∧ count n extremal + (11*q+22) = 2^n ∧
    ∀ g : Edge, regular n (n-4) g →
      count n g + (11*q+22) ≤ 2^n ∧
      (count n g = count n extremal ↔ isomorphic n g extremal)

#check fullStatement
#print axioms terminals
#print axioms coreBound
#print axioms strictGap
end Chat407
```

</details>
