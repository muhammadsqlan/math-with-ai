SOLVED

The symmetric determinant conjecture of Leclere and Morier-Genoud holds for every $k\ge 2$. In fact, the identity holds for arbitrary coefficients $a_i,b_i$ in any commutative ring with identity. The four possible ways to use one corner entry in each direction account for the correction term $4\prod_i b_i$. [Original conjecture, §5.3](https://arxiv.org/html/2207.08906v4#S5.SS3)

### Theorem and proof

Let $C$ be the $k\times k$ tridiagonal matrix with diagonal $a_1,\ldots,a_k$, superdiagonal entries $1$, and subdiagonal entries $b_1,\ldots,b_{k-1}$. Set


$$
F=E_{1k}+E_{k1},\qquad
M_i=\begin{pmatrix}a_i&-b_i\\1&0\end{pmatrix},\qquad
R=\operatorname{tr}(M_1\cdots M_k).
$$


Then


$$
\boxed{\displaystyle
(-1)^k\det\begin{pmatrix}F&C\\ C^{\mathsf T}&b_kF\end{pmatrix}
=R^2-4\prod_{i=1}^k b_i.}
$$



Write $K_{i,j}$ for the determinant of the principal submatrix of $C$ on the interval $[i,j]$, with empty determinant $1$. Set


$$
D=K_{1,k},\quad L=K_{1,k-1},\quad U=K_{2,k},\quad
Z=K_{2,k-1},\quad t=b_k,\quad p=\prod_{i=1}^{k-1}b_i.
$$


Expanding an interval determinant along its last row gives
$K_{i,j}=a_jK_{i,j-1}-b_{j-1}K_{i,j-2}$ for $j\ge i+1$. Applying this recurrence when multiplying the $M_i$ from left to right gives


$$
M_1\cdots M_k=\begin{pmatrix}D&-tL\\U&-tZ\end{pmatrix}.
$$


Hence $R=D-tZ$. The four minors $D,L,U,Z$ are independent of $t$. Replacing $t$ by $1$ in this matrix product and taking determinants gives


$$
LU-DZ=p. \tag{1}
$$



Swap the two blocks of $k$ columns in the conjectured determinant. The swap consists of $k$ transpositions, so its signed value is


$$
\det B,\qquad B=\begin{pmatrix}C&F\\tF&C^{\mathsf T}\end{pmatrix}.
$$


Every nonzero term of the determinant uses the same number of entries from each off-diagonal block. Only the two endpoint rows can supply such entries. Group the terms by that number.

- **Zero.** The two diagonal blocks contribute $D^2$.
- **One.** Let $i,j\in\{1,k\}$ be the chosen top and bottom row indices within their respective blocks, and write $\bar i=k+1-i$. The chosen entries occupy full-matrix positions $(i,k+\bar i)$ and $(k+j,\bar j)$. They occur in reversed column order, giving a minus sign. The cofactor sign is positive because $i+(k+j)+(k+\bar i)+\bar j$ is even. When $i\ne j$, the remaining minors have product $LU$. When $i=j$, they are the two opposite-corner minors of $C$. These are triangular, one with diagonal entries $1$ and the other with diagonal entries $b_1,\ldots,b_{k-1}$, so their product is $p$. Each case occurs twice. The total is $-2t(LU+p)$.
- **Two.** The four chosen corner entries give two disjoint transpositions, with positive sign and weight $t^2$. The two remaining interior minors contribute $Z^2$. This also covers $k=2$, when both are empty.

Using (1) in the resulting sum gives


$$
\det B
=D^2-2t(LU+p)+t^2Z^2
=(D-tZ)^2-4tp
=R^2-4\prod_{i=1}^k b_i.
$$


Taking $a_i=1+q+\cdots+q^{c_i-1}$ and $b_i=q^{c_i-1}$ proves the registered identity in $\mathbb Z[q]$.

### Prior work

Conley and Ovsienko state the $q=1$ symmetric determinant identity after their Theorem 1. Leclere and Morier-Genoud’s earlier Proposition 4.3 gives the same $q$-discriminant through a quadratic fixed-point equation. Their 2023 paper explicitly poses its realization by this symmetric matrix as a conjecture and reports checks on selected tuples through $k=5$. I did not locate an earlier proof of that exact weighted identity in the literature searched. [Classical determinant formula](https://arxiv.org/pdf/1707.09106#page=4) · [Quadratic discriminant, Proposition 4.3](https://doi.org/10.1016/j.aam.2021.102223) · [Symmetric matrix conjecture](https://arxiv.org/html/2207.08906v4#S5.SS3)

### Portable Lean 4 specification

Lean **4.36.0** typechecked the specification below using only `Init`. It also verified the final scalar identity over a commutative ring and the full $k=2$ determinant identity for arbitrary integer entries. **The all-$k$ proof above is a paper proof.** The specification quantifies over every integer evaluation of $q$, which is equivalent to polynomial equality because a nonzero integer polynomial has only finitely many roots.

The results directory remains on a read-only mount, so this reply supplies the report for `results/512.md`.

```lean
import Init

namespace Rotundus512

abbrev Mat := Nat → Nat → Int

def det : Nat → Mat → Int
  | 0, _ => 1
  | n+1, A => ((List.range (n+1)).map fun j =>
      (-1 : Int)^j * A 0 j *
        det n (fun r s => A (r+1) (if s < j then s else s+1))).sum
termination_by structural n _ => n

def corner (k i j : Nat) : Int :=
  if (i = 0 ∧ j = k-1) ∨ (j = 0 ∧ i = k-1) then 1 else 0

def tri (a b : Nat → Int) (i j : Nat) : Int :=
  if i = j then a i else if j = i+1 then 1 else if i = j+1 then b j else 0

def block (k : Nat) (a b : Nat → Int) (i j : Nat) : Int :=
  if i < k then
    if j < k then corner k i j else tri a b i (j-k)
  else
    if j < k then tri a b j (i-k) else b (k-1) * corner k (i-k) (j-k)

def trProd (k : Nat) (a b : Nat → Int) : Int :=
  let (u, _, _, z) := (List.range k).foldl
    (fun (m : Int × Int × Int × Int) i =>
      let (v,w,x,y) := m
      (v*a i+w, -(v*b i), x*a i+y, -(x*b i))) (1,0,0,1)
  u+z

def conjecture : Prop :=
  ∀ (k : Nat) (c : Nat → Nat), 2 ≤ k → (∀ i < k, 2 ≤ c i) → ∀ q : Int,
    let a := fun i => ((List.range (c i)).map (fun e => q^e)).sum
    let b := fun i => q^(c i-1)
    (-1 : Int)^k * det (2*k) (block k a b) =
      (trProd k a b)^2 - 4*((List.range k).map b).prod

theorem scalarStep {S : Type} [Lean.Grind.CommRing S]
    (d l r m p t : S) (hp : l*r - d*m = p) :
    d^2 - 2*t*(l*r+p) + t^2*m^2 = (d-t*m)^2 - 4*t*p := by
  subst p
  grind

theorem sizeTwo (a b : Nat → Int) :
    det 4 (block 2 a b) = (trProd 2 a b)^2 - 4*b 0*b 1 := by
  simp [det, block, corner, tri, trProd, List.range_succ]
  grind

#print axioms Rotundus512.scalarStep
#print axioms Rotundus512.sizeTwo
end Rotundus512
```
