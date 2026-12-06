# The quiet triangle — proof notes

## What the lesson establishes

The board has rows of 1 through n buttons. A press flips the chosen light and its available neighbors in the six nearest lattice directions. Use one bit per button and per lamp. Pressing twice restores every affected light. With addition modulo two, a press set is quiet when its net effect is zero. Nullity dₙ is the dimension of the space of quiet press sets. There are 2^dₙ such sets, including the empty set.

For n = 2^k − 2 and every integer k ≥ 2, the exact value is

    dₙ = 2 floor(2^k / 3).

At side 2 the quiet sets are ∅, AB, AC, and BC. At side 14 there are ten free bits and 1,024 quiet sets. A quiet pattern can be applied to any initial lamp state.

## The two boundary polynomials

Work over F₂. Index positions by a,b ≥ 0 with a+b ≤ n−1. At a vertex e(a,b), let U send a unit to (a+1,b), (a−1,b+1) and (a,b−1), omitting missing vertices. W sends a unit along the reverse triple. A press has matrix L = I+U+W. The vector space of lamp configurations modulo press effects is Q = V/LV. Its dimension and the dimension of the kernel of L are both the number of vertices minus rank(L).

Here is one boundary-sensitive check of commutation. Regard (a,b,n−1−a−b) as three boxes of counters. A U step moves one counter around the three-box cycle and W steps reverse these transfers. For a forward and a backward move on different edges, they either share a donor or a receiver. A shared donor must start with at least two counters. In either case exactly the same two-step path endpoints are available in both orders. For a move followed by its own reverse, the total number of returns in either order is the number of occupied boxes. Thus UW = WU on the finite board. Both act on Q. On Q write x for U and y for W. The identity I+U+W = 0 on Q gives y=x+1.

Let h₋₂=h₋₁=0 and h₀=1. Define

    hⱼ₊₁ = x hⱼ + y hⱼ₋₁ + hⱼ₋₂,     j ≥ 0.
    S(a,b) = hₐ₊ᵦ hᵦ + hₐ₊ᵦ₊₁ hᵦ₋₁.

The corner label is S(0,0)=1. The two elementary polynomial identities, checked by insertion of the recurrence, are

    x S(a,b) = S(a+1,b) + S(a−1,b+1) + S(a,b−1),
    y S(a,b) = S(a,b+1) + S(a+1,b−1) + S(a−1,b).

Terms with coordinate −1 vanish by the determinant formula. These identities match the two directed neighbor sums. Starting from the corner, induction on a+b gives e(a,b) = S(a,b)(x)e(0,0) in Q. For a>0 use the forward identity at (a−1,b). On the a=0 axis use the reverse identity at (0,b−1). The other terms in the identity are on earlier layers. The same step up to a+b=n produces a zero vertex on the first missing layer. In particular S(n,0)=hₙ and S(n−1,1)=x hₙ+hₙ₊₁ both annihilate the corner.

Let g = gcd(hₙ,hₙ₊₁) be monic. The corner map from F₂[x] onto Q therefore factors through F₂[x]/(g), since Bézout expresses g as a combination of the two polynomials. In the reverse direction send every board vertex e(a,b) to S(a,b) modulo g. At the missing layer S(n−b,b)=hₙ hᵦ+hₙ₊₁ hᵦ₋₁ vanishes. Along the other two edges the coordinate −1 terms already vanish. It follows from the two displayed neighbor identities that the labeling respects U and W, so it kills I+U+W. The resulting map out of Q takes the corner to 1 and respects x. The maps are inverse on the cyclic generator and hence everywhere. A remainder modulo g has deg(g) independent binary coefficient slots. This proves dₙ=deg(g). The zero remainder is the sole class when g=1.

## Exactly one quadratic factor per complete triple

Set m=n+2=2^k, and work with the monic cubic relation

    fₓ(t)=t³+x t²+(x+1)t+1=0.

After division by fₓ, the remainder of t^m is A+B t+C t², where

    A=hₘ₋₃,     B=hₙ₊₁+x hₙ,     C=hₙ.

For example t² has coefficients (0,0,1). Multiplication by t takes (A,B,C) to (C,A+(x+1)C,B+xC), which proves the formula by the h recurrence. Thus gcd(B,C)=g. Modulo g the entire power t^m is the constant A.

Take ω satisfying ω²+ω+1=0 in F₄. Put s=t+ω. Substitution gives

    s³=(x+ω)(s²+s+1).

With ℓ=floor(m/3), the element s^m contains at least ℓ factors of x+ω. The cubic is monic, so 1,t,t² form a free basis over F₄[x]. Each of the three coefficient slots of s^m therefore contains that power of x+ω. Since m is a power of two, repeated squaring gives s^m=t^m+ω^m. This shift changes only the constant slot, so B and C have the factor too. Using ω² in place of ω gives a relatively prime partner. Their product is x²+x+1. Its ℓ-th power divides g, also over F₂ by polynomial division. Hence dₙ ≥ 2ℓ.

## Why there is no room for more in this family

Let d=deg(g). Introduce a variable z and set

    D=z(z+1),     P=z³+z+1,     x=P/D,     G=D^d g(P/D).

The numerator G is a polynomial of degree 3d. Indeed its leading contribution is P^d. A contribution from x^i with i<d has degree 2d+i<3d. Also G(0)=G(1)=1 since P(0)=P(1)=1 and g is monic. Thus G and D have no common factor.

Substitution in fₓ gives two roots in F₂(z), namely z and 1/(z+1). Quotient first by G in the ring where D is invertible. Here g(P/D)=0, so both roots raised to m give the same A(P/D). Clearing denominators gives D^m+1=0 modulo G. Because gcd(G,D)=1, the divisibility G | D^m+1 also holds in F₂[z].

For this dyadic m, D^m+1=(D+1)^m=(z²+z+1)^m. The quadratic z²+z+1 is irreducible over F₂ because its values at 0 and 1 are both 1. Thus G is a power r of this quadratic with r≤m, giving 3d=2r. Hence d=2j for some j with 3j=r≤m. This gives d≤2 floor(m/3), which matches the lower count. The conclusion applies at every k≥2.

## The six corrections

The printed and independently recomputed nullities in the original paper’s Table 1 are as follows.

| Side n | Printed | Recomputed |
|---:|---:|---:|
| 36 | 4 | 0 |
| 55 | 20 | 0 |
| 56 | 18 | 0 |
| 66 | 4 | 2 |
| 75 | 0 | 2 |
| 76 | 10 | 0 |

These six sides are separate from the dyadic formula. The earlier exact checks used elimination on the full closed-neighborhood matrix over F₂, row chasing from the bottom boundary, and the polynomial gcd. All three agreed for n=1 through 100 and for n=126. At side 75, the original propagation theorem already carries a nonzero quiet pattern from side 5 to side 5+10(5+2)=75. That observation alone proves positivity there. The value two comes from the exact counts.

## Evidence and attribution

Marcarini and Vieira Morais defined this triangular Lights Out board, gave an upper bound by side length, proved a propagation theorem and supplied the numerical table. See [the original preprint, especially Table 1 and Theorem 1](https://arxiv.org/html/2603.14065v1) and [the published table on page 373](https://periodicos.ufs.br/ReviSe/article/download/24800/18746/87691). The journal title is *Apague as luzes! Um jogo de combinatória e álgebra linear*. [Journal record](https://doi.org/10.34179/revisem.v11i1.24800).

The private written verification supplies the board quotient, degree comparison, and the complete assembly above. Lean 4.36.0 checked constituent finite-move and polynomial identities, including the cubic remainder and dyadic divisibility. Those checks cover parts of the proof. The full identification of the finite board, the degree argument and their assembly are verified in writing.

The proposed all-size upper bound and limit-superior extension have a separate review history and sit outside this lesson. The literature review checked the original Portuguese and English papers and searched for equivalent formulations under triangular quiet patterns, Lights Out nullity and the corresponding fusion graph. It found no public proof of the exact family as presented here. That search leaves priority undetermined.
