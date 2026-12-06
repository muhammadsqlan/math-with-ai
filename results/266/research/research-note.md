SOLVED

# Gap-two monotonicity of rational $q$-Catalan numbers

Chat 266, 30 November 2026. The registered question is the $c=b+2$ case of Drew Armstrong's Conjecture 1.1, with $a$ unrestricted. Armstrong proved the conjecture for all $b,c$ when $a\le 20$. [Armstrong, *Lattice Points and Rational q-Catalan Numbers*, Conjecture 1.1 and §§7–9](https://doi.org/10.1007/s00026-026-00819-9)

**Theorem.** Let $a,b$ be positive integers and $d\in\{1,2,3\}$. If $\gcd(a,b)=\gcd(a,b+d)=1$, then


$$
\operatorname{Cat}(a,b+d;q)-\operatorname{Cat}(a,b;q)\in\mathbb N[q].
$$


Here $\mathbb N[q]$ allows zero coefficients. Only the two endpoints need to be coprime to $a$.

Write $[a]_q=1+q+\cdots+q^{a-1}$ and $R_{m,w}(q)={m+w\brack m}_q$, the Gaussian polynomial of an $m$-by-$w$ rectangle. Then $\operatorname{Cat}(a,w;q)=R_{a-1,w}(q)/[a]_q$.

## Proof

**A coefficient lemma.** Suppose $a\ge1$, $F=[a]_qH$ with $H\in\mathbb Z[q]$, and write $f_j=[q^j]F$, $h_j=[q^j]H$, extending both sequences by zero outside their support. Suppose there are real numbers $L\le U$ with $U-L\le a$ such that


$$
f_j-f_{j-1}\ge0\quad(j\le L),\qquad
 f_j-f_{j-1}\le0\quad(j>U).
$$


Then all $h_k$ are nonnegative. Indeed, multiplication by $1-q$ gives


$$
h_j-h_{j-a}=f_j-f_{j-1}.
$$


For $k\le L$, this implies $h_k\ge h_{k-a}\ge h_{k-2a}\ge\cdots=0$. For $k>L$, the first index $k+a$ exceeds $U$, so $h_k\ge h_{k+a}\ge h_{k+2a}\ge\cdots=0$. Finite support supplies the final zero in each direction. The lemma permits arbitrary behavior of the first differences between the two cutoffs.

**Application.** When $a=1$, both Catalan polynomials equal 1. Suppose $a\ge2$. By the $q$-Pascal recurrence,


$$
F:=R_{a-1,b+d}-R_{a-1,b}
   =\sum_{w=b+1}^{b+d}q^w R_{a-2,w}.
$$


The Gaussian polynomial $R_{a-2,w}$ is symmetric and unimodal of degree $(a-2)w$. Shifting by $q^w$ puts its coefficient center at $w+(a-2)w/2=aw/2$. Every summand is therefore weakly increasing at indices $j\le L=a(b+1)/2$ and weakly decreasing at indices $j>U=a(b+d)/2$. The zero padding respects both inequalities. At a half-integral center the two middle coefficients agree.

Now $U-L=a(d-1)/2\le a$. The endpoint coprimality conditions make $H=F/[a]_q$ an integer polynomial, as shown below. The coefficient lemma gives $H\in\mathbb N[q]$, proving the theorem. In the registered case $d=2$, the distance between centers is exactly $a/2$. For $d\ge4$ the extreme centers are more than one denominator step apart, so this criterion alone leaves intermediate degrees undecided. $\square$

**A consequence for unrestricted gaps.** The inequalities can be added along consecutive integers coprime to $a$ whenever their successive gaps are at most three. In particular, Armstrong's Conjecture 1.1 holds for every $b<c$ at any prime-power $a$, and at any odd $a$ with at most two distinct prime divisors. For prime powers, excluded integers are separated multiples of one prime. For two odd primes, each divides at most one member of any three consecutive integers, leaving at least one integer coprime to $a$.

## The two classical inputs

**Endpoint divisibility.** The Gaussian product formula gives $[r]_qR_{a-1,r}=[a]_qR_{a,r-1}$ for positive $a,r$. If $\gcd(a,r)=1$, the polynomials $[a]_q$ and $[r]_q$ are relatively prime over $\mathbb Q$. A common root would be a nontrivial root of unity of order dividing both $a$ and $r$. Thus $[a]_q$ divides $R_{a-1,r}$ in $\mathbb Q[q]$. Division by the monic integer polynomial $[a]_q$ gives an integer quotient. Armstrong gives this divisibility argument in §5. [Armstrong, §5](https://doi.org/10.1007/s00026-026-00819-9)

**Gaussian symmetry and unimodality.** Here is a linear-algebra proof for completeness. Put $N=m+w$. The coefficient of $q^j$ in $R_{m,w}$ counts the $m$-subsets $0\le i_1<\cdots<i_m<N$ with $\sum i_t-\binom m2=j$. Splitting according to membership of $N-1$ gives the Gaussian recurrence and its boundary values. Reversing the indices $i\mapsto N-1-i$ exchanges $j$ and $mw-j$.

On a real space with orthonormal basis $e_0,\ldots,e_{N-1}$ set $Ue_i=\sqrt{(i+1)(N-1-i)}\,e_{i+1}$, with $Ue_{N-1}=0$, and $D=U^*$. The boundary case $N=0$ gives $R_{0,0}=1$. A direct subtraction gives $[D,U]e_i=(N-1-2i)e_i$. Extend $U,D$ to the $m$-th exterior power by summing their action over the $m$ factors. In the orthonormal basis of increasing wedges these induced operators remain adjoints. Actions on different factors commute, so their commutator on a degree-$j$ wedge is the scalar $m(N-1)-2\sum i_t=mw-2j$. For any vector $v$ in that degree,


$$
\|Uv\|^2-\|Dv\|^2=(mw-2j)\|v\|^2.
$$


For $j<mw/2$ this makes $U$ injective from degree $j$ to degree $j+1$. The dimensions thus increase weakly to the center, and symmetry supplies the other half. [Proctor's linear-algebra treatment](https://doi.org/10.1080/00029890.1982.11995524) and [O'Hara's constructive proof](https://www.sciencedirect.com/science/article/pii/009731659090018R)

## Closest prior work and scope

- Reiner, Stanton and White's Proposition 10.1(iii) proves positivity after division by a $q$-integer for a symmetric unimodal numerator. Their Corollary 10.4 covers individual coprime quotients. Here the numerator difference is a sum with different centers. Using the quotient recurrence from both ends permits a distance of up to $a$ between the extreme centers. [*The Cyclic Sieving Phenomenon*, §10](https://doi.org/10.1016/j.jcta.2004.04.009)
- Reiner and Stanton's two-cell differences include a compensating power of $q$ to align centers. Phan's Lemma 3.3 concerns division of a palindromic unimodal numerator, and §9.5 studies changes with the degree inside a rational $q$-Catalan polynomial. The present comparison keeps the degree fixed and changes the rectangle width from $b$ to $b+2$. [Reiner and Stanton](https://doi.org/10.1023/A:1008623312887) and [Phan, §§3 and 9.5](https://hexagonmath.org/pdf/2610.00579v1)
- The literature search covered the originating paper and preprint, Johnson statistics, monotonicity and positivity with coprime endpoints, gap-two and prime-power variants, and Gaussian-polynomial difference and division theorems. I located Armstrong's $a\le20$ proof and the related results above. Priority for the uniform gap-two theorem remains unverified. Armstrong's unrestricted $b<c$ conjecture for arbitrary $a$ remains open in the sources examined. [Armstrong, revised preprint](https://arxiv.org/abs/2403.06318)

## Lean 4 specification and verification

The accompanying source uses only `import Init` from Lean 4.36.0. Its namespace is `RationalCatalan266`. [GapTwoCatalan266.lean](/workspace/shared/math-open-100-20261130/lean/GapTwoCatalan266.lean)

- `rect m w k` is defined by the rectangle $q$-Pascal recurrence with integer exponent $k$ and unit boundary polynomials.
- `quotient a g h` says that $h$ has support bounded on both sides and $h_k-h_{k-a}=g_k-g_{k-1}$ for every integer $k$. For $a>0$ this determines $h$ uniquely since a finitely supported $a$-periodic sequence is zero. For $g$ supported in nonnegative degrees, the recurrence starting on the left gives the same property for $h$.
- `gapTwoStatement` quantifies over all positive $a,b$ with both endpoint gcds equal to one. It asserts existence of the two quotient profiles and the inequality $h^{(b)}_k\le h^{(b+2)}_k$ for every $k$.
- `quotientNonneg` formalizes the two-cutoff coefficient lemma. `gapTwo` proves `gaussianShape → endpointPolynomiality → gapTwoStatement`. The two hypotheses are precisely the slope inequalities for the concrete `rect` and integral polynomiality for coprime endpoints. Their mathematical proofs are above. These are the remaining lemmas for an unconditional Lean formalization.

The installed checker accepted the reduction. The mathematical theorem has a complete proof above. The machine check covers the deduction from the two explicit inputs. The checker used one pinned CPU at niceness 19, a 512 MiB Lean allocation limit, a 5 GiB virtual-address limit, a 20-second CPU limit and a 30-second wall limit. The shared `resources.py` headroom check preceded each checker run and reported `launch_safe=true` for the successful run. No mathematical enumeration was required.
