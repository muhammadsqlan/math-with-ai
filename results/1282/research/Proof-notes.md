# Why the flags give exactly the Lewis–Morales hit numbers

These notes give the algebra behind the last two scenes of *Three Lines and a Counting Proof*. The field size $q$ is fixed throughout the argument. We work in $V=\mathbf F_q^n$ with $0\le m\le n$ and any board $B\subseteq[m]\times[n]$. Write $S_i\subseteq V$ for the coordinate subspace spanned by the columns allowed in row $i$.

## The object being counted

A flag is a chain $0=U_0<U_1<\cdots<U_m\subseteq V$ with $\dim U_i=i$. On step $i$, put $U=U_{i-1}$, $W=U_i$, $S=S_i$, and set



$$
s=\dim U,\qquad d=\dim(U\cap S),\qquad
 \epsilon=\dim(W\cap S)-\dim(U\cap S).
$$



The quotient $(W\cap S)/(U\cap S)$ embeds in the one-dimensional space $W/U$. Thus $\epsilon$ is zero or one. A hit is a step with $\epsilon=1$. On every step choose $v\in U\cap S$. On a miss also choose $w\in U$. The choices may be zero and are independent. The weight of a decorated flag is $t^{\#\mathrm{hits}}$. We show that their generating polynomial is $P(B,q,t)=\sum_{r=0}^m H_r(B,q)t^r$.

## Start with the original rank formula

Let $a_j$ count all matrices of rank $j$ supported on $B$, including the zero matrix at $j=0$. Set $[h]_q=(q^h-1)/(q-1)$ and $[h]!_q=\prod_{u=1}^h[u]_q$. An empty product equals one. Define



$$
D=q^{\binom m2}\frac{[n]!_q}{[n-m]!_q},\qquad
 P(B,q,t)/D=\sum_{j=0}^m a_j
 \prod_{h=0}^{j-1}\frac{t-q^h}{q^n-q^h}.
$$



This is Definition 3.1 of Lewis and Morales after substituting $M_j=a_j/(q-1)^j$ and collecting factors. In particular $\prod_{h<j}(q^n-q^h)=q^{\binom j2}(q-1)^j[n]!_q/[n-j]!_q$.

For the diagonal $2\times2$ board over $\mathbf F_2$, $D=6$ and $(a_0,a_1,a_2)=(1,2,1)$. The polynomial is $6+4(t-1)+(t-1)(t-2)=4+t+t^2$. This numerical example specializes the authors' Example 3.2(iii).

## Count the same rows inside a random container

For any starting space $U$ of dimension $s$ and a list $\mathcal R$ of $\ell\le n-s$ row spaces, define



$$
f_U(\mathcal R;t)=\sum_{(v_i)\in\prod_{S_i\in\mathcal R}S_i}
 \prod_{h=s}^{\dim(U+\langle v_i\rangle)-1}
 \frac{t-q^h}{q^n-q^h}.
$$



Its degree is at most $\ell$, since each row adds at most one dimension. With the full list, $f_0=P/D$. For $s\le k\le n$, choose a uniform $k$-dimensional subspace $Z\supseteq U$. Then



$$
f_U(\mathcal R;q^k)=
 \mathbb E_{Z\supseteq U}\prod_{S_i\in\mathcal R}|S_i\cap Z|.
$$



To see this, fix a row tuple. Test the independent directions it adds to $U$, in order. After an $h$-dimensional space is known to fit, the probability that one fixed further direction fits is $(q^k-q^h)/(q^n-q^h)$. This follows from symmetry of the remaining vectors outside the known space, or by counting lines in its quotient. If another direction is needed when $h=k$, the probability is zero. Summing the resulting containment probabilities gives the displayed equality. Holding $Z$ fixed instead gives one factor $|S_i\cap Z|$ per row.

## Add the next flag space

Write $\mathcal R=(S,\mathcal R')$ and $a=|S\cap U|$. We claim the polynomial recurrence



$$
f_U(S,\mathcal R';t)=
 a\,\mathbb E_{W\gtrdot U}
       [(t/q^s)^{\epsilon}f_W(\mathcal R';t)] . \tag{1}
$$



Here $W\gtrdot U$ ranges uniformly over all $(s+1)$-spaces containing $U$, and the weight of a miss is one. At $t=q^k$ with $k>s$, first choose $Z$, then choose $W$ uniformly with $U<W\subseteq Z$, $\dim W=s+1$. Both this procedure and the reverse one (choose $W$, then $Z$ containing $W$) are uniform on the same incidence pairs. This is because the number of eligible subspaces for the second choice is constant in each procedure.

Conditional on $Z$, the line $W/U$ is uniform in $Z/U$. It is a hit exactly when this line lies in $((S\cap Z)+U)/U$. Write $b=\dim(S\cap Z)-\dim(S\cap U)$. The favorable space has $q^b-1$ nonzero vectors, the full quotient has $q^{k-s}-1$, and each line contributes $q-1$ such vectors. The conditional mean of the weight in (1) is



$$
1+(q^{k-s}-1)\frac{q^b-1}{q^{k-s}-1}=q^b.
$$



Multiplying by $a$ gives exactly $|S\cap Z|$. The factors for every remaining row depend only on $Z$ in this averaging order. This proves (1) at $q^{s+1},\ldots,q^n$.

**The endpoint matters when the board is square.** Both $f_U(\mathcal R';t)$ and $\mathbb E_W f_W(\mathcal R';t)$ have degree at most $\ell-1$. The incidence-pair count with the remaining rows alone shows that they agree at the $n-s$ points $q^{s+1},\dots,q^n$. Since $\ell-1<n-s$, they agree identically. At $t=q^s$ the container is $U$ and every multiplier $(t/q^s)^\epsilon$ equals one. The left side of (1) there is $a f_U(\mathcal R';q^s)$, which now equals the right side. Both sides of (1) have degree at most $\ell$ and agree at $n-s+1>\ell$ points. This proves (1) everywhere. For an empty remaining list the polynomial is one.

## Restore the normalization

Each $s$-space has $[n-s]_q$ one-dimensional extensions. Thus the successive uniform choices in (1) give a uniform flag among $[n]!_q/[n-m]!_q$ flags. Multiplication by $D$ converts the average to a sum and supplies $\prod_{s=0}^{m-1}q^s=q^{\binom m2}$. Each hit then carries weight $tq^d$ and each miss carries weight $q^d q^s$. In particular,



$$
H_r(B,q)=\sum_{\substack{F\\\sum_i\epsilon_i=r}}
        q^{\sum_i\{\dim(U_{i-1}\cap S_i)+(i-1)(1-\epsilon_i)\}}.
$$



Each summand counts the independent vector choices on that flag. This proves $H_r(B,q)\in\mathbf Z_{\ge0}$ for every $0\le r\le m$. An empty family of flags with a specified hit count contributes zero. With $m=0$ the empty flag contributes one.

## Recheck the three-line example

| Middle space | Row 1 | Row 2 | Free vector choices | Contribution |
| --- | --- | --- | --- | --- |
| A line | hit | hit | Both shared vectors are zero | $t^2$ |
| B line | miss | miss | On step 2 both $v$ and $w$ are independently zero or $B$ | $4$ |
| C line | miss | hit | Every choice is forced to zero | $t$ |

The letter $B$ in the last column of vector choices denotes the vector $(0,1)$ of the small example.

## Literature and scope

The film addresses the values at individual prime powers of the hit numbers in Conjecture 6.3. Lewis and Morales also ask for a combinatorial interpretation in Question 6.1. The source of the polynomial and the numerical example is Joel Brewster Lewis and Alejandro H. Morales, *Rook theory of the finite general linear group*, Definition 3.1 and Example 3.2(iii). [Primary text](https://arxiv.org/html/1707.08192v2)

The stronger coefficient question varies the field size, putting $q=x+1$. Even polynomiality in $q$ can fail on arbitrary boards. Jeffrey Chen and Jesse Selover prove that for square boards the coefficient of $x$ in the expansion modulo $x^2$ is nonnegative. Their Conjecture 4.1 also treats higher coefficients for polynomial descriptions on suitable unbounded sets. The fixed-field flag count does not establish those coefficient inequalities. [Published paper, Theorem 4.10](https://doi.org/10.54550/ECA2026V6S3R22)
