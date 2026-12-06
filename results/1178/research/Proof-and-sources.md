# Paths to one

## Statement

Let $T(n)=\operatorname{odd}(9n+1)$ on the positive odd integers, where $\operatorname{odd}$ removes every factor of two. For each integer $M\geq1$, every residue $r\bmod M$ containing a positive odd integer, and every bound $B$, there exist a positive odd integer $n>B$ and an integer $j\geq1$ such that $n\equiv r\pmod M$ and $T^j(n)=1$.

## A worked example

$9\cdot7+1=64=2^6$. Thus $T(7)=1$.
$9\cdot101+1=910=2\cdot455$ and $9\cdot455+1=4096=2^{12}$, giving $101\to455\to1$.
For each $j\geq1$, $x_j=(64^j-1)/9$ is odd, positive and maps to 1. These starts are all 7 modulo 8.

For remainder 21 modulo 40, introduce the slow map $C$ that applies $H(x)=x/2$ on even inputs and $G(x)=(9x+1)/2$ on odd inputs. For $t\geq0$ its first three steps are


$$
21+40t \longmapsto 95+180t \longmapsto 428+810t \longmapsto 214+405t .
$$


Substituting $t=2$ gives the endpoint $1024=2^{10}$. Since 2 is invertible modulo 405, its powers repeat. If $L$ is any positive period, $t_j=(2^{10+jL}-214)/405$ provides starts $21+40t_j$ of unbounded size. Each reaches a power of two and then exactly 1.

The paired-clock illustration extends the same row by $H$, then $G$. In the subprogression $n=21+160t$ these two moves give


$$
214+1620t\ \longmapsto\ 107+810t\ \longmapsto\ 482+3645t .
$$


Here $3645=5\cdot 3^6$. Powers $2\cdot16^j$ stay at 2 modulo 5 and run through every residue equal to 2 modulo 3 on the $3^6$-clock, by Step 4 below. Since $482\equiv2\pmod5$ and $482\equiv2\pmod3$, arbitrarily large such powers lie in this exact ending class. Reducing the actual row $214\to107\to482$ modulo 5 gives the displayed steering example $4\to2\to2$.

## Proof for an arbitrary class

**1. Preserve the required start and its first moves.** Take an odd positive representative $r_0$. Use spacing $M$ when $M$ is even and $2M$ when $M$ is odd. Write that spacing $2^k m$ with $m$ odd and $k\geq1$. The starts $r_0+2^km t$, $t\geq0$, all belong to the chosen class. After $i\leq k$ slow moves their difference from the corresponding iterate of $r_0$ is $2^{k-i} m9^{j_i}t$, where $j_i$ counts the odd moves. This follows by induction. Before each of the first $k$ moves the difference is even, so the two inputs take the same branch. Thus all sufficiently large representatives of one class modulo the odd number $d=m9^{j_k}$ occur as endpoints.

**2. Plan a legal move on a whole class.** Suppose all sufficiently large $x\equiv u\pmod d$ are available, with $d$ odd. An $H$ move can give any sufficiently large $y$ such that $2y\equiv u\pmod d$. Its predecessor $2y$ is even. A $G$ move can give any sufficiently large $y$ such that $2y\equiv 9u+1\pmod{9d}$. Its predecessor $(2y-1)/9$ is an odd integer congruent to $u\bmod d$. Each condition defines one class because its modulus is odd. The new odd spacing is $d$ for $H$ and $9d$ for $G$. This proves by induction that after any chosen finite string every sufficiently large representative of the final class has a legal path back to a permitted start.

**3. Steer the part coprime to 6.** Factor $d=c3^s$ with $\gcd(c,6)=1$. On residues modulo $c$, both $H$ and $G$ are permutations. A finite permutation's inverse is a nonnegative power of that permutation. Thus words in $H,G$ can realize $D(x)=2x=H^{-1}(x)$ and $Q(x)=9x+1=D(G(x))$, and their inverses. The two compositions $Q(D(x))=18x+1$ and $D(Q(x))=18x+2$ differ by one. Invert the former and apply the latter to implement $z\mapsto z+1$. Every desired position on this clock is attainable. For $c=1$ the sole position is already attained. The permutations describe residue positions. Step 2 guarantees integer realizability after an endpoint is selected.

**4. Identify the powers of two that fit the larger 3-clock.** Choose an even $L\geq2$ with $2^L\equiv1\pmod c$ (take $L=2$ for $c=1$). Put $U=2^L$ and $e=v_3(U-1)\geq1$. Here $v_3(z)$ counts the factors of 3 in $z$. If $B=1+3^iw$ with $i\geq1$ and $3\nmid w$, then


$$
B^3-1=3^{i+1}(w+3^i w^2+3^{2i-1} w^3).
$$


The bracket is $w\bmod3$. Each cubing gains exactly one factor of 3. Consequently $v_3(U^{3^j}-1)=e+j$. For every $E\geq e$, the period of $U$ modulo $3^E$ is exactly $3^{E-e}$. This power returns to 1, and when $E>e$ the previous power of 3 does not. This period counts all residues which are 1 modulo $3^e$. Therefore, for a power $P$ of 2, $PU^t$ runs through every residue equal to $P\bmod3^e$ on the $3^E$-clock, while always equalling $P\bmod c$. Also, applying the same count to $U=4$ shows that powers of 4 fill every residue equal to 1 modulo 3 on any $3^e$-clock. Doubling fills all those equal to 2 modulo 3. Thus every unit modulo $3^e$ is a power of 2.

**5. Choose compatible positions on the two clocks.** Reserve $e$ copies of $G$ at the end of the string. As affine maps on odd residue clocks they satisfy $G^e(x)-G^e(z)=(9/2)^e(x-z)$. Modulo $3^e$ the right side vanishes. All inputs land at $p=G^e(0)\bmod3^e$, which is a unit because the last numerator is 1 modulo 3. The use of 0 here evaluates a residue expression. Choose $P=2^h\equiv p\pmod{3^e}$ by Step 4. Before the reserved moves, use Step 3 to reach $G^{-e}(P)\bmod c$. Append the reserved moves. The final class has spacing $c3^E$ with $E\geq e$, since the reserved moves alone added $2e$ to the 3-exponent. Its residue agrees with $P$ both modulo $c$ and modulo $3^e$.

**6. Lift, reverse and remove the twos.** Step 4 supplies an exponent $t$ such that $PU^t$ agrees with the final residue modulo $3^E$. It already agrees modulo $c$. Coprimality gives agreement modulo the full spacing $c3^E$. Adding multiples of the period to $t$ gives fitting powers of two of arbitrarily large size. By Step 2 each sufficiently large one has a legal backward route. The inverses on that fixed route, including those for the initial $k$ moves, are affine with positive slopes. The recovered starts grow arbitrarily large and belong to the required odd starting class. Each forward path then halves its final power of two down to 1. Taking only odd terms of the slow path gives exactly the accelerated dynamics $T$, with all factors of two removed at each odd step. This proves the assertion.

## Scope and sources

The statement selects some starts in each residue class. Whether every odd start reaches 1 is a different assertion. The orbit *starting* at 1 begins $1\to5\to23\to13$; its limiting behavior is not decided by this proof. The film presents a minor adaptation from private work #1178. The finite-permutation argument and the idea of back-tracing into arithmetic progressions have precedents in the classical $3x+1$ literature.

- Ingo Althöfer, *Collatz Prizes*, Prize 2. Primary source for the forward-orbit question with multiplier 9. https://althofer.de/collatz-prizes.html
- Kenneth M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*, Proceedings of the American Mathematical Society 134 (2006), 2861–2872. https://doi.org/10.1090/S0002-9939-06-08567-4
- Keenan Monks, Kenneth G. Monks, Kenneth M. Monks and Maria Monks, *Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*, Discrete Mathematics 313 (2013), 468–489. https://arxiv.org/abs/1204.3904
