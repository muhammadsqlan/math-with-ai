# Open Math Chat 1007 independent verification

Verification date: 1 December 2026. The checked input is the result file with SHA-256 `906e1c5674e47c2abe9a66125cb4efd326741b821bd3dc039a5e163634e06834`.

## Result

Let \(x\) be the unique root of \(\tan x=x\) in \((\pi,3\pi/2)\). Put \(c=(5(-2\sin x/x)-2)/8\) and \(\varepsilon_*=\tfrac54(c-\tfrac2x\sin(xc/2))\). If \(b\) six-mark rulers have increasing integer marks from 0 through \(U\), and all their positive differences are globally distinct, the number of missing distances is \(m=U-15b\). For every integer \(U\ge1\),
\[
 (c+10^{-5})U < (c+\varepsilon_*)U \le m.
\]
The rational headline gives an uncovered fraction \(0.0215520352640270717603\ldots\). The stronger expression gives \(0.0215525466526686646985\ldots\), or about \(2.15525466527\%\). Their common baseline is \(0.0215420352640270717603\ldots\). The analytic increment is \(0.0000105113886415929381561\ldots\). Equivalently, the stronger estimate gives \(M(b,5)\ge 15b/(1-c-\varepsilon_*)\), with coefficient \(15.33040936300057847\ldots\).

## Finite Fourier proof

1. Put \(V=U+\tfrac12,\ y=x/(2V),\ p=m/V\). The disjoint, injective difference map has \(15b\) values in \([1,U]\). Its complement \(L\) has size \(m\). In particular \(0<y<\pi\) and \(0\le my\le Uy<x/2<\pi\).
2. The angles \(2dy\) are in \((0,x)\subset(0,2\pi)\). Their cosines are \(-\cos|2dy-\pi|\), increasing with distance from \(\pi\). Sublevel sets of the distance are intervals of grid indices. The \(m\) smallest cosines can be chosen as a consecutive block, including either boundary index in a tie. The sum of a block starting at \(k\) is \(\cos((2k+m-1)y)\sin(my)/\sin y\). Hence \(\sum_{d\in L}\cos(2dy)\ge-\sin(my)/\sin y\), also for \(m=0\). In the Lean proof the comparison block begins at \(\lceil(\pi-my)/(2y)\rceil\). All its entries lie below the common cutoff and all allowed entries outside lie above it. This proves the bound even if the comparison block extends past \(U\).
3. Expanding the squared modulus for each ruler gives \(0\le6b+2\sum_{d\in D}\cos(2dy)\). Each off-diagonal unordered pair contributes twice, and the identical-label terms contribute six. The full interval satisfies \(2\sin y\sum_{d=1}^{U}\cos(2dy)=\sin((2U+1)y)-\sin y=\sin x-\sin y\). Subtracting the leave and using its lower bound yields \(0\le(6b-1)\sin y+\sin x+2\sin(my)\).
4. For \(b\ge1\), the coefficient \(6b-1\) is positive, so replacing \(\sin y\) by \(y\) preserves the upper bound on the right. Use \(6b-1=2(V-m)/5-6/5\), \(my=xp/2\), and divide by \(x>0\). With \(h(t)=t-\tfrac2x\sin(xt/2)\) this is \(p\ge c+\tfrac54h(p)+3/(4V)\). Since \(h(0)=0\) and \(h'(t)=1-\cos(xt/2)\ge0\), first \(p\ge c\), then \(p\ge c+\tfrac54h(c)\). Finally \(m/U\ge p\).
5. The tangent identity gives \(-\sin x/x=-\cos x=1/\sqrt{1+x^2}\) and \(0<c<1/4\). Thus \(0<xc/2<\pi\), so \(0<\varepsilon_*<5c/4\). For \(b=0\) the missing fraction is one, exceeding \(9c/4\). This branch covers scopes too small for even one ruler.

## Rational gain and decimals

At \(r=449/100,\ s=2247/500\), the ratio of consecutive magnitudes in the series for \(g(t)=\sin t-t\cos t\) is \(t^2/[2k(2k+3)]<1\) for \(k\ge2\). The signs of the tails give \(S_8(r)\le g(r)\) and \(g(s)\le S_9(s)\). The first rational is \(0.01459606089\ldots\), the second \(-0.00257150086\ldots\). Since \(g'(t)=t\sin t<0\) on the specified interval, \(r<x<s\).

For \(d=43/2000\), the exact comparison \((1+s^2)(8d+2)^2=99.994080297024<100\) proves \(d<c\). At \(z=xd/2<sd/2=0.0483105<1/20\), the alternating series gives \(z-\sin z\ge z^3/6-z^5/120\). Thus
\[
 \varepsilon_*\ge\tfrac54h(d)>
 \tfrac{5r^2d^3}{96}(1-1/8000)
 =0.00001043404109418074544270833\ldots>10^{-5}.
\]
The independent decimal checker brackets the zero by rational endpoints \(10^{-47}\) apart using signed truncations of \(g\). It bounds \(c\) by endpoint cosines and \(\varepsilon_*\) by endpoint sines. All decisions use exact fractions. Displayed rounded digits are accompanied by strict rational interval assertions in the code.

## Lean coverage

`Gap1007.lean` proves the literal registered proposition (`verified`), the stronger expression (`sixMarkStrong`), the rational increment, and existence and uniqueness of the defining root (`rootUnique`). Its only assumptions for the uniform bound are those in the question. The root location, gap counting, Fourier identity, block bound, sine estimate sufficient for the gain, monotonicity, finite correction, and empty-family case all have proofs. The run used Lean 4.19.0 with mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The axiom reports on the four exported declarations list `propext`, `Classical.choice`, and `Quot.sound`.

The Lean proof obtains trigonometric signs at the two endpoints by validated dyadic angle doubling. It proves the rational gain using \(z-\sin z\ge(21/128)z^3\) in the needed interval, from mathlib's fourth-order error bound. These substitutions give the same final theorem. The original proof's alternating-remainder derivation, its specific fifth-degree sine inequality, and the long decimal enclosures were checked separately. The formal proof derives its estimates from mathlib.

`OriginalComparisons.lean` reproduces the original five arithmetic comparisons on Lean 4.36.0, with an added axiom print. That short certificate alone proves rational inequalities about the two truncated polynomials and three rational expressions. The ruler theorem is proved in the longer file.

## Priority and equivalent formulations

- Ma and Yi use exactly these ordinary integer differences. Their Theorem 3.1 gives the asymptotic baseline \(c\). Equation (5) estimates each missing cosine by \(-1\). Section 6 asks specifically about using several frequencies. The strict numerical improvement here uses a single frequency. The arXiv record inspected lists v1, 13 August 2026. [Ma and Yi, Sections 3, 5 and 6](https://arxiv.org/html/2608.13739v1#S3) · [Version history](https://arxiv.org/abs/2608.13739).
- The sine quotient for separated points predates the packing problem. Rødseth's equation (4) states a stronger modulus bound. Take \(N=m\), separation \(\delta=2y\), and points \(e^{2idy}\). Their successive gaps are at least \(2y\), including the wraparound gap since \(2Uy<x<2\pi\). Taking the negative real part gives exactly the leave estimate. Rødseth also attributes an earlier separated-points result with a semicircle occupancy hypothesis to Lev. [Rødseth, Section 2, equation (4)](https://arxiv.org/pdf/0812.4653#page=4).
- An ordinary \((b,5)\) difference triangle set is the same normalized family. Shearer's Remark 2, equation (5), gives \(M(b,5)\ge(91b+6)/6\). Its asymptotic uncovered fraction is \(1/91\). Shearer compares the earlier Kløve and Lorentzen–Nilsen bounds and identifies this formula as the six-mark solution of the displayed LP. The construction papers provide finite examples with small scopes. [Shearer](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r31/pdf#page=3) · [Chee and Colbourn](https://arxiv.org/abs/0712.2553) · [Shehadeh, Kingsford and Kschischang](https://arxiv.org/abs/2502.19517).
- Ho identifies the minimum scope with the minimum edge count of a graceful graph containing \(b\) edge-disjoint copies of \(K_6\). For the converse, identify the zero-mark vertices and put a pendant vertex at each missing distance. Each nonzero mark is itself a covered distance, so all new labels are available and distinct. Ho's Corollary 4.4 gives the same limiting positivity constant, and the discussion after Corollary 5.5 explicitly compares the two bounds at six marks. [Ho, v2, printed page 21](https://hexagonmath.org/pdf/2610.00316v2#page=21).
- Among the recent public records, Orden's explainer, updated 29 November 2026, and its linked Zenodo v3 concern five marks per ruler (\(k=4\)), with 16–21 rulers. Notik's arXiv v2 of 24 November concerns one real ruler and compares its optimum with the integer optimum through ten marks. Hou, Liu and Zhao pack translates of specified progressions. Liu, Feng, Wang and Zhang determine a perfect-family spectrum at block size four. Bernshteyn and Tait study one difference basis covering a whole interval with repetition allowed. [Orden and links to the archive](https://cyborgmathematics.com/writing/difference-triangle-sets-from-zero) · [Notik](https://arxiv.org/abs/2611.22656) · [Hou, Liu and Zhao](https://arxiv.org/abs/2609.07487) · [Liu et al.](https://arxiv.org/abs/2510.20446) · [Bernshteyn and Tait](https://arxiv.org/abs/1901.09411).

The public-source search used the packing, leave-density, minimum-scope, separated-point, and graceful-clique formulations. The search found an exact antecedent for the trigonometric step and no earlier explicit statement of the improved uniform six-mark theorem. The application follows by combining known ingredients. Priority for that application remains provisional. Direct searches of some archive endpoints were inaccessible, including the Zenodo API/record through the web interface, so the recent Zenodo comparison uses the author's dated version description.
