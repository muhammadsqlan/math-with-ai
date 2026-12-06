# Open Math Chat 1056 independent audit

**The registered tree is the unique minimizing unordered shape for every positive leaf count.** For every deficit the same tree minimizes the number of admissible labelings. Some deficit coefficients tie, including the coefficient for the all-zero labeling. The global coefficient inequalities are established by the written proof. The strictness argument below adds the equality classification to attempt 2.

## The count

Let \(g_T(r)\) be the number of nonnegative integer labelings of the internal vertices satisfying every subtree bound, with total \(n-1-r\), and set it to zero outside \(0\le r<n\). These are assignments on positions of a fixed representative. A leaf has \(g(0)=1\). If the branches have deficits \(i,j\), the root label is \(1+i+j-r\). Consequently
\[
g_{(A,B)}(r)=\sum_{i,j}g_A(i)g_B(j)\,[r\le 1+i+j].
\]
In particular \(H(T)=g_T(0)\), \(W_T=\sum_r g_T(r)>0\), and \(H((A,B))=W_AW_B\). A coordinatewise improvement of a branch propagates to every ancestor. If it strictly lowers the branch's \(H\), it also strictly lowers its parent's \(H\). The all-zero labeling is the unique assignment with deficit \(n-1\).

## The interval comparison

Orient the two trees \(X,Y\). Their internal addresses form finite prefix-closed sets, so their union \(U\) and intersection \(I\) define full binary trees. For each \(s\), and every nonnegative, nonincreasing weight \(w\) on \(0,\ldots,s\), the required inequality is
\[
\sum_i g_U(i)g_I(s-i)w(i)\le\sum_i g_X(i)g_Y(s-i)w(i).
\]
The following proof uses ordinary integer intervals. This removes the parity convention on the step-two intervals in attempt 2.

Embed the trees in one finite binary template. Write \(e,f\in\{0,1\}\) for the internal-vertex supplies in its two copies. Fix the sum \(z_v\) of the deficits at every address, including \(z_{\rm root}=s\). The total available local label is \(h=e+f+z_L+z_R-z_v\). If \(h<0\) the fiber is empty. At absent addresses zero supplies throughout the subtree force every deficit and label to zero. All sums over these fibers are finite since the deficit in each copy is bounded by its number of internal descendants, including the vertex itself.

Work directly with the first deficit \(i_v\); the other is \(z_v-i_v\). For fixed child values, the first vertex label runs from 0 to \(h\) before applying the deficit limits. Thus the first deficit is obtained by convolving the two child multiplicity functions with the interval \([-h,0]\), translating by \(e\), and clipping to \([0,z_v]\). The boundary term is the unit mass at zero. Alignment changes \(e\) to \(\max(e,f)\) and keeps all totals fixed. This construction is reversible since the vertex label is determined by the three first deficits and the first supply.

Decompose every convolution into intervals, with multiplicity. For intervals \([l,u]\) and \([a,b]\) the layers are
\[
[l+a+k,u+b-k],\qquad 0\le k\le\min(u-l,b-a).
\]
At excess \(t\) above \(l+a\), the number of representations as a sum is the number of integers in \([\max(0,t-(b-a)),\min(u-l,t)]\). This equals the number of layers containing \(l+a+t\), including at and outside the endpoints. Indexing layers by both child indices and this \(k\) distinguishes repeated intervals.

For an aligned interval \(P\) and its ordinary partner \(Q\), write \(m([l,u])=l+u\), \(d([l,u])=u-l\). At a node of total \(z\) the invariant is
\[
m(P)-z\ge |m(Q)-z|,\qquad d(P)\le d(Q).
\]
Use the same layer indices throughout. The ordinary side admits every layer index admitted by the aligned side. Widths add and lose \(2k\); endpoint sums add. Translation preserves both inequalities because \(\max(e,f)\ge e,f\), with the new reference total changing by \(e+f\). For clipping, write the clipped endpoints of an interval as \(\max(0,l),\min(z,u)\). Substitution in the two inequalities proves that whenever the aligned interval survives, the ordinary interval survives and the invariant still holds. This last assertion is also the integer theorem **clip_pair** in the attached Lean source. An equivalent explicit check is to reflect intervals of negative centered midpoint, then use the clipped-radius and clipped-center formulas in attempt 2. Clipping preserves the common parity in its step-two notation because the supply difference is congruent modulo two to the supply sum.

At the root the aligned interval starts no earlier than its partner and has at most as many points. Matching the points in order starting from each left endpoint assigns each aligned point an ordinary point no further right. Its weight can only increase under this matching. Every complete aligned layer trace has its own ordinary trace, including when two numerical intervals coincide. Summation proves the inequality separately in every fiber and hence in total.

For siblings take \(w=1\), then sum the totals allowed by the root deficit. For a shallow \(X\) and a deeper \(Y\) in \((X,(B,Y))\), fix \(i+j'\!=s\) in \(X,Y\) and let \(j\) be the deficit of \(B\). The intermediate deficit ranges from \(\max(0,r-i-1)\) to \(s-i+j+1\). The number of choices is
\[
w(i)=(s+j+3-r)_+-(i+1-r)_+ .
\]
It is nonnegative and nonincreasing in \(i\). Thus \((U,(B,I))\) lowers each profile coefficient. At \(r=0\) the weight is \(s+j+2-i\), positive and strictly decreasing.

## Global reduction

The canonical plane representative starts with a perfect \(M\)-leaf tree, \(M=2^h\le n\le2M\), and expands the first \(n-M\) leaves into cherries. Reading the two halves gives exactly the registered nearest-power root split; at the dyadic midpoint either choice gives the same unordered pair. All these representatives are nested by internal addresses as \(n\) increases.

Induct on leaf count, replacing both branches by their canonical trees using coordinatewise monotonicity. Order their sizes \(a\le b\). If the larger child of \(T_b\) has \(d>a\), write its other child size as \(c\). In the shallow/deep comparison take the nested \(T_a,T_d\). It exchanges their positions. After canonicalizing the new proper branch of size \(a+c\), the root sizes are \(d,a+c\), both larger than \(a\). Repeating terminates since their sum is fixed. The single-leaf cases are immediate.

At the stopping split, \(b\le2a\). Put \(M=2^{\lfloor\log_2 a\rfloor}\), so \(M\le a<2M\).

* If \(b\le2M\), write \(a=M+x,b=M+y\). Place their bottom expansions at opposite ends of the perfect template. Union and intersection expand respectively \(\min(M,x+y)\) and \(\max(0,x+y-M)\) leaves. The sibling comparison gives a perfect \(M\)-leaf branch when \(x+y\le M\), or a perfect \(2M\)-leaf branch when \(x+y\ge M\). This is the canonical split, including the tie. Induction supplies the other branch.
* If \(b>2M\), then \(b<3M\). Otherwise the canonical \(T_b\), with \(3M\le b<4M\), has a \(2M\)-leaf child, contradicting the stopping condition. Write \(T_b=(T_M,T_{M+y})\), \(a=M+x\), \(0<y\le x<M\). Orient the \(M+x\) and \(M+y\) trees from opposite ends. The shallow/deep comparison gives either a deep perfect \(M\)-leaf intersection alongside the unchanged perfect \(M\)-leaf tree, or a shallow perfect \(2M\)-leaf union. In either case the root has a perfect \(2M\)-leaf branch. Since \(3M<n=3M+x+y<5M\), this is the nearest dyadic size. Apply induction to the other branch.

These replacements prove \(g_{T_n}(r)\le g_T(r)\) simultaneously for all \(r\).

## Strictness and uniqueness

For a nested exchange with \(d>a\), use the largest possible paired deficit \(s=(a-1)+(d-1)\). Both branches have just the all-zero labeling there. The first deficit moves from \(a-1\) to \(d-1\). The weight \(s+j+2-i\) drops by \(d-a\). Every other total is weakly improved, giving a strict improvement in \(H\).

There is also strict loss of unweighted multiplicity whenever the two internal address sets are incomparable. Choose prefix-minimal exclusive addresses \(p\in X\setminus Y\), \(q\in Y\setminus X\). They are incomparable, and every proper ancestor of either address is shared. Let \(v\) be their last common ancestor and \(K=\operatorname{dist}(v,p)+\operatorname{dist}(v,q)\). Prescribe paired deficit 1 at each chosen address, pass all supply up the two paths strictly below \(v\) by setting \(z=2+z_L+z_R\) at every path-interior vertex, prescribe \(z_v=K\), and set every other paired deficit to zero.

All splits below \(v\) are forced. Each common path-interior vertex contributes one unit per copy. The local capacities at \(v\), including its own supplies, are \((K,K)\) before alignment and \((K+1,K-1)\) afterward. The number of ways to split \(z_v=K\) consequently drops from \(K+1\) to \(K\). Higher vertices with zero paired deficit allow every such split and then determine their labels uniquely. This gives a strict fiber. Since the interval matching holds separately in every fiber, the loss survives every everywhere-positive nonincreasing weight, including both weights used at root deficit zero.

In the same-level stopping case, an imperfect tree on each side with \(0<x,y<M\) makes the two expansions incomparable by their opposite end leaves. The remaining cases \(x=0\) or \(y=M\) already have the canonical unordered root split. In the deep case \(0<y\le x<M\) always gives incomparability. Hence canonical children of any noncanonical root split can be strictly improved. A noncanonical child at a canonical split gives strictness by induction and \(H((A,B))=W_AW_B\). Together these arguments prove equality exactly on the canonical unordered isomorphism class. This strictness argument is additional to the written result of attempt 2.

## Prior equivalents and priority

Disanto and Rosenberg's Corollary 7 and Theorem 8 supply the original matching-history count and recurrence. Their §3.3, equation (5), and Figure 5 give the same minimizing shapes through 15 leaves. Theorem 16 concerns growth on completely balanced trees. Their §6 asks for the extremal shapes. Degnan and Rhodes' Definition 7 and Lemma 12 give the population-history interpretation. These results already cover the statistic, the finite observations, and the proposed shape. [Disanto and Rosenberg, 2019](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2019-JMathBiol.pdf) · [Degnan and Rhodes, 2015](https://arxiv.org/html/1508.06672v1)

Chapoton gives an exact earlier polynomial equivalent. Delete the original leaves and decorate each remaining vertex with its own singleton. Descendant set sizes are then the subtree capacities. The arbor polytope's inequality (1) is exactly the system of label bounds; the coefficient of \(X^{n-1-r}\) in its height polynomial \(F_{t,1}\) is \(g_T(r)\). Proposition 2.1 computes that polynomial. Thus the deficit profile and its convolution recurrence are known objects. [Chapoton, definition (1) and Proposition 2.1](https://arxiv.org/html/2503.04247v2)

In the 2026 preorder generalization, \(H\) is also the number of maximal elements of the coordinatewise lattice-point poset: a point with unused total capacity can increase its root coordinate, and a saturated point is maximal. This identification also appears as weakly increasing words in Remark 4.10. Athanasiadis, Xiao and Yan study Ehrhart, descent and support statistics on special arbors; Menon's August 2026 paper concerns gamma-positivity for octopuses. These works provide other statements about the same class of polytopes. [Chapoton and Athanasiadis, Remark 4.10](https://arxiv.org/html/2605.26916v1) · [Athanasiadis, Xiao and Yan](https://arxiv.org/abs/2603.11654) · [Menon](https://arxiv.org/abs/2608.13247)

A further interpretation is the number of parking distributions on the internal tree oriented away from the root, with one parking place per vertex. A driver preferring a vertex can park in its descendant set. The reachable-set Hall criterion reduces to the subtree bounds because any union of descendant sets is a disjoint union of maximal ones. Forgetting driver order leaves precisely the label multiplicities; \(r\) records the number of vacant places. This distinction matters when checking results that count ordered preferences or orient edges toward the root. [King and Yan, directed parking criterion](https://people.tamu.edu/~huafei-yan/Files/SourceDigraphs.pdf)

Disanto and Rosenberg's Proposition 4 for root ancestral configurations identifies the same tree as a maximizer of a different statistic. Cleary, Fischer and St. John prove minimization for a class of sums of functions of descendant leaf counts. An explicit obstruction to applying their result to \(H\) is available on nine leaves. Let \(P,C\) be the perfect and comb four-leaf trees and \(L\) a leaf. The trees \((P,(L,C))\) and \((C,(L,P))\) have exactly the same multiset of internal subtree sizes, \(\{2,2,2,3,4,4,5,9\}\), and have 504 and 518 histories. Lean verifies both counts and equality for every additive score with a natural-valued summand. [Disanto and Rosenberg, Proposition 4](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2017-JCompBiol.pdf) · [Cleary, Fischer and St. John](https://arxiv.org/abs/2502.12854)

Searches through 1 December 2026 under compact histories, population histories, source-tree parking distributions, arbor/preorder polytopes, height profiles and greedy-tree extrema included primary articles, arXiv, bioRxiv, HAL, Zenodo, OSF, Figshare and a public Lean problem archive. I found no earlier proof of the all-size comparison or its uniqueness. Priority remains provisional; inaccessible citation-API results were not treated as evidence of absence.

## Lean and replay

The source uses Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, and imports only Init. It defines arbitrary vertex labelings on a fixed representative, recursively enforces all original subtree bounds, and enumerates the admissible labelings at each deficit. The theorems listings_spec, listings_nodup and listings_length prove exact membership, the absence of duplicate assignments and agreement with the numeric recurrence. The actual tie-broken dyadic definition is certified by nearest and canonical_size.

The source proves global_iff_splits, the termination reduction splits_of_steps, the stopping-size bounds, and equality_iff_from_comparisons with its two explicit comparison hypotheses. It proves the exact convolution layer multiplicities, clipping, the two-level weight formula and the strict capacity calculation. Theorems trace_pair and sum_trace_prefix prove the interval-matching induction and the prefix inequality over any supplied finite family of indexed layer traces. The theorem throughSixteen is unconditional coordinatewise minimality for all trees with at most 16 leaves, certified by integer arithmetic in the kernel.

**Remaining written inputs for the all-size result.** One must identify the fixed-total, indexed trace sum with the actual labeling count, bound its finite index set, and sum fibers to obtain the sibling and shallow/deep inequalities. One must construct the nested and opposite-end representatives, identify their unions and intersections, and instantiate the resulting moves as splitStep and RigidSplit. The strict fiber's construction in the actual trees and the maximal-deficit exchange also remain written. These are mathematical arguments above; the Lean file contains no assumed global theorem. The attempt-2 note provided a scope description; this replay used independently written source.

The checked declarations together use only propositional extensionality, classical choice and quotient soundness (propext, Classical.choice, Quot.sound). Every declaration was checked without placeholders, new axioms or native decision procedures. The successful check used one low-priority pinned CPU, a 640 MiB Lean limit, a 768 MiB RSS watchdog and bounded CPU and wall time. Independent Python checks directly enumerated all labels on 48 unordered representatives through eight leaves. For all 38,809 ordered pairs with up to six internal vertices per tree, 3,035,751 prefix inequalities passed and all 35,446 incomparable pairs lost unweighted multiplicity for at least one fixed root sum. These are replay checks on the proof. The included Lean source, Python verifier and logs contain the exact statements, finite data and output.

## Reproduce the verification

With Python 3 and the Lean 4.36.0 Linux distribution, run `python3 replay.py /path/to/lean` from the unpacked directory. The supplied replay uses only the Python standard library and Lean Init. The shared results directory was read-only. The audited attempt-2 input has SHA-256 `90412da20d7eea4d4060fa0543783393ce3a84bb4f40b2c9236d628d4afee3d9`.
