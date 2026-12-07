# Lean status

A status applies to the statement on the result page. A finite witness can therefore have a complete formalization while a broader conjecture remains open.

| Lean status | Entries | Scope |
| --- | ---: | --- |
| ✅ Formalized stated result | 31 | The public Lean source covers the stated result in its specified model. |
| 🟡 Partial formalization | 22 | Lean covers a component, a conditional implication or a restricted case. |
| ⬜ No public formalization | 44 | This archive contains no Lean source for the entry. |

The scope descriptions use the archived sources and their recorded checks. Continuous integration separately rebuilds the [33-module November project](verification.md#rebuild-the-november-lean-project).

## Formalized stated result

| Result | What Lean checks | Evidence |
| --- | --- | --- |
| [Coefficientwise inequalities for rational q-Catalan polynomials](../results/266/README.md) | The gap-two and gap-three inequalities hold with the stated endpoint coprimality assumptions. The full module proves the polynomial formulation. | [Lean](../results/266/research/GapTwoCatalan266Full.lean) · [Notes](../results/266/research/proof-audit.md) |
| [Seven strong edge colors for generalized Petersen graphs](../results/308/README.md) | The construction gives seven induced matchings in P(n,4) for every n ≥ 9. | [Lean](../results/308/research/PetersenFour308.lean) · [Notes](../results/308/research/Proof.md) |
| [An attached path doubles the least Grundy period](../results/386/README.md) | The connected-subset move classification gives the Grundy sequences and their least eventual periods before and after attachment. | [Lean](../results/386/audit/bundle/ConnectedSubtraction386.lean) · [Notes](../results/386/audit/report.md) |
| [A six-card counterexample for iterated permutations](../results/443/README.md) | Exhaustion of the six-card permutations gives the four witness counts and the failure of the equivalence. | [Lean](../results/443/research/reference/443.lean) · [Notes](../results/443/research/reference/443.md) |
| [A bijection for two mixed binary-tree patterns](../results/450/README.md) | The tree involution exchanges the two pattern predicates and restricts to a bijection of the avoidance classes. | [Lean](../results/450/research/proof/450.lean) · [Notes](../results/450/research/proof/450.md) |
| [Two caterpillars with one edge-cover polynomial](../results/460/README.md) | The certificate computes both edge-cover polynomials and the degree obstruction for the two seven-vertex trees. | [Lean](../results/460/research/reference/Caterpillar460.lean) · [Notes](../results/460/research/reference/460.md) |
| [An obstruction to sorting chips on a tree](../results/472/README.md) | The explicit legal firing sequence reaches a terminal configuration and violates the root order-statistic inequality. | [Lean](../results/472/research/source/Ballot31.lean) · [Notes](../results/472/EXPOSITION.md) |
| [When keeping the turn beats passing](../results/507/README.md) | The two-trial decision criterion gives the strict rational counterexample in the stated three-trial chain. | [Lean](../results/507/research/math/Chat507.lean) · [Notes](../results/507/research/math/Written-report.md) |
| [Two distinct limits in Luck’s fragmentation recurrence](../results/752/README.md) | The formal recurrence has limits on the two specified doubling rays, with the stated strict separation. | [Lean](../results/752/research/evidence/Luck752.lean) · [Notes](../results/752/research/evidence/proof.md) |
| [Extremal good slopes modulo twice an odd prime](../results/787/README.md) | The odd-prime theorem counts actual permutations using their unique parameters and determines their good slopes. | [Lean](../results/787/audit/GoodSlopes787.lean) · [Notes](../results/787/audit/report.md) |
| [Worst-case coverage of a melded binomial bound](../results/872/README.md) | The registered coverage and sharpness theorems establish the worst-case value 19/20 in the stated binomial model. | [Lean](../results/872/audit/Audit872.lean) · [Notes](../results/872/audit/report.md) |
| [Parity balance of binary pattern avoidance](../results/898/README.md) | For binary words the formal classification covers every finite defect bound, including the registered bound of one. | [Lean](../results/898/audit/Parity898.lean) · [Notes](../results/898/audit/report.md) |
| [The longest descent in a 27-chip tree](../results/906/README.md) | The exact terminal maximum theorem proves the upper bound of seven and gives a reachable terminal word attaining it. | [Lean](../results/906/research/ActualTernary27.lean) · [Notes](../results/906/EXPOSITION.md) |
| [Two missing pegs on a triangular board](../results/909/README.md) | The certificate checks the paths and covers every unordered starting-vacancy pair on the specified board. | [Lean](../results/909/research/Bell909.lean) · [Notes](../results/909/EXPOSITION.md) |
| [A 187-coin plan for nine mints](../results/911/README.md) | The nine-mint certificate checks that all subsets give distinct outcomes with the 187-coin design. | [Lean](../results/911/research/Mint911.lean) · [Notes](../results/911/EXPOSITION.md) |
| [Height-two losing positions in triangular chocolate](../results/932/README.md) | The game classification and the semilinear description cover the stated even-parameter height-two losing positions. | [Lean](../results/932/research/Chocolate932.lean) · [Notes](../results/932/research/reviewed-proof.md) |
| [Rolling-die cycles on a three-row board](../results/946/README.md) | The rolling-strip model proves uniqueness of the edge set from the outer rows under the registered tour hypotheses. | [Lean](../results/946/research/Die946.lean) · [Notes](../results/946/research/proof-and-sources.md) |
| [Graceful labelings for a triangle and hexagons](../results/950/README.md) | The explicit labeling is bijective on vertices and realizes every required edge weight for the indicated windmills. | [Lean](../results/950/research/Windmill950.lean) · [Notes](../results/950/research/mathematics.md) |
| [Missing distances for six-mark integer rulers](../results/1007/README.md) | The quantified six-mark ruler inequality and the analytic comparison yielding the improved bound are checked. | [Lean](../results/1007/audit/bundle/Gap1007.lean) · [Notes](../results/1007/audit/report.md) |
| [Unbounded spare space in height-three ball sorting](../results/1030/README.md) | For each proposed number of spares the height-three theorem produces a balanced starting arrangement that cannot be sorted. | [Lean](../results/1030/audit/HeightThree.lean) · [Notes](../results/1030/audit/report.md) |
| [Radio labeling the cycle C₄q](../results/1047/README.md) | The radio-labeling theorem gives a feasible labeling and a matching lower bound for every q ≥ 4. | [Lean](../results/1047/research/Radio1047.lean) · [Notes](../results/1047/research/proof.md) |
| [Odd-prime labelings of seven-sided prisms](../results/1053/README.md) | The seven-sided prism construction is a bijection. The certificate checks both families of edges and extends them by the 72-row period. | [Lean](../results/1053/research/Heptagonal.lean) · [Notes](../results/1053/EXPOSITION.md) |
| [An eighteen-day obstruction in polyamorous scheduling](../results/1055/README.md) | The finite tree, its load and the matching-schedule counterexample through the eighteen-day horizon are formalized. | [Lean](../results/1055/audit/Math1055.lean) · [Notes](../results/1055/audit/report.md) |
| [Six-box partitions of the unit cube](../results/1087/README.md) | The later full project proves normalization and then six_box_sharp for partitions into six bricks. It closes the hypothesis in the earlier audit. | [Lean](../results/1087/research/evidence/SixBoxes1087-FullLean/FullSharpness.lean) · [Notes](../results/1087/audit/report.md) |
| [Fence ratios and their chain lower bound](../results/1109/README.md) | The global bridge identifies the polynomial with literal weak fillings for each fence and proves the adjacent ratio bound. The chain case realizes equality. | [Lean](../results/1109/research/audit/IndependentFence1109Global/GlobalBridge1109.lean) · [Notes](../results/1109/research/proof-and-sources.md) |
| [A quantitative square-peg bound for Lipschitz graphs](../results/1127/README.md) | The module proves existence with the stated half-gap bound and the sharpness of the coefficient over the specified graph pairs. | [Lean](../results/1127/audit/SquarePeg1127.lean) · [Notes](../results/1127/audit/report.md) |
| [No open (2,3)-knight tour on a 15-by-9 board](../results/1365/README.md) | The no_open_tour theorem proves the Hamiltonian-path obstruction for the (2,3)-knight on the 15-by-9 board. | [Lean](../results/1365/research/reviewed/Zebra1365-FullLean/ExactZebra.lean) · [Notes](../results/1365/research/proof-and-sources.md) |
| [An eighteen-weight witness on a pentagonal cylinder](../results/1386/README.md) | The five-by-nine witness has admissible entries, weight eighteen and the required neighbor sum at every zero. This label covers the finite witness. | [Lean](../results/1386/research/Witness1386.lean) · [Notes](../results/1386/EXPOSITION.md) |
| [Broadcast density on the square-octagon lattice](../results/1485/README.md) | In the formal square-octagon lattice model, exact_density_3_2 proves that 1/6 is the least feasible density. | [Lean](../results/1485/research/proof/SquareOctagon1485-FullLean/FullDensity.lean) · [Notes](../results/1485/research/proof-and-sources.md) |
| [Italian labeling on a circulant of order 5k + 2](../results/1486/README.md) | The two small orders and the infinite family are combined in exact1486 for the exact-neighbor-sum model and every k ≥ 2. | [Lean](../results/1486/research/proof/CirculantSAT.lean) · [Notes](../results/1486/EXPOSITION.md) |
| [Doubling edges in complete graphs](../results/1500/README.md) | The exactTwo theorem combines the bounds for the five orders and allows the two copies of a doubled pair to have different colors. | [Lean](../results/1500/research/evidence/CompleteGraphDoubling1500-FullLean/Exact.lean) · [Notes](../results/1500/research/proof-and-sources.md) |

## Partial formalization

| Result | What Lean checks | Evidence |
| --- | --- | --- |
| [Nonconvergence in the napkin-shunning problem](../results/202/README.md) | The recurrence from the midpoint seating model implies separated doubling subsequences and failure of the Cauchy criterion. The identification of this recurrence with the seating process is in the notes. | [Lean](../results/202/research/proof.lean) · [Notes](../results/202/research/notes.md) |
| [Connected induced sets in regular graphs](../results/407/README.md) | The terminal graph counts, the numerical core bound and the strict gap are checked. The structural reduction to these cases is in the written argument. | [Lean](../results/407/research/certificate.lean) · [Notes](../results/407/research/proof-407.md) |
| [The correction term in a symmetric determinant](../results/512/README.md) | The scalar continuant calculation and determinant base case are checked. The all-size determinant expansion is given in writing. | [Lean](../results/512/research/evidence/Rotundus.lean) · [Notes](../results/512/research/evidence/original-discovery.md) |
| [A weighted voter-model counterexample](../results/593/README.md) | The embedded chain gives the two-update probability 2503/61712 and its strict comparison with 1/28. The continuous-time interpretation is supplied in writing. | [Lean](../results/593/research/Voter593.lean) · [Notes](../results/593/research/math-notes.txt) |
| [A hypercube section that shrinks in dimension five](../results/624/README.md) | The finite-sum formula reverses the proposed inequality at offset 7/10, using the stated upper bound on the threshold. The section-volume interpretation uses the published formula. | [Lean](../results/624/research/Cube624.lean) · [Notes](../results/624/research/math-notes.txt) |
| [Limiting covariance of random fringe-subtree counts](../results/665/README.md) | The ordered-tree calculation proves strict positivity from the covariance expression. The probabilistic limit theorem comes from the cited paper. | [Lean](../results/665/research/665.lean) · [Notes](../results/665/research/proof.md) |
| [Minimum symmetry among minimum-Colless trees](../results/688/README.md) | The least-symmetry formula, its attainment and the rooted-isomorphism test are checked. The enumeration of the three attaining shapes is in the written classification. | [Lean](../results/688/research/Colless688.lean) · [Notes](../results/688/research/proof-and-sources.md) |
| [Finite partitions in a Penney pattern race](../results/697/README.md) | The nonexistence of matched finite partitions is proved for sums of word weights. The note identifies these weights with Bernoulli cylinder probabilities. | [Lean](../results/697/research/proof/Penney697.lean) · [Notes](../results/697/research/proof/Proof.md) |
| [Finch’s cube-shadow moment](../results/780/README.md) | The normalized sphere moment and its relation to a Gaussian expectation are checked. The geometric shadow identification and use of the published value are in the report. | [Lean](../results/780/audit/CubeShadow780.lean) · [Notes](../results/780/audit/report.md) |
| [A sharp mean triangle-area inequality](../results/794/README.md) | The projected-law and circle calculations prove the registered inequality conditional on the geometric circle-cubic inequality. | [Lean](../results/794/audit/Audit794.lean) · [Notes](../results/794/audit/report.md) |
| [Log-concavity of repeated stack-sorting descent counts](../results/825/README.md) | The Eulerian coefficient inequality is proved for all lengths. The transfer to actual stack-sorted counts takes a cited identity or real-rootedness result as input. | [Lean](../results/825/audit/Verify825.lean) · [Notes](../results/825/audit/report.md) |
| [Welfare under envy-freeness up to one good](../results/892/README.md) | The finite matching, allocation and welfare lemmas are checked. The construction of the evidence joining the cases is written. | [Lean](../results/892/audit/bundle/Audit892.lean) · [Notes](../results/892/audit/report.md) |
| [A limit for adaptive yes/no card guessing](../results/908/README.md) | The quantitative convergence and series estimates take the two finite game-value comparisons as hypotheses. The report proves those transfers. | [Lean](../results/908/audit/Math908.lean) · [Notes](../results/908/audit/report.md) |
| [Distance-three packings on an eleven-row cylinder](../results/921/README.md) | For every n ≥ 4 the exact maximum is proved for the column-mask predicate. The equivalence with graph distance on the cylinder is the written bridge. | [Lean](../results/921/research/Cylinder11.lean) · [Notes](../results/921/research/proof-and-sources.md) |
| [The largest enclosure made from 22 free pentahexes](../results/1003/README.md) | The 597-cell construction and finite sector minima are certified. The upper bound uses the geometric reduction documented in the audit. | [Lean](../results/1003/audit/bundle/Pentahex597.lean) · [Notes](../results/1003/audit/report.md) |
| [Tree shapes minimizing compact coalescent histories](../results/1056/README.md) | The profile calculations, finite cases and conditional global implication are checked. The all-size structural argument is written. | [Lean](../results/1056/audit/bundle/Coalescent1056.lean) · [Notes](../results/1056/audit/report.md) |
| [Maximum pile heights in Floridian solitaire](../results/1063/README.md) | The four-move theorem restricts the largest pile under explicit local hypotheses. The argument extending it across a periodic orbit is written. | [Lean](../results/1063/research/Floridian1063.lean) · [Notes](../results/1063/EXPOSITION.md) |
| [Degree-eight extremal triangle counts](../results/1354/README.md) | The published Examples module checks orders 17, 26 and 35 and the arithmetic obstruction. The archived report describes additional structural modules. | [Lean](../results/1354/research/Examples.lean) · [Notes](../results/1354/research/verification.md) |
| [An upper bound for peaceable queens on odd tori](../results/1499/README.md) | The published arithmetic module checks the parity rule and numerical comparison used in the odd-torus bound. | [Lean](../results/1499/research/Arithmetic.lean) · [Notes](../results/1499/research/PROOF.md) |
| [Wild numbers for complete graphs on 13 and 14 vertices](../results/wild-number/README.md) | The nine-point matching certificate and lifting lemmas compile. The passage from every minimum coloring of K₁₃ and K₁₄ to the finite criterion is written. | [Lean](../lean/november-2026/NinePoint.lean) · [Notes](../lean/november-2026/WILD_PROOF.md) |
| [Denominators of circular chromatic indices](../results/circular-edge-coloring/README.md) | The repeated-cycle construction certifies the exact circular ratio for q > 2. A separate finite check covers the restricted search considered for simple graphs. | [Lean](../lean/november-2026/Circular.lean) · [Notes](../lean/november-2026/ORIGINAL_RESULTS.md) |
| [Balance constants of ladder-poset extensions](../results/ladder-posets/README.md) | The modules compute the one- and two-point census and witness counts. The interpretation of the exhaustive enumeration as extensions of the fixed ladder is given in the accompanying argument. | [Lean](../lean/november-2026/LadderCensus.lean) · [Notes](../lean/november-2026/ORIGINAL_RESULTS.md) |

## No public formalization

- [Avalanche homology on a directed path](../results/64/README.md)
- [Real zeros of a Fibonacci-word generating function](../results/156/README.md)
- [The auxiliary Nim heap threshold](../results/168/README.md)
- [Which colored partitions occur on a grid frontier?](../results/178/README.md)
- [Small maximal packings of six-by-three rectangles](../results/312/README.md)
- [Strict log-convexity of Sun’s scalar binomial sums](../results/453/README.md)
- [Preimage counts for planar Rule 172](../results/454/README.md)
- [A pure O-sequence that fails log-concavity](../results/487/README.md)
- [Clique matching pennies with nine players](../results/552/README.md)
- [A sharp third-derivative radius for quintics](../results/638/README.md)
- [A rectangle classification for ordinary Young diagrams](../results/659/README.md)
- [The sharp Ptolemy constant for ellipses](../results/797/README.md)
- [Log-concavity of a noncentral chi radius distribution](../results/822/README.md)
- [A one-to-two ratio of Banzhaf voting powers](../results/851/README.md)
- [Counting integer tetrahedra at fixed diameter](../results/861/README.md)
- [Whirling ternary words](../results/934/README.md)
- [Universal words with three windows omitted](../results/1011/README.md)
- [A fixed four-weighing limit of thirteen coins](../results/1060/README.md)
- [A bijection between two inversion-sequence avoidance classes](../results/1107/README.md)
- [An obstruction to folding a Ferrers diagram onto a cube](../results/1117/README.md)
- [Broadcast domination on a path of four-cell rings](../results/1118/README.md)
- [A hole in a determinantal range](../results/1128/README.md)
- [Arithmetic progressions in the backward orbit of one](../results/1178/README.md)
- [Square classes in a rational Diophantine construction](../results/1180/README.md)
- [A fixed-witness obstruction for a seventh surround](../results/1181/README.md)
- [A saturated 25-vertex core in a Ramsey graph](../results/1183/README.md)
- [A conditional 7n/4 bound for no-three-in-line sets](../results/1185/README.md)
- [Finite-residue rules for inverse Collatz paths](../results/1186/README.md)
- [A spectral restriction for subgraphs of a cube](../results/1189/README.md)
- [A tetrahedron-free link-template bound](../results/1190/README.md)
- [A flag-counting interpretation for q-hit numbers](../results/1282/README.md)
- [A planar fractional path-packing optimum of 26/3](../results/1342/README.md)
- [Random Chomp on Ferrers boards](../results/1348/README.md)
- [A dip in the counts of maximal matchings](../results/1381/README.md)
- [A forty-four-letter counterexample for balanced words](../results/1384/README.md)
- [A sparse maximal packing of straight trominoes](../results/1464/README.md)
- [Orbit totals in shifted circular fences](../results/1471/README.md)
- [Quiet configurations of triangular Lights Out](../results/1487/README.md)
- [A binary counterexample to a multiplicity bound](../results/1493/README.md)
- [Four-rainbow domination on cylindrical graphs](../results/1497/README.md)
- [The Wiener index with four cut vertices](../results/1498/README.md)
- [Nine fixed weighings for an alternating coin](../results/1501/README.md)
- [Extending partial transversals in prime cyclic tables](../results/1502/README.md)
- [Word representation of four-row bishop graphs](../results/1503/README.md)
