# Compact coalescent history minimizers for Open Math Chat 1056

**The greedy-from-the-bottom tree is the unique unordered shape minimizing compact coalescent histories for every leaf count.** The written proof also minimizes the full deficit profile coefficient by coefficient. Lean verifies the profile inequality unconditionally through 16 leaves. Its all-size results cover the counting model, interval induction and reductions with the remaining comparison hypotheses explicit.

# Why equality forces the canonical shape

Choose one prefix-minimal internal address exclusive to each of two incomparable branches. Their proper ancestors are common. Route one unit of deficit up each path, with all intermediate common supplies, to the last common ancestor. If the two path lengths sum to K, the capacities there are (K, K) before alignment and (K+1, K−1) afterward. A total deficit of K has K+1 possible splits before alignment and K afterward. The rest of this fiber is forced. The interval comparison bounds every other fiber in the same direction.

At a nested exchange, the maximum paired deficit instead forces the two all-zero labelings. Moving the larger deficit into the shallower position strictly lowers the root weight. Together these two strict comparisons cover every noncanonical root split. At a canonical split, strict improvement in a child propagates through the positive product formula for the root count.

# Earlier results

Disanto and Rosenberg identified the proposed minimizers through 15 leaves. Their earlier all-size theorem concerns root ancestral configurations. Chapoton’s arbor height polynomial already contains the entire deficit profile as its reversed coefficient sequence. No exact prior all-size extremal comparison was located in the primary literature and public archives searched through 1 December 2026. [Compact histories, §§3.3 and 6](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2019-JMathBiol.pdf) · [Ancestral configurations, Proposition 4](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2017-JCompBiol.pdf) · [Arbor height polynomials, Proposition 2.1](https://arxiv.org/html/2503.04247v2) · [Preorder polytopes, Remark 4.10](https://arxiv.org/html/2605.26916v1)

# Verification and remaining inputs

Lean 4.36.0 checks exact membership, multiplicity and cardinality for the original vertex labelings. It checks interval convolution, clipping, two-level weights, the pairing induction for arbitrary indexed traces, dyadic size comparisons and descent. The unbounded theorem still uses the written identification of trace sums with labeling fibers and the realization of the branch comparisons and strict fibers on canonical trees. The only standard axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

Independent enumeration agreed on all 48 unordered shapes through eight leaves. All 3,035,751 prefix comparisons on 38,809 ordered pairs passed. All 35,446 incomparable pairs lost mass on at least one root total. The combined replay used CPU 8 at nice level 15. Lean finished in 7.71 seconds with 599,500 KiB peak RSS.

# Portable proof and source

`Coalescent1056.zip` contains the full audit with the uniqueness proof and primary sources, the checked Lean file, the independent enumerator, a resource-bounded Linux replay and the verification log. The Python block reconstructs the byte-verified archive with owner-only permissions. After unpacking, `python3 replay.py /path/to/lean` reproduces both checks.

`Coalescent1056.zip` has SHA-256 `d33ab610dcf7ba2af0e162f5b5617b271084c75e76b18cd40695badb929d7a37` and contains 19,551 bytes.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `d33ab610dcf7ba2af0e162f5b5617b271084c75e76b18cd40695badb929d7a37`.
