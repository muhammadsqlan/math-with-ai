# Conjecture verification for publication review

**Private local record, 26 November 2026.** The strongest candidate for a new result is the nine-vertex perfect-matching criterion. The version below separates the precise Lean statements from their mathematical applications. The archive contains the sources, generators, a reproducible verifier, a build receipt, the written proofs and a dated literature search.

| Result | What Lean checks | What must be credited or remains to establish |
|---|---|---|
| Nine-vertex matching criterion | `NinePoint.lean` proves that every allowed family satisfying the four numerical bounds has a partition into three allowed triples. It proves coverage of all possible link graphs, verifies all 12,346 representatives and proves the pruning argument sound. | I found no prior public proof of this exact lemma. Its use in the wild-number problem builds on @aadrianvv’s reduction. |
| Wild number 9 for arbitrary minimum colorings of K₁₃ and K₁₄ | Lean proves the four-set selection, the row profiles, the aggregate numerical bounds, the nine-point criterion, connectivity from the seven cuts and the even-order lift as individual theorems. | The written argument assembles them for a near-one-factorization. The package contains no Lean theorem quantifying over all minimum proper colorings and concluding that their wild number is 9. This is a hybrid proof with a Lean-verified finite core. |
| Standard cyclic coloring, every order n ≥ 3 | `RoundRobin.lean` proves the existence of a list of legal edges of length at most ⌊4⌈n/2⌉/3⌋ that connects every actual color. This includes the explicit forest, its edge budget, the small-order endpoint and the even lift. The theorem uses ordinary kernel proof terms. | Equality follows on invoking the published general lower bound of Dawkins, Nappo, Tong and Zimbizi. The public project already reported enough finite cyclic instances and a large-order theorem to cover this special case. |
| Repeated odd cycle, all q > 2 | `Circular.lean` proves the integer circular coloring witness and a lower bound against every competing integer coloring, the incidence degree at every vertex, the strict upper-half inequalities and the reduced denominator. The proof works uniformly for every q. | The index formula follows from Gao and Zhu (1996). The graph and coloring are encoded directly in the source. The correspondence between integer circular colorings and the real-circle formulation is the usual mathematical equivalence. |
| Simple graphs, denominator 6, 13 vertices | `SixWindows.lean` rules out every completion for list lengths 65, 71 and 77 from an initial six-edge matching. Both choices of replacement endpoint are explored, even during the first six replacements. | Normalizing the first six edges, deriving the replacement rule, and passing from a density-tight coloring to such a list are mathematical steps in the written argument. This only excludes that construction. |
| Extensions of the fixed 14-point ladder | `LadderCensus.lean` verifies all five rows of the exact finite census. `WitnessCounts.lean` independently reproduces four witness values from predecessor constraints with a different counting recurrence. | The census theorems assert exact output of the specified ideal-based enumeration. Its interpretation as all induced labeled poset extensions, and the interpretation of the width and probability recurrences, are justified in the written argument. Gupta previously published the base ladder’s 254/725. |

## Exact statements for the finite census

| Points | Width | Labeled extensions | Minimum balance | Attaining the minimum |
|---:|---:|---:|---:|---:|
| 15 | 2 | 50 | 254/725 | 2 |
| 15 | 3 | 289 | 1219/3186 | 2 |
| 16 | 2 | 2,702 | 254/725 | 6 |
| 16 | 3 | 98,748 | 10/27 | 4 |
| 16 | 4 | 57,785 | 6713/17533 | 2 |

## Source and trust

The package uses upstream Lean 4.24.0 and its bundled standard library. It has no Mathlib dependency. Each source build uses `-t0`. The receipt records the digest, exit status and axiom output for each source. The circular theorem and cyclic upper bound use only standard logical axioms. The exhaustive matching check, large censuses and finite schedule search use `native_decide`, for which this Lean version reports `Lean.ofReduceBool` and `Lean.trustCompiler`. Calling the latter results “Lean-verified with native computation” accurately describes their trust assumptions. There are no admitted proofs in the delivered sources.

The `Catalogue1.lean` through `Catalogue8.lean` files contain finite comparison data. For every augmentation of a graph, Lean verifies the supplied change of vertex labels, its bijectivity and equality of adjacencies. The proof uses mathematically checked representative coverage; it does not assume that an external classification is complete. The independent original programs used a different graph catalogue and different searches.

## Replay

With Python 3 and the official Lean 4.24.0 executable, run the following from the extracted source directory. The verifier creates a fresh directory containing compiled modules and a JSON receipt. A run takes several minutes.

```sh
python3 -B verify.py --lean /absolute/path/to/lean
```

The generator scripts are optional. The verifier checks the supplied certificate data as part of the proof. `build_catalogue.py` accepts an empty output directory; `make_word_certificate.py` accepts a fresh output filename. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.24.0)

## Manuscripts and priority

Begin with [the nine-vertex note](NINE_POINT_NOTE.md) and [the prior-work report](PRIORITY.md). The earlier [wild-number argument](WILD_PROOF.md) and [full workings](ORIGINAL_RESULTS.md) are included for their mathematical derivations. Their original status and reproduction links refer to the companion [original workings](workings/). The verification and priority findings in this record postdate those drafts.

No public submission was made. A statement of universal first publication is unsupported by the available evidence. AI assistance and earlier human contributions should remain visible in any submitted manuscript.
