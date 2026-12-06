# #1500 independent Lean replay

Target: every locally irregular red/blue edge-coloring of a complete graph on 6–10 vertices needs two doubled edges; two suffice. Copies of a double may differ in color. The original solver-reported Lean sources were not among the restored files.

- MixedDegreeProfiles.lean recreates the degree-profile rejection algorithm and checks 150, 315, 588, 1,008, and 1,620 profiles for the five mixed-color cases. It uses native_decide and reports the compiler-backed axiom alongside standard Lean axioms. It does not prove in Lean that a valid colored multigraph maps to a surviving profile.
- TwoDoubledWitnesses.lean checks five explicit colorings with exactly two doubled edges, reconstructed independently by bounded search. In its edge-multiplicity model every unordered pair has total multiplicity one except (0,1) and (1,2), which have two; red multiplicity is specified and blue is its complement, and each occupied color is checked against the two endpoint degrees.
- The monochromatic lower bound is in Theorem 15 of Grzelec–Madaras–Onderko–Soták, arXiv:2405.13893v2. The written zero-doubling argument and the formal bridge for both kinds of single doubling are not Lean-verified here.

Replay using the existing Lean 4.36 executable:
```sh
lean MixedDegreeProfiles.lean
lean TwoDoubledWitnesses.lean
```

Written bridge for the mixed case: fix the doubled pair (0,1) by relabeling; the two endpoints have literally both colors, so their red degrees are distinct and in 1..n−1 (their blue degree is positive). Each regular pair must have distinct red degrees, since their total degrees are both n−1, so an equal red degree would also give equal blue degree and no allowed color on that edge. Sorting these disjoint vertex groups loses no profiles. After subtracting forced red edges, the residual red degree on a vertex is d(v), and optional edges form H. In any realization of the residual red graph, for a set S the sum d(v) over vertices in S counts inner red edges twice and crossing red edges once. The inner part is bounded by the number of incidences inside S in H, and each v outside S contributes at most min(d(v), number of its H-neighbors in S). The verifier checks this necessary inequality for every S and checks the usual local degree bounds and parity. This bridge is a written proof, not yet formalized.
