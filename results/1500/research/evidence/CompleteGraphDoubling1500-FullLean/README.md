# Complete graphs K6 through K10: exactly two doubled edges (#1500)

The theorem `Doubled1500.exactTwo` states that for each n = 6, 7, 8, 9, 10:
* An ordinary complete graph with exactly two designated distinct pairs doubled admits a locally irregular red/blue edge-coloring.
* No such coloring exists with zero doubled pairs.
* No such coloring exists with exactly one doubled pair. The model permits the parallel copies to have different colors.

Graph.lean uses literal natural-number edge multiplicities, symmetric in the endpoints with no loops. A color is locally irregular if every edge of that color joins vertices of different degrees in that color. Degrees count multiplicity. Its relabeling proof preserves the graph and color properties and sorts the red degrees separately among the special endpoints and all other vertices (or globally if no pair is doubled). Its proof that the degrees in each group are distinct uses completeness and equal total degrees within the group; no unproven symmetry-breaking assumption remains.

SAT6.lean through SAT10.lean prove that each of 15 explicit finite bitvector encodings (five sizes, each with zero, monochromatic-one, and mixed-one) is unsatisfiable. The BV automation checks CaDiCaL's LRAT certificates. The checker is evaluated with compiled reduction, so the lower proof transitively depends on Lean.ofReduceBool (as well as ordinary Lean axioms). This is not a pure-kernel replay and does not assume the external solver's answer alone. Bridge6.lean through Bridge10.lean formally prove that a valid normalized graph would satisfy the corresponding bitvector formula; in particular, degrees are less than 16 so the conversion into four bits preserves equality, inequality, and ordering. Blue degrees are justified by total degree minus red degree. Flipping colors handles an all-blue double.

Upper.lean proves the five explicit witnesses from TwoDoubledWitnesses.lean in the same graph model, using ordinary kernel `decide`. It does not rely on the SAT certificates.

The original solver's reported Lean artifact was not recovered. The old profile algorithm, preserved in MixedDegreeProfiles.lean, Previous-profile-audit.md, and verify1500_clique_doubling.py, was an independent partial check; its graph-to-profile bridge is not used by this final theorem.

Theorem 15 of [Grzelec, Madaras, Onderko and Soták, On a new problem about the local irregularity of graphs](https://arxiv.org/html/2405.13893v2) gives the same numerical bound for these five orders in the restricted `D_lir` model (parallel copies share a color). Their separately stated Problem 27 introduces `D′_lir`, allowing parallel copies to have different colors, and §5 identifies exactly K6–K10 as the open cases for complete graphs in this model. The result here covers those five cases. This package makes no historical priority claim and does not reprove the values at other orders.

Run `./check.sh` with Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b ready. You can override LEAN_SETUP with the directory containing lean-4.19.0-linux and mathlib4. The script builds from source and prints theorem-level axiom dependencies. The generated Lean inputs are included; no Python generation is required. The optional generators and independent profile checker use only Python's standard library.
