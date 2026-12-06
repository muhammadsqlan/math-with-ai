# Six axis-aligned boxes: full Lean proof of the sharp 7/8 value

The unit cube is covered by six closed, positive-volume, axis-aligned boxes with pairwise disjoint interiors. For a box, sum the areas of its faces strictly inside the ambient cube (faces on the boundary are not counted). The least possible largest such sum among the six boxes is **7/8**. This holds both without a volume cap and when every box must have volume at most 1/2.

`FullSharpness.lean` completes the independent replay. Its top-level theorems are:

- `Audit1087.normalization_proved`: the remaining geometric endpoint classification.
- `Audit1087.six_box_lower_bound`: every partition has a box with at least 7/8.
- `Audit1087.six_box_sharp`: 7/8 is the least feasible maximum.
- `Audit1087.six_box_balanced_sharp`: the same sharp minimum with the 1/2 volume cap.

The first file, `SixBoxes1087.lean`, is the prior portable artifact, independently replayed and unmodified (SHA-256 19379bd22d870f35a0e137e14c5d3dd7f14690762bbdf586036e9f633caaf6d3). It checks the cube partition model, volumes, geometric two-edge census, the three canonical-layout estimates and the attaining construction. The new files link arbitrary partitions to those layouts: geometric corner membership; the finite edge code and symmetry checks; transport of ownership through true cube symmetries; the bijective relabeling of the six pieces; and coordinate endpoint identities from geometric edge splits. The 84 ordered disjoint edge pairs were checked with pure Lean `decide`.

The axiom audit shows only standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The sources contain no custom axioms, admitted lemmas or native-compiler proof assumptions.

## Replay

The proof was checked with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From this folder with elan and Lake installed:

```sh
lake update
lake exe cache get
lake env bash replay.sh
```

`replay.sh` compiles the dependencies in order, then prints the final axiom checks. In an existing matching installation, set `LEAN_PATH` to the installed mathlib and package .olean directories and run `bash replay.sh`.

## Scope and attribution

The attaining partition was published by Castejón and Ostrovskii in §3.2 of their grid-congestion paper (https://doi.org/10.7151/dmgt.1461). The potentially new part is the sharp lower bound for six single boxes. Lean verifies correctness, not publication priority. This proof does not formalize the separate classification of all equality cases. Law and Ostrovskii's lower construction uses six general rectilinear bodies, which can be stepped rather than single boxes and are outside this theorem (https://facpub.stjohns.edu/ostrovsm/Products.pdf#page=2).
