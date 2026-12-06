# Exact broadcast densities on the square–octagon tiling, verified in Lean

**(3,2): 1/6.** Every strength-three broadcast supplying required reception two at every vertex has density at least 1/6 when its density limit exists. A three-residue periodic placement attains 1/6. The finite lower estimate also applies without periodicity or a density limit. Its finite error is at most 1/n on the centered 2n by 2n octagon patches.

**Companion (2,2): 1/2.** This is separate from the registered (3,2) result. A strength-two broadcast with required reception two must place at least two towers in each small square. Placing towers at the two opposite north and south ports in every small square attains 1/2.

## Exact formal statement

`FullDensity.lean` proves `Broadcast1485.exact_density_3_2 : IsLeast feasibleDensity3 (1/6)` and `Broadcast1485.exact_density_2_2 : IsLeast feasibleDensity2 (1/2)`. There are no missing theorem premises, placeholders, custom axioms, compiled `native_decide` claims, or external proof oracles. The axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.

The graph has a square at each (x,y) in the integer grid, with four cyclic ports N,E,S,W. There are two cyclic edges at each port and one connector in that port's direction to the opposite port of the adjacent small square. The file defines reception from actual graph radius-one/radius-two neighborhoods, not just from the final mark inequalities. `PatchIdentification.lean` checks the explicit eight-vertex octagon cycle and vertex set; the `octagonPatch n` consists of the 2n by 2n octagons indexed by [−n,n−1] in each coordinate, centered on the (0,0) small square. The density sequence counts all vertices of this union (including its partial boundary squares). The formalization uses lower and upper patch inclusions instead of needing the exact patch vertex-count formula, and checks the actual real epsilon-limit.

The model follows Cervantes and Harris, *Broadcast domination numbers and densities of the truncated square tiling graph*, Definitions 2.1 and 4.2 (https://link.springer.com/article/10.1007/s40687-026-00623-0). Their Theorems 4.6 and 4.4 give earlier upper bounds of 1/6 and 1/2, respectively. The lower bounds are the contributions under audit. No claim is made here about priority or other broadcast parameters.

## Replay

Checked using Lean 4.19.0 with mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With elan and Lake installed:

```sh
lake update
lake exe cache get
lake env bash replay.sh
```

Alternatively use an already-built checkout at the same pin, set `LEAN_PATH` to its Mathlib and dependency .olean locations, and run `bash replay.sh`. The archive includes the proof sources and the successful module logs.
