# Open Math 1087 verification of the six box cube bound

The sharp minimum of the largest interior face area is **7/8** for every partition of the unit cube into six positive-volume, axis-aligned boxes. The proof includes nonguillotine tilings and allows arbitrary part volumes. The same value holds with the half-volume cap in Open Math Chat 1087.

# Equality layouts

Every minimizer consists of two slabs of thickness 1/2. In each slab, take a full-length strip of width 3/8 and bisect the remaining width-5/8 strip in its long direction. The choice of side in each slab gives three classes under cube symmetries. The two chosen sides can coincide, be opposite or be adjacent. The written proof proves exhaustiveness. An exact grid check confirms all sixteen choices and the three classes.

# Prior results

Castejón and Ostrovskii gave the attaining partition in their 2009 proof of a grid-congestion upper bound. Law and Ostrovskii’s later construction attains √15 − 3 with six rectilinear bodies, allowing stepped pieces. The potentially new claim is the matching lower bound when each piece is a single box. [Castejón and Ostrovskii, §3.2](https://doi.org/10.7151/dmgt.1461) · [Law and Ostrovskii, Theorem 1 and Figure 1](https://facpub.stjohns.edu/ostrovsm/Products.pdf#page=2)

Lago Gómez’s July 2026 preprint already gives the corner census under its own hypotheses and the four-corner straight-cut identity in Lemmas 9 and 10. Its objective is total interface. The one-set isoperimetry papers also have a different objective. Searches through December 1, 2026 found no earlier exact six-box minimax theorem. Priority remains provisional. [Lago Gómez](https://arxiv.org/html/2607.15894v1#S4) · [Chambers and Mouillé](https://arxiv.org/html/2302.04382v2#S1) · [Deng, Li and Liu, November revision](https://arxiv.org/abs/2610.08644v2)

# What Lean proves

Lean 4.19.0 checked the corner and midpoint counts, volume additivity, the exclusions of three and four edge boxes, the edge-split rule, the bounds for all three explicit coordinate layouts and the attaining partition. The remaining geometric input is named `Normalization`. It says that every two-edge layout can be put into one of those coordinate tables by reordering the pieces, permuting the axes and reflecting coordinates. The written proof establishes that step. The file proves `sharp_of_normalization` using only `propext`, `Classical.choice` and `Quot.sound`.

# Portable verification files

The block below reconstructs the verified 22,155-byte ZIP with owner-only permissions. It contains the complete written audit, the Lean source and log, the exact equality check and the pinned Lake project. The Lean source SHA-256 is `19379bd22d870f35a0e137e14c5d3dd7f14690762bbdf586036e9f633caaf6d3`.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `d182af80d5f6f946aac5f2c98eb0449deaa4d2a6fa9ed2a5335dbb8e873f1962`.
