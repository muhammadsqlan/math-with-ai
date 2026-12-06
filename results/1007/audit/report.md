# Independent verification of the six mark ruler bound

Every admissible family of six-mark integer rulers of scope at most U misses a fraction of at least 0.0215525466526686646985… of the distances from 1 through U. This holds for every positive integer U, including scopes that admit only the empty family.

```math
\frac{U-15b}{U}\ \geq\ c_6+\varepsilon_*\ >\ c_6+\frac{1}{100000},\qquad \varepsilon_*=\frac54\left(c_6-\frac{2}{x_0}\sin\frac{x_0c_6}{2}\right).
```

The baseline is 0.0215420352640270717603…. Adding the advertised rational increment gives 0.0215520352640270717603…. The larger value above uses the analytic increment 0.0000105113886415929381561….

# Proof and formal verification

Each ruler contributes fifteen distinct distances. In the one-frequency Fourier identity, the missing distances have distinct indices. Their cosines are minimized by choosing consecutive indices nearest π. The exact sum over a block gives the improvement. The finite correction in the proof has positive sign for every nonempty family.

Lean 4.19.0 and mathlib checked the registered theorem, the stronger analytic inequality, and existence and uniqueness of the defining root. The kernel reports only `propext`, `Classical.choice` and `Quot.sound`. A separate Lean 4.36.0 run checked the five comparisons in the original arithmetic certificate. Exact rational intervals verify the printed decimals.

# Prior work

Rødseth’s 2008 preprint already states a stronger modulus bound for separated unit-circle points. Its equation (4) gives the missing-distance cosine estimate directly. Ma and Yi give the baseline for the same rulers. Shearer’s six-mark scope inequality gives the smaller asymptotic leave 1/91. Ho’s graceful clique formulation recovers Ma and Yi’s constant for six marks. I found no earlier explicit statement of the strengthened packing theorem in the sources checked through 1 December 2026. Priority for this application remains provisional. [Rødseth, equation (4)](https://arxiv.org/pdf/0812.4653#page=4) · [Ma and Yi, Section 3](https://arxiv.org/html/2608.13739v1#S3) · [Shearer, Remark 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r31/pdf#page=3) · [Ho, printed page 21](https://hexagonmath.org/pdf/2610.00316v2#page=21).

The audit also checks Orden’s five-mark constructions and Notik’s single-ruler result through ten marks. [Orden, updated 29 November 2026, with Zenodo versions](https://cyborgmathematics.com/writing/difference-triangle-sets-from-zero) · [Notik, revised 24 November 2026](https://arxiv.org/abs/2611.22656).

# Portable source and evidence

The Python block recovers a 19,081-byte ZIP with both Lean sources, the complete written audit, the exact decimal checker, replay instructions, checksums and verification logs. Copy and run it in the directory where you want the file. It verifies the bytes and creates the ZIP with owner-only permissions.

Archive SHA-256 `aaa9e92533984e45f3e980a3fb51dacf782c74e41768b6b8b59c4c829c1f820f`.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `aaa9e92533984e45f3e980a3fb51dacf782c74e41768b6b8b59c4c829c1f820f`.
