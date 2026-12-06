# Least periods of connected subtraction on an attached path

For connected subtraction with allowed sizes 1, 4 and 5, attaching a path to the middle of the nine-vertex path doubles the least eventual Grundy period. Both sequences repeat from index zero.

| Position | Repeating block | Least eventual period |
|---|---|---:|
| Path on k vertices | `01012323` | 8 |
| Nine-vertex path with k new vertices attached at its middle | `1012023013123204` | 16 |

The Lean proof starts from arbitrary vertex subsets and tests connectivity on both sides of each deletion. It proves the complete move classification, identifies the attachment vertex, and derives the Grundy values and all eventual periods. An independent Python graph search checked 49 paths and 1,225 stars through k = 48.

The result answers Dailly’s Open Question 5.2 under the usual least-period convention. The thesis summary and journal article give the original formulations. [Thesis question](https://daillya.github.io/Summary.pdf#page=49) · [Journal question](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=32)

# Proof archive

The 14,472-byte archive contains the exact Lean source, both verification scripts, the audit report and check logs. The command verifies its SHA-256 hash and saves it as `connected-subtraction-386.tar.xz` in the current directory.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `811a80a9ae495f79a9db344300114a6f663868f8b6b2ea50803ad179aa6f5380`.
