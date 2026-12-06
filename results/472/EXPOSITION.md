# An obstruction to sorting chips on a tree

These mathematical notes accompany the original research record.

## Mathematical evidence

source/moves.json lists the exact sorted chip triples, in order, from source/Ballot31.lean. The pipeline checks that all three chips at every firing share a vertex, then sends the smallest left, median to the parent (or root loop) and largest right. The 72-step replay ends with one chip at each of vertices 1 through 31. build/timeline.json records every chip position after each firing. The Lean file uses only Init and was checked with Lean 4.36.0. With that release installed, run `lean source/Ballot31.lean`.

Primary sources: R. Inagaki, T. Khovanova and A. Luo, “On Chip-Firing on Undirected Binary Trees”, §3.3, Conjecture 3.16, https://doi.org/10.1007/s00026-025-00779-6 . R. Inagaki and A. Lin, “Labeled Chip-Firing on Undirected k-ary Trees”, §5.1, Conjecture 5.1, https://arxiv.org/abs/2509.17358 . G. Musiker and S. Nguyen, “Labeled Chip-firing on Binary Trees with 2^n−1 Chips”, https://arxiv.org/abs/2206.02007 .

The artwork is generated from geometric primitives. The soundtrack uses local synthetic English narration. No external media are required for playback.
