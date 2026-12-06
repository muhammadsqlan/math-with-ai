# Avalanche homology on a directed path

These mathematical notes accompany the original research record.

## Mathematical notes

The path has at least two sites before an absorbing sink. At each tick, every occupied site forwards one grain. With a binary starting configuration this moves the occupied sites one step right and discards grains that reach the sink. Each recorded firing set contributes the filled simplex on its sites. Their union is the avalanche complex.

Let d be a nonnegative homological degree and n the number of non-sink sites. A nonzero reduced homology class in degree d needs at least d + 2 snapshots of size at least d + 1. Indeed, smaller simplices contribute no d-dimensional faces or faces one dimension higher. Removing them preserves the cycles and their possible fillings in degree d. Every nonempty intersection of retained simplices is a simplex, so the nerve lemma applies. A nerve with at most d + 1 vertices either lacks a d-face or is itself a filled d-simplex. Its reduced homology in degree d vanishes in both cases.

After t moves the first t sites are empty. For 0 ≤ d < n there are at most n − d time steps large enough. For d ≥ n there are no d-faces. Consequently any nonzero degree d satisfies d + 2 ≤ n − d, or d ≤ ⌊n/2⌋ − 1. This argument works for every abelian coefficient group.

For sharpness, put m = ⌊n/2⌋, and put a grain at every site except m + 1. In the block from m through 2m, the first m + 1 snapshots each miss a different site. Tick m has no occupied sites outside the block. Thus the total intersection is empty and omitting any one snapshot leaves its missing site common to all the others. Every later snapshot lies inside tick m for n even or tick zero for n odd, so those later snapshots add no faces to the original complex. The nerve of the first m + 1 snapshots is the boundary of an m-simplex. Its reduced integral homology in degree m − 1 is nonzero. The four-site loop and six-site hollow tetrahedron in the film illustrate the two smallest positive homological degrees.

## Sources and scope

Henri Riihimäki and Jason P. Smith introduced the avalanche complex, applied the nerve lemma, exhibited the sharp family, and proposed the universal path bound. The pruning and counting argument proves their bound for all binary starts. The v2 PDF numbers the construction Proposition 3.9 and the question Conjecture 3.10. The HTML uses Proposition 3.15 and Conjecture 3.17. [Riihimäki and Smith, §3.1](https://arxiv.org/html/2606.26786v2#S3.SS1) · [v2 PDF](https://arxiv.org/pdf/2606.26786v2)

The paper also asks about stability as the starting configuration changes, including the choice of an input metric that can control changes in the persistence diagram. The closing bars are schematic lifetimes for illustrating that question. [Riihimäki and Smith, §4](https://arxiv.org/html/2606.26786v2#S4)

The narration was made offline using the Piper Lessac English voice. [Piper](https://github.com/OHF-Voice/piper1-gpl) · [Lessac medium voice model card](https://huggingface.co/rhasspy/piper-voices/blob/main/en/en_US/lessac/medium/MODEL_CARD)
