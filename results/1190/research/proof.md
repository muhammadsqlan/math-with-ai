# The missing face
## Private mathematical note for Chat #1190

This is the source argument for the conditional theorem in the film. It concerns ordinary triple density in a particular balanced link template. The unrestricted tetrahedron Turán density remains open. The final section records the classical contributions used in the proof.

### Statement and sampling convention

Let H be tetrahedron-free. Work with a finite weighted template in its blow-up limit. A type of weight w represents an interval of mass w containing interchangeable vertices. Sample bulk vertices independently by mass. They are distinct almost surely. Equivalently one can take growing finite blow-ups and take the limiting proportions. Refinement of types and measure-preserving reordering inside each cell are allowed in comparing two templates. All edit distances refer to the probability that two triple indicators disagree on the same three bulk vertices.

Set aside three distinct marked vertices P, Q, R forming an edge. They have zero bulk mass. For a pair of ordinary vertices its label is the set of marked vertices whose links contain that pair. Assume the three cells A, B, C have mass 1/3 each. An A vertex completes precisely PQ and QR among the pivot pairs, a B vertex completes QR and RP, and a C vertex completes RP and PQ. In addition, outside an exceptional set of ordinary pairs of total probability at most η, require the following labels.

| Pair | Allowed label or labels |
|---|---|
| AA, BB, CC | {Q}, {R}, {P}, respectively |
| AB | {P,R} for bit 0 or {P,Q} for bit 1 |
| BC | {Q,P} for bit 0 or {Q,R} for bit 1 |
| CA | {R,Q} for bit 0 or {R,P} for bit 1 |

Write p for the bulk edge density and s = 5/9 + 3η − p. For this family s ≥ 0. There is a balanced equality model of density 5/9 with triple edit distance O(s^(1/4) + η) from H after reordering and, if necessary, refining types. For 0 ≤ s ≤ 1 one explicit estimate is 58s^(1/4) + 3η, capped by 1. The constants are not optimized. The conclusion allows a choice among many equality models.

### Candidate triples

Replace each exceptional label by an allowed label for its cell pair. Write F_i for the resulting zero-one matrix from cell i to i+1, with indices modulo three in the order A, B, C. Each cell is coordinatized by the unit interval with conditional uniform probability. J contains a triple exactly when its three repaired labels have empty intersection. A common actual pivot on the three pairs would give a tetrahedron if the bulk triple were in H. Therefore H outside J has mass at most 3η by the union bound. On good pairs this rule is only a necessary condition for an actual edge.

No one-cell triple passes. With two vertices in i and one in i+1 a triple passes unless both cross bits are 1. With one vertex in i and two in i+1 it passes unless both cross bits are 0. With three different cells it passes exactly when all three cyclic bits agree. These rules follow by direct label intersection.

Let f_i(x) be the outgoing flip fraction (row sum of F_i), and let g_i(x) be the incoming flip fraction (column sum of F_(i−1)). Each integral below uses conditional mass one in the indicated cell. Put m_i = ∫f_i. Each specified doubleton type has probability 1/9. Summing their contributions to p_J gives
    (1/9) Σ_i [1 − ∫g_(i+1)^2 + 2m_i − ∫f_i²].
The rainbow type has probability 2/9. For three bits x,y,z the indicator that they all agree is
    1 − x − y − z + xy + yz + zx.
Conditioning on each shared vertex gives the rainbow contribution
    (2/9) [1 − Σ_i m_i + Σ_i ∫f_i g_i].
After cancellation,
    p_J = 5/9 − (1/9) Σ_i ∫(f_i − g_i)².
This is the balanced orientation calculation in complement convention, as in Razborov's setup. We gave the elementary count so the note can be read on its own.

### The missing-face charge

Let a_i be the probability of an alternating two-by-two submatrix in F_i from two independent rows and two independent columns. Either diagonal of ones counts. On an alternating sample both column faces and both row faces belong to J. All four cannot belong to H. Thus the sample contains at least one face in J outside H, including when some of its original labels were defective.

Let u_i, v_i be the probabilities of a missing candidate, conditioned on doubleton types (i,i,i+1) and (i,i+1,i+1). Before conditioning on alternation the expected number of missing candidate faces on the four-point sample is 2u_i+2v_i. Consequently a_i ≤ 2u_i+2v_i. Since the two corresponding triple types each occur with probability 1/9, summing gives
    P(J outside H) ≥ (1/18) Σ_i a_i.
Together with the orientation count and the exceptional-pair bound this yields
    (1/9) Σ_i ∫(f_i−g_i)² + (1/18) Σ_i a_i ≤ s.                  (1)
Also P(H Δ J) ≤ s+3η by p_J ≤ 5/9 and P(H outside J) ≤ 3η.

In the worked example all three matrices have two half-sized diagonal blocks of ones. Every row and column has flip rate 1/2. A checkerboard needs the two rows in different halves and the two columns in different halves, independently. Each a_i is 1/4. At η=0 equation (1) thus gives p ≤ 5/9−3/(4·18) = 37/72. This upper bound applies to the worked example.

### From few checkerboards to a common symmetric staircase

1. Order each interval i by decreasing f_i, resolving ties arbitrarily. The order is shared by the two grids touching that cell. For two random columns y,z of F_i let A be the fraction of rows with pattern (1,0) and B the fraction with (0,1). Then a_i = 2 E[AB]. For a pair ordered y<z the fraction B counts the row inversions between them. Since f_(i+1)(y) ≥ f_(i+1)(z) and B−A = g_(i+1)(z)−g_(i+1)(y), we have
       B ≤ min(A,B) + |f−g|(y) + |f−g|(z)
   with f,g in cell i+1. Use min(A,B) ≤ √(AB), integrate over y<z in the full unit square, and apply Cauchy–Schwarz. The inversion mass I_i obeys
       I_i ≤ √(a_i/2) + 2 ||f_(i+1)−g_(i+1)||_1 ≤ 9√s.
   This is the first square root. The constant allows the use of the entire square for an upper bound.

2. For a row x, the target interval of ones is [0,f_i(x)). Let e(x) be the mass of holes inside it. The same mass of ones lies beyond the interval. Every hole precedes every stray one, so ∫e(x)^2 dx ≤ I_i. Filling holes and clearing strays changes 2∫e ≤ 2√I_i ≤ 6s^(1/4) of grid i. Denote the resulting shape by D_i. It is a down-set because the row lengths decrease. This supplies the second square root.

3. Let c_i be the column-length function of D_i and let T denote transposition. Integration in columns shows ||c_i−g_(i+1)||_1 ≤ 6s^(1/4). Both D_i^T and D_(i+1) are left-filled. Their symmetric difference by area is exactly the L1 distance of their row lengths. It follows that
       |D_i^T Δ D_(i+1)| ≤ k,       k = 6s^(1/4)+3√s.
   This comparison works because the chosen order in a cell is common to both adjacent grids.

4. Follow three successive comparisons around the odd cycle. Transposition preserves area, so |D_0 Δ D_0^T| ≤ 3k. Let D = D_0 ∩ D_0^T. It is an exactly symmetric down-set. Its area difference from D_0 and from D_0^T is at most 3k/2 apiece. Using one comparison for either neighbor gives |F_i Δ D| ≤ 6s^(1/4)+5k/2 in every grid. For 0 ≤ s ≤ 1 this is at most 28.5s^(1/4).

5. Replace all three flip matrices by D. For a random pair, the probability of hitting a changed entry is (2/9)Σ_i |F_i Δ D|. A triple has three pairs. Thus the candidate triples differ on at most (2/3)Σ_i |F_i Δ D| ≤ 57s^(1/4). Adding P(H Δ J) ≤ s+3η gives the claimed estimate. In particular it is the fraction of bulk triples that may need adding or removing.

### Why the target is an equality model

In the common symmetric down-set each vertex has equal incoming and outgoing rates. The counting identity gives density 5/9. No alternating rectangle can occur in a down-set, since its rows are nested.

A four-set with at least three vertices in one cell lacks a one-cell face. A two-and-two split gives all four faces only on an alternating rectangle: each column must contain a zero and each row must contain a one, forcing exactly two ones in distinct rows and columns. For the remaining two-one-one split, take A,A,B,C. If both rainbow faces pass, all four cross bits touching an A vertex equal the common BC bit. The AAB face then needs bit 0 and the AAC face bit 1. Hence a face is missing. By rotation this covers every four-set of bulk vertices. The stated true pivot labels (with no exceptions in the target) also exclude tetrahedra involving marked vertices: on a two-pivot four-set a shared pivot pair cannot occur together in the allowed label, and on a three-pivot four-set each outside vertex completes only two pivot pairs.

The empty shape gives the cyclic construction of Turán. Taking the same half-by-half upper-left block in each grid gives a Brown example, obtainable with two scalar levels and a flip only for low–low pairs. The broader threshold family is described by Kostochka and by Fon-der-Flaass, and set out in the orientation language by Razborov. The common symmetric staircase test here allows distance to any suitable equality model. There is no argument that an arbitrary near-maximizer of ordinary tetrahedron-free density must admit the marked triple, balanced partition and pair labels assumed above.

### Attribution

The conditional estimate is the private, AI-generated result from the third attempt in Chat #1190. The orientation formula and equality constructions predate it. See references.txt for primary papers. This source package does not establish worldwide priority or independent peer review.
