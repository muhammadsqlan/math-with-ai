Mathematics and sources for Open Math 797

An ellipse has positive semiaxes a ≥ b. For distinct boundary points A, B, C, D encountered in cyclic order, XY denotes the Euclidean distance between points X and Y. Write R = (AB·CD + AD·BC)/(AC·BD). The sharp constant, the largest possible R, is (a²+b²)/(2ab). Choose the four axis endpoints. Every side then has length √(a²+b²), and the diagonals have lengths 2a and 2b. For a = 2 and b = 1 the ratio is 10/8 = 5/4. If a = b, Ptolemy's circle theorem gives R = 1 for every choice.

Why the reciprocal construction measures the ratio
Choose units and send each point X other than A to X′ on ray AX with AX′ = 1/AX. For points X,Y among B,C,D the triangles AX′Y′ and AYX are similar by the included angle and the proportional sides AX′/AY = AY′/AX = 1/(AX·AY). Thus X′Y′ = XY/(AX·AY). Substitute in (B′C′+C′D′)/B′D′, and clear the common distance factors to recover R. Four distinct points on the strictly convex ellipse make a strictly convex original quadrilateral. The transformed points can be collinear when the original four are concyclic.

Let S be the smaller of the two sums of opposite interior angles. At C′ the angles B′C′A and AC′D′ equal the original angles ABC and ADC by those similarities. B′ and D′ lie on opposite sides of line AC′, so the two ways to go around from ray C′B′ to ray C′D′ have measures ∠B+∠D and 360°−(∠B+∠D) = ∠A+∠C. Consequently ∠B′C′D′ = S. The forward directions B′→C′ and C′→D′ make angle 180°−S. Project both forward steps onto their common angle bisector. Each projects a fraction cos((180°−S)/2) = sin(S/2) of its length. The straight distance is at least the total projection. This proves R ≤ 1/sin(S/2), including the straight path S = 180°.

A horizontal and vertical stretch of the unit circle by factors a,b produces the ellipse. Let k = b/a < 1. Corresponding source-circle angles for our chosen opposite pair are θ and 180°−θ by the inscribed-angle theorem. Here θ is strictly between 0° and 180°.

For two equally long source rays enclosing angle φ, write their vectors as m+n and m−n. Here m is the vector from their common vertex to the midpoint of the segment between their tips, n is the vector from that midpoint to one tip, and m,n are perpendicular. After stretching, use M,N for their images. The new ray vectors are M+N and M−N. Their dot product is |M|²−|N|² by expanding. Their unsigned determinant is twice the triangle area. It equals ab times its original value, independent of which way the two input rays point. The ratio of the dot product to this fixed determinant is the cotangent of the image angle. Cotangent decreases on (0°,180°). Thus the smallest image angle occurs when the dot product is largest. The inequalities |M| ≤ a|m| and |N| ≥ b|n| follow by squaring horizontal and vertical components. They become simultaneous equalities when m is horizontal. In that orientation tan(image half-angle) = k tan(φ/2).

Set t = tan(θ/2)>0. The other source half-angle has tangent 1/t. Consequently S/2 ≥ arctan(kt)+arctan(k/t). Their arguments are positive and have product k² < 1, so their arctangents sum to less than 90°. The tangent of the sum is k(t+1/t)/(1−k²), minimized at t = 1 because t+1/t−2 = (t−1)²/t ≥ 0. The sum is therefore at least 2 arctan(k). Since S/2 ≤ 90°, sin(S/2) ≥ sin(2 arctan k) = 2k/(1+k²). Combine this with the projection inequality to get R ≤ (1+k²)/(2k) = (a²+b²)/(2ab). Attainment at the tips completes the proof.

Earlier work and scope
• Eero Harmaala, Ptolemaioksen lauseen yleistyksestä tasokäyrien tasaisuuden luonnehtimiseksi (2012 thesis), §3.5, Theorem 3.28 and the remark following Corollary 3.31. Harmaala identified the four tips as the proposed maximizing configuration.
  https://www.utupub.fi/bitstreams/cc104b6c-16a1-4ab3-b7bc-e84665c49ded/download#page=38
• Eero Harmaala and Riku Klén, Ptolemy constant and uniformity (2016 preprint, 2021 journal article), Proposition 4.1 and Theorem 4.11. The first bounds a quadrilateral in terms of opposite angles. The second gives bounds for an ellipse, including the four-tip lower bound.
  https://arxiv.org/pdf/1604.05367#page=12
• Steven Finch, Ptolemy Constants as Described by Eccentricity (2016), pp. 1–2, analyzed local behavior at the tips, and p. 3 asks about other curves including the Reuleaux triangle.
  https://arxiv.org/abs/1608.04299
• Minghua Lin and Gord Sinnamon, The Generalized Wielandt Inequality in Inner Product Spaces (2012), Theorem 2.4, provides the sharp one-angle distortion estimate.
  https://arxiv.org/html/1201.6294v1#S2

This film presents the reviewed global ellipse upper bound. The scope is ellipses. Finch's Reuleaux-triangle question remains outside the argument. The historical references establish a conjecture and partial results and do not establish worldwide priority.
