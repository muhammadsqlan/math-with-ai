# A rectangle classification for ordinary Young diagrams

These mathematical notes accompany the original research record.

## Mathematics and sources

An ordinary nonempty diagram is left-aligned with weakly decreasing row lengths. A position scores one if it is addable, minus the formal variable q if it is removable, and zero otherwise. One rational starting value and one rational weight for each position must give the correct number of removable boxes on every legal filling.

[Defant, Hopkins, Poznanović and Propp](https://arxiv.org/html/2108.13227v2#S6.SS2) prove the rectangle direction in Theorem 5.11. Their Section 6.2 suggests the converse, with tests through twenty boxes. Lemma 5.6 supplies the regularity needed at q = 0. [Hopkins, Lazar and Linusson](https://arxiv.org/pdf/2106.07418v2#page=25) give the rectangle identity in down-degree notation in Theorem 4.9. [Adenbaum, Daugherty and Mayers](https://arxiv.org/abs/2508.14974) study dimensions for ordinary signed toggleability statistics at q = 1.

For the converse, at any row drop choose the cell above the final cell of the shorter row. In a full diagram, clear the row tail to its right, the column tail below it, or both. The full and double-cut fillings have the same total weighted addable contribution as the two singly cut fillings together, for arbitrary weights. For every other position, the position and its immediate right and lower neighbors meet at most one tail. Its removable indicator cancels in the same comparison. Only the chosen position contributes one to the difference. This contradicts the rule at zero.

Zero is legal because otherwise the greatest pole order among the starting value and the weights is positive. Multiply the identity by q to that order. At zero at least one scaled coefficient survives. The full diagram forces the scaled starting value to vanish. Removing an arbitrary box together with its entire upper filter makes it the sole addable box and forces its scaled weight to vanish, a contradiction. This solves the ordinary classification. The paper’s separate question about shifted diagrams is outside the proof.

All artwork and lesson text were composed for this explainer. The ZIP includes rendered narration and editable timing, and uses no paid or hosted media service.
