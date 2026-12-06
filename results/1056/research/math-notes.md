# Mathematical notes for the film

## The statement

Fix matching, rooted, full binary gene and species trees with the same named tips. For each internal fork, record a nonnegative integer on the branch just above it, including the stem above the root. For every subtree with k tips, the sum of its labels is at most k − 1. With n tips the total for a complete history is n − 1. Two assignments on different named branches count separately, even if the underlying drawing is symmetric.

Write H(T) for the number of complete histories. Start with a perfect tree on M tips, where M is the largest power of two at most n. Expand its first n − M tips from one end, replacing each selected tip with two tips. The reviewed theorem says that H(T) reaches its minimum exactly on this tree and its left–right flips. It includes n = 1, with one empty history.

## The four-tip examples

The table gives each assignment once, in the order (A,B,R), with R at the root. On the tree with two pairs, 0 ≤ A,B ≤ 1, and R = 3 − A − B. The four possibilities are (0,0,3), (0,1,2), (1,0,2), (1,1,1).

On the leaning tree, A is the label above the lowest pair and B is the label on the three-tip branch. Here 0 ≤ A ≤ 1 and 0 ≤ B ≤ 2 − A. For A = 0 the possibilities are (0,0,3), (0,1,2), (0,2,1). For A = 1 they are (1,0,2), (1,1,1).

## Whole branches

A deficit r means that the labels in the subtree use n − 1 − r mergers. Let g_T(r) count the assignments with that deficit. A parent with child deficits i and j has label 1 + i + j − r. The label is nonnegative exactly when r ≤ 1 + i + j. Thus g_parent(r) is the sum of g_left(i) g_right(j) over the permitted pairs. Set W(T) to the sum of the entries of its profile. Setting the parent deficit to zero gives H(parent) = W(left) W(right).

Place two oriented branches X and Y on the same template. Make U from the union of their fork positions and I from the intersection. For fixed s and every nonnegative decreasing weight w (allowing equality), the written branch comparison is

    sum_i g_U(i) g_I(s−i) w(i) ≤ sum_i g_X(i) g_Y(s−i) w(i).

Keep the combined deficit at every address fixed. At any address the two child multiplicity distributions combine with an integer interval of allowed vertex labels. Convolving two integer intervals gives nested layers, each containing consecutive integers. The audit pairs the layers through convolution and clipping. Every aligned layer has an old partner that starts no further right and has at least as many points. Matching points from the left gives the required inequality for each fixed group, so the groups can be added. For siblings use constant weight. For a completed root of shape (X,(B,Y)), if the deficit of B is j, the middle fork allows s + j + 2 − i choices. This decreases with the shallow deficit i, so U belongs in the shallow position.

The six-tip drawing is a worked instance of strictness. The lower forks of the two opposite three-tip trees have combined deficit one at each address. With total two at the tops, the old capacities are (2,2) and the split options are (0,2), (1,1), (2,0). The union/intersection capacities become (3,1), leaving (1,1), (2,0). This exhibits one group of assignments. In the general exclusive-fork case the two paths have total length K. The audit's fixed path deficits give capacities (K,K) before alignment and (K+1,K−1) afterward. The number of allowed splits of K goes from K+1 to K.

The written induction first fixes both smaller child shapes. It trades a larger grandchild for a smaller opposite child until the smaller root side can no longer grow this way. On the two remaining depth ranges, placing the last row expansions at opposite ends and sorting either siblings or branches one level apart delivers the canonical power-of-two side. A noncanonical split has a strict nested trade or a strict exclusive-fork comparison. At a canonical split, strict improvement in a child propagates to the parent because the other profile sum is positive. The full deficit profile obeys a weak inequality for every r. Uniqueness concerns the complete history count H(T).

## Evidence

The included 19,551-byte audit archive is the byte-verified existing project package. The production replay log belongs to that archive. The separate later shortlist entry records the stronger through-16 uniqueness verification. Sources.txt and the transcript distinguish these records. No all-size machine verification or historical priority claim is made in the film.
