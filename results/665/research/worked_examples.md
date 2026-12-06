# Two worked examples and the proof notation

## The seven-vertex draw

A fringe starts at one chosen vertex and contains every descendant. A leaf has no children. A fork in the binary example has two children. A cherry has two leaf children. A left twig has a cherry as its left child and a leaf as its right child.

Three forks and four leaves give exactly five ordered rooted trees. The balanced root has one cherry on each side. In each of the four other trees the root has one leaf and one five-vertex child. Choose which side that child is on, then choose which side *its* cherry is on. All five have probability 1/5 under the uniform draw.

| Host | Cherries X | Left twigs Y | Score Z = X − Y | Z² |
|---|---:|---:|---:|---:|
| Balanced | 2 | 0 | 2 | 4 |
| Left then left | 1 | 1 | 0 | 0 |
| Left then right | 1 | 0 | 1 | 1 |
| Right then left | 1 | 1 | 0 | 0 |
| Right then right | 1 | 0 | 1 | 1 |

The mean of Z is 4/5. The mean of Z² is 6/5. The variance is therefore 6/5 − (4/5)² = 14/25. As another check, the covariance of X and Y in this single draw is 2/5 − (6/5)(2/5) = −2/25.

## Full-binary trees as the size grows

Write n for the size of the host tree. There is one more leaf than fork, so the proportions of leaves and forks each tend to 1/2. Write C for the cherry and W for the left twig. A tree’s probability weight π is the product of one limiting degree frequency per vertex. This gives π(C) = 1/8 and π(W) = 1/32.

For a full-binary target T, write e(T) for its number of edges, ℓ(T) for its number of leaves, and b(T) for its number of forks. In this example the degree correction for targets T and S is

```text
D(T,S) = e(T)e(S) − 2[ℓ(T)ℓ(S) + b(T)b(S)].
```

The factor 2 is the reciprocal of the limiting frequency 1/2 for either degree. The triples (edges, leaves, forks) are (2, 2, 1) for C and (4, 3, 2) for W. Substitution gives D(C,C) = −6, D(C,W) = −8 and D(W,W) = −10. Equations (1.8)–(1.10) of the paper then give the following entries of the limiting covariance matrix, after division of the finite covariances by n. [Covariance formula](https://doi.org/10.1002/rsa.70001)

| Counts | Computation | Limit |
|---|---|---:|
| X, X | 1/8 − 6(1/8)² | 1/32 |
| X, Y | 1/32 − 8(1/8)(1/32) | 0 |
| Y, Y | 1/32 − 10(1/32)² | 11/512 |

The positive term in the X,Y row comes from the one cherry inside W. The negative term comes from fixing the degree counts. If a and b are real weights, the variance of aX + bY divided by n tends to a²/32 + 11b²/512. This is positive as soon as either weight is nonzero. Taking a = 1 and b = −1 gives 27/512.

## Symbols in the proof scenes

- d is a number of children and p(d) is the limiting fraction of vertices with that many children. An allowed degree has p(d) > 0. All trees in the proof use only allowed degrees.
- S is a test shape. M is the largest number of vertices in a target with nonzero weight. Each vertex contributes the weight of its entire fringe, or zero for a nonmatch. Its correction h(d) depends only on its child count. Summing “weight minus correction” over S gives G(S). The exact expression for h is in `proof.md`.
- In the branching case, b is an allowed child count of at least two, L is a fixed tree larger than M, and U is any admissible tree. Attaching U together with b − 1 copies of L isolates G(U) in the root sum.
- In the path case, k is a path’s number of vertices and w is the longest weighted path’s nonzero coefficient. The paths of sizes M − 1 and M have probability weights q and r respectively. The test identity forces 0 = −wq + wr. One extra parent gives r = p(1)q < q, which contradicts that identity.
- “Positive definite” means that every fixed set of real weights with a nonzero entry produces strictly positive limiting variance per host vertex. Every qualifying covariance matrix is therefore nonsingular. When a single leaf is a target, its count is fixed and its variance is exactly zero.
