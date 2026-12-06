# Two Squares Apart
Open Math 932. Game coordinates are (x,y,z), with y denoting available height cuts. For the eight linear families, coordinates are (k,x,z) and y is fixed at 2. A normal-play loss is a loss for the player whose turn it is under perfect play.

For any even k≥2, let h=k/2 and L=k+(h mod 2). For x+z≥2k, put a=min(x,z) and b=max(x,z). The position (x,2,z) loses if and only if b=a+2 and a=L+4j+r for a nonnegative integer j and r in {0,1}.

In ordered (k,x,z) coordinates, take each of the following eight bases and add i(4,4,4)+j(0,4,4) for arbitrary nonnegative integers i,j:
(2,3,5)  (2,5,3)
(2,4,6)  (2,6,4)
(4,4,6)  (4,6,4)
(4,5,7)  (4,7,5).

Legal sides are nonnegative. A height cut lowers y to any smaller nonnegative v. A side cut shortens x or z and sets y′=min(y, floor((x′+z′)/k)). The other side stays fixed. Every move lowers x+y+z. The full mathematical argument is in reviewed-proof.md and Chocolate932.lean. Running Lean 4.36.0 with its standard library checks Chocolate.semilinear932; the source SHA-256 is 8558ca3be00cfae4d72bd48357eaaf0eb904f4c4ae630e2172a9fbfaf7773bc5.

Game and prior examples
• R. Miyadera, S. Nakamura and H. Manabe, Previous Player’s Positions of Impartial Three-Dimensional Chocolate-Bar Games, Thai Journal of Mathematics 21 (2023), 717–732. Definition 1.10 (p. 721) gives the moves. Theorem 2.11 (p. 731) concerns k≡3 mod 4, and §3 considers bounded sides for even k. https://thaijmath.com/index.php/thaijmath/article/download/1540/1503/1766
• R. Miyadera, S. Nakamura and M. Fukui, Impartial Triangular Chocolate Bar Games, §8.4, Example 8.7. The finite computation for k=2 lists (3,2,5) and (4,2,6). https://arxiv.org/html/1711.04954v1#S8.SS4
• R. Miyadera, T. Inoue, W. Ogasa and S. Nakamura, Chocolate Games that are Variants of a Game of Nim (2012), IPSJ Journal 53(6), 1582–1591. https://ipsj.ixsq.nii.ac.jp/records/82599
• R. Miyadera, H. Manabe, Y. Tokuni and A. Singh, Previous Player’s Positions in Impartial Three-Dimensional Chocolate-Bar Games with Constrained Chocolate Size. https://doi.org/10.1007/978-3-032-00281-5_20

Scope: the classification concerns losing positions on height coordinate two for even k, with unbounded side lengths. The lower layers supply the proof. Questions about other denominators, higher layers and nonzero Grundy values lie outside this claim.
