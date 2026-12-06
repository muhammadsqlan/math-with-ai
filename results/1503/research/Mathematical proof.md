# The representation number of four-row bishop graphs is three

Private review draft. This proves the exact representation number on $4\times n$ boards for $n\ge4$; it does not classify taller boards. Publication priority is not established.

Number rows 0 through 3 and columns 0 through $n-1$. Assign a letter to each square, with edges exactly between distinct squares on a common diagonal. A representation is a word in which two letters alternate after deleting all other letters if and only if the two squares are adjacent.

## Construction

For a square $(r,c)$, write $c-r=2i+p$ with $p\in\{0,1\}$. Give its letter the three positions $12i+u$ for $u\in T_r$, using these increasing triples:

| Row | $T_r$ |
|---|---|
| 0 | (0, 28, 38) |
| 1 | (11, 32, 43) |
| 2 | (22, 33, 54) |
| 3 | (27, 37, 65) |

Sort all positions within color $p=0$, then within $p=1$; concatenate the two lists of letters. The twelve offsets have distinct residues modulo 12, so positions within a color do not tie: equality would force the same offset and the same $i$, hence the same square and occurrence. Opposite colors share no diagonal and cannot alternate because their letters are in separate blocks.

## Checking same-color pairs

For increasing triples $A=(a_1,a_2,a_3)$ and $B=(b_1,b_2,b_3)$, set
$$
I(A,B)=\big(\max(a_1-b_1,a_2-b_2,a_3-b_3),\ \min(a_2-b_1,a_3-b_2)\big).
$$
The order $a_1<b_1+t<a_2<b_2+t<a_3<b_3+t$ holds exactly when $t\in I(A,B)$, by rearranging the five inequalities. The other alternating order holds exactly when $t\in-I(B,A)$.

For two same-color squares in rows $r,s$ with indices $i,j$, set $t=12(j-i)$. Swapping the squares reverses the sign of $t$, so it is enough to check $r\le s$:

| Rows | $I(T_r,T_s)$ | $-I(T_s,T_r)$ | Multiples of 12 in the union |
|---|---|---|---|
| 0,0 | (0,10) | (−10,0) | none |
| 0,1 | (−4,6) | (−15,−11) | −12, 0 |
| 0,2 | (−5,5) | (−26,−22) | −24, 0 |
| 0,3 | (−9,1) | (−37,−27) | −36, 0 |
| 1,1 | (0,11) | (−11,0) | none |
| 1,2 | (−1,10) | (−22,−11) | −12, 0 |
| 1,3 | (−5,5) | (−26,−22) | −24, 0 |
| 2,2 | (0,11) | (−11,0) | none |
| 2,3 | (−4,6) | (−15,−11) | −12, 0 |
| 3,3 | (0,10) | (−10,0) | none |

Distinct squares in the same row cannot share a diagonal. For different rows, the two diagonals are given by constancy of $c-r=2i+p$ and $c+r=2i+p+2r$; hence precisely $j-i=0$ or $j-i=r-s$. These are exactly the alternating cases in the table. Thus the constructed word represents the graph with each letter used three times.

For a $4\times4$ board, label squares A through P in row-major order. The two color blocks are:

```
AIFCNIKHNPAFKPACIFHCNKHP
EBMJGDMOEJLOBEGLBDMJGDOL
```

## Lower bound and scope

[Kitaev and Pyatkin, §2.4](https://arxiv.org/html/2609.22311#S2.SS4), prove the lower bound of three via the induced triangular prism already present on a $4\times4$ board. This remains an induced subgraph on every wider four-row board. Restricting a representing word to an induced subgraph preserves alternation, so fewer than three copies cannot suffice. The construction above supplies the matching upper bound for four rows only.

A separate Lean 4.19 proof checks the exact construction and minimality without native computation. The interval proof above can be reviewed without Lean. The current targeted search did not find an earlier proof of the four-row upper bound; a final literature review and human proof review remain appropriate before public submission.