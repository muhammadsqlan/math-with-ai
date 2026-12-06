# One voter with half the normalized Banzhaf power

For every n ≥ 6, a monotone simple voting rule exists with n − 1 ordinary voters, each with exactly twice the normalized Banzhaf power of the distinguished voter. All groups of size four or more win in this construction.

Let $\mathcal L$ be the downward-closed family of losing coalitions. Write $L=|\mathcal L|$, and let $d_i$ count its members containing voter $i$. The swing count of $i$ is


$$
\eta_i=L-2d_i.
$$


Indeed, $L-d_i$ losing coalitions omit $i$. Exactly $d_i$ of these stay losing when $i$ joins, by the bijection that removes $i$ from a losing coalition containing it.

Write $*$ for the distinguished voter. If all ordinary voters have the same incidence count $d$, it suffices to arrange


$$
L+2d=4d_*,\qquad d_*>d. \tag{1}
$$


Then $\eta_*=2(d_*-d)>0$ and every ordinary swing count equals $2\eta_*$.

**Seven starting rules.** Each word in the table denotes a maximal losing coalition. For example, `*ab` denotes $\{*,a,b\}$. Take all subsets of the listed coalitions, counting each subset once. Every other coalition wins. The last three columns give the counts in (1).

| $n$ | Maximal losing coalitions | $L$ | $d$ | $d_*$ |
|---:|---|---:|---:|---:|
| 6 | `ab ac de *b *c *d *e` | 14 | 3 | 5 |
| 7 | `ab bc cd de ef fa *a *b *c *d *e *f` | 20 | 4 | 7 |
| 8 | `*ab *cd *e *f ef fg ge ae bf cg dg` | 26 | 5 | 9 |
| 9 | `*a *b *c *d ef gh` | 16 | 2 | 5 |
| 10 | `*ab cd de ef fg gh hi ic ce *d *f *g *h *i` | 28 | 4 | 9 |
| 11 | `*ab *bc *cd *de *ef hij *g ag gh gi gj ah fi fj` | 40 | 6 | 13 |
| 12 | `*ab *bc *cd *de *ef ijk *g *h gi gj gk hi hj hk ga af fh` | 44 | 6 | 14 |

**The seven-voter extension.** Put $r=d-1$, so $1\le r\le5$. Add seven fresh ordinary voters, locally named $a,\ldots,g$. The following graph on these voters and $*$ gives each fresh voter degree $r$ and gives $*$ degree $r+2$. Write $C$ for the cycle $a,b,c,d,e,f,g,a$.

| $r$ | Edges among the fresh voters | Neighbors of $*$ |
|---:|---|---|
| 1 | `de fg` | `abc` |
| 2 | `ab bc cd ef fg` | `adeg` |
| 3 | $C$ and `ac` | `bdefg` |
| 4 | $C$ and `gb gd ae cf` | `abcdef` |
| 5 | All pairs at cyclic distance one or two in $C$ | `abcdefg` |

Enlarge $\mathcal L$ by the seven fresh singletons and every edge of this graph, considered as a two-voter coalition. The family is downward closed because it already contains $\varnothing$ and $\{*\}$. Each fresh voter belongs to its singleton and its $r$ incident edges, giving it the same count $d$ as every old ordinary voter.

The graph has $(7r+(r+2))/2=4r+1$ edges. Consequently $L$ increases by $4(r+2)$, while $d_*$ increases by $r+2$. Both conditions in (1) persist, and $d$ stays fixed, so the extension can be repeated.

Every $n\ge6$ is one of $6,\ldots,12$ plus a nonnegative multiple of seven. This proves the conjecture. Dividing the swing counts by their sum gives the required normalized vector $(2,\ldots,2,1)/(2n-1)$. $\square$

The question appears in [Kurz, Conjecture 16](https://arxiv.org/pdf/1405.0823#page=6). Earlier finite examples appear in [Kurz and Napel, Table 9](https://arxiv.org/pdf/1202.6245#page=17).
