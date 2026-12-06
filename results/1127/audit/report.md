# Open Math Chat 1127 quantitative square peg proof and independent audit

The optimal coefficient in Open Math Chat 1127 is **1/2**. Suppose two real functions on a nontrivial closed interval each have Lipschitz constant at most one, agree at both endpoints, and satisfy f < g in the interior. Write M for the maximum of g − f. Their graphs contain a square whose two lower-graph vertices differ horizontally by p ≥ M/2. Its Euclidean sidelength is at least M/2. The theorems below also rule out every larger coefficient for Euclidean sidelength.

# Independent proof check

**Contraction and endpoints.** First take a common Lipschitz bound k < 1. Extend both functions by composing with the projection onto the interval. For Fₛ(r) = (g(s+r) − f(s−r))/2, the map (u,v) ↦ (Fₛ(v), Fₛ(−u)) is k-contracting in the maximum norm. Its fixed point depends Lipschitz-continuously on s with constant k/(1−k). Both coordinates vanish when the gap vanishes. For h = Fₛ(0) > 0 the bounds |u−h| ≤ k|v| and |v−h| ≤ k|u| force both coordinates to be positive.

**The quantitative estimate.** Set H(s) = 2∫₋ᵤᵛ Fₛ(r) dr − 2uv. For a 1-Lipschitz function on an interval of length L with endpoint heights c and d, the integral differs from L(c+d)/2 by at most (L²−(c−d)²)/4. Integrating the two affine upper envelopes and then applying the result to the negative function proves both inequalities. Splitting at zero gives |H−h(u+v)| ≤ h(u+v−h), hence h² ≤ H ≤ (u+v)².

**Stationarity and the four vertices.** The maximum of H is positive and occurs in the interior. The primitive of each graph function is continuously differentiable, and the potential has zero partial derivatives in u and v along the fixed-point branch. Its first-order remainder stays o(|Δs|) because the branch is Lipschitz. At the maximum this gives g(s+v)−g(s−u)−f(s+u)+f(s−v)=0. The four abscissae are s−v, s+u, s−u, s+v. The side vectors are (p,q) and (−q,p), with p=u+v and q=u−v. Since H at the maximum dominates the squared half-gap at every point, p ≥ M/2.

**Recovering the original interval.** Each upward edge has rise p and horizontal span |q| ≤ p. If either end were on a common extension, one of the graph Lipschitz inequalities would imply p ≤ k|q| < p. For k = 1, use squares for the vertically scaled graphs λf and λg with 0 < λ ↑ 1. Compactness gives a common subsequence of the four abscissae. All three ordinate identities pass to the limit as does the inequality λ(g(t)−f(t)) ≤ 2p for every t. A positive interior gap keeps the limiting square nondegenerate.

**Sharpness for every orientation.** For 0 < k < 1 take g(x)=1−k|x| and f=−g on [−1/k,1/k], with M=2. Relabel a square with its flatter side (p,q) pointing right. Both steeper edges must join f to g, since their rise p exceeds k|q|. The two horizontal-side identities then give 2|q| ≤ 2k|q|, hence q=0. Equal upper heights force abscissae −p/2 and p/2, so (1+k)p=2. For any proposed factor c>1/2, setting k=1/(2c) gives a pair whose every inscribed square has side less than 2c.

# Priority

Rifford’s Theorem 1 has exactly the registered hypotheses and yields 0.018M. Published footnote 13 on page 67 concerns the largest square in each sampled pair and states the upper cap of 1/2. The surrounding prose proposes that cap as the optimum. The universal lower bound and its horizontal-projection refinement are the contribution assessed here. [Rifford, pp. 66–67](https://nwejm.univ-lille.fr/index.php/nwejm/article/download/10/9/18#page=7)

Tao’s Theorem 1.2 proves existence for strict Lipschitz bounds below one. Greene and Lobb’s Corollary B allows constants below 1+√2. Their Proposition 4.2 gives a positive action margin depending on the curve and a lower bound away from zero along an approximation. Neither stated result gives half the maximum gap. [Tao, Theorem 1.2](https://arxiv.org/pdf/1611.07441#page=3) · [Greene and Lobb, Corollary B](https://arxiv.org/html/2407.07798v1#S1) · [Greene and Lobb, Proposition 4.2](https://arxiv.org/html/2407.07798v1#S4)

Pettersson, Tverberg and Östergård’s 2014 grid Conjecture C uses the factor 1/√2 times the largest contained axis-aligned square side i(J). For the overlapping class, rotating a graph pair through 45° gives i(J)=M/√2. Indeed, at a maximum gap, the 1-Lipschitz cones contain the open diamond of vertical diagonal M. Every such contained diamond has a vertical diagonal at most M. The paper verified a finite grid range. Devigili’s November 29, 2026 counterexample is outside this monotone class. Its horizontal line y=5.5 crosses the boundary at 4, 13, 15 and 22. A rotated pair of 1-Lipschitz graphs consists of two coordinatewise monotone arcs, and each horizontal slice of its interior is an interval. [Pettersson, Tverberg and Östergård](https://link.springer.com/article/10.1007/s00454-014-9578-5) · [Devigili’s original vertex data](https://github.com/fededevi/grid-square-peg-counterexample/blob/master/curve.txt)

The November 2026 Asano–Ike revision treats prescribed rectangle shapes on rectifiable curves. Valerio’s November revision concerns four ordered curves in a cylinder and an alternating-area condition. Greene and Lobb’s April 2026 theorem bounds the measure of rectangle angles. None of these statements supplies the half-gap estimate. [Asano and Ike, Corollary 1.4](https://arxiv.org/html/2412.21057v4#S1) · [Valerio, Theorem 1.2](https://arxiv.org/html/2610.21076v2#S1) · [Greene and Lobb, April 2026](https://arxiv.org/abs/2604.17116)

I found no earlier proof of either universal half-gap bound. The search included published papers, arXiv, HAL, public research repositories and the 23 catalog pages displayed by Hexagon on December 2, 2026. Searching the catalog metadata for “Rifford”, “square peg”, “inscribed square” and “Jordan curve” surfaced Elmikdad’s topological reformulation and Soberón’s square on a sphere. Priority remains provisional. [Hexagon catalog](https://hexagonmath.org/search?per_page=100) · [Elmikdad](https://hexagonmath.org/pdf/2610.00442v1) · [Soberón](https://hexagonmath.org/2610.00484v1)

# Lean source and replay

Lean 4.19.0 checked the projection theorem on functions defined on the interval, the attained maximum-gap theorem with Euclidean sidelength, and sharpness for every larger coefficient. The orientation lemma converts arbitrary equal-length perpendicular sides to the coordinates used by the square predicate. The proofs use the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. All analytic and extremal steps are included. The earlier Lean 4.36 check reported in the candidate file covered algebraic identities.

The formalization uses mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Copy the Lean block into `SquarePeg1127.lean` as UTF-8 with LF line endings and one final newline. In a checkout with the matching compiled mathlib, run `lake env lean -j1 SquarePeg1127.lean`. The source SHA-256 is `485d58ea6b1d43b2bd68e04517749896d88e80f0dc7f6070420266a994258db1`. [Pinned mathlib source](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)

## SquarePeg1127.lean

[SquarePeg1127.lean](SquarePeg1127.lean)

## Exact audit replay

Three standard mathlib modules lacked compiled files in the read-only audit checkout. The following Python helper expands their pinned source into one Lean input. It reproduces the exact input checked below, SHA-256 `a353d1e491b52be3b381565de14d45f470d7abc66da7e75436da37fae0b24a39`. With the helper saved as `replay.py`, run `python3 replay.py /path/to/mathlib4 < SquarePeg1127.lean | lake env lean -j1 --stdin` from the configured mathlib checkout.

```python
"""Expand the three mathlib modules absent from the audit's olean cache.
Usage: python3 replay.py /path/to/mathlib4 < SquarePeg1127.lean > SquarePeg1127Replay.lean
"""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
source = sys.stdin.read()
modules = [
    "Mathlib.Dynamics.FixedPoints.Topology",
    "Mathlib.Topology.MetricSpace.Contracting",
    "Mathlib.Analysis.Calculus.LocalExtr.Basic",
]
for module in modules:
    source = source.replace(f"import {module}\n", "", 1)
files = [(root / (name.replace(".", "/") + ".lean")).read_text() for name in modules]
deps = dict.fromkeys(name for file in files for name in
                     re.findall(r"^import ([A-Za-z0-9.]+)", file, re.M) if name not in modules)
sections = ["section\n" + re.sub(r"^import [A-Za-z0-9.]+\s*$", "", file, flags=re.M)
            + "\nend\n" for file in files]
idx = source.index("open Set Filter")
sys.stdout.write(source[:idx] + "".join(f"import {d}\n" for d in deps)
                 + "\n" + "\n".join(sections) + source[idx:])
```

The final run used one CPU at nice +18, a 65-second CPU limit, an 85-second wall timeout, a 4 GiB data limit, and a 3.5 GiB resident-memory watchdog. The final run exited successfully without warnings.

```text
Preflight available KiB 9418380 CPU affinity [0] nice 18
'SquarePeg1127.maxGapSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePeg1127.intervalProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePeg1127.euclideanSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePeg1127.tentAllOrientations' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePeg1127.verticesOfPerpendicularSides' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePeg1127.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit 0 elapsed seconds 27.25 peak resident KiB 2723568
```
