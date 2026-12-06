# A square at least half the gap

## Exact statement

Let a < b. On [a,b] suppose f and g each satisfy |w(x)−w(y)| ≤ |x−y|, agree at a and at b, and satisfy f(x)<g(x) for a<x<b. Write M=max(g−f). Four vertices on their graphs form a square with side vectors (p,q) and (−q,p), where the first side joins two lower-graph points, |q|≤p, and p≥M/2>0. Thus the Euclidean side √(p²+q²) is at least M/2. For each c>1/2 there is an admissible pair for which every square has side less than cM.

## Why equal perpendicular diagonals appear

First suppose both graphs have a common Lipschitz bound k<1. Extend each constantly outside the interval, using its own endpoint values. The extensions coincide outside. Fix a guide position s and put F(r)=(g(s+r)−f(s−r))/2, h=F(0). The equations u=F(v), v=F(−u) have exactly one solution. Updating both coordinates contracts the largest coordinate difference by at most k. Comparing updates at two guide positions bounds the fixed point's movement by k|Δs|/(1−k). At an endpoint the solution is (0,0). In the interior h>0 and |u−h|≤k|v|, |v−h|≤k|u|. If u≤0 then h−u≤k(h−ku), impossible for h>0 and k<1. The other coordinate is positive by the same calculation.

Label the ends of the falling diagonal A=(s−u,g(s−u)) and B=(s+u,f(s+u)). Label the rising diagonal's ends C=(s−v,f(s−v)) and D=(s+v,g(s+v)). Their vectors (2u,−2v) and (2v,2u) have the same length and are perpendicular. Both midpoints have x-coordinate s.

## The two area bounds

For a 1-Lipschitz function on [0,L] with endpoint heights c,d, its graph lies below min(c+x,d+L−x) and above max(c−x,d−L+x). The top lines intersect at x=(L+d−c)/2. Integrating their two straight segments shows that the area can exceed the trapezoid L(c+d)/2 by at most (L²−(c−d)²)/4. Apply the same calculation to the negative function for the other direction.

Define H(s)=2∫ from −u to v of F(r)dr −2uv. Split the integral at 0. The end heights of the pieces are (v,h) and (h,u). Twice the sum of the trapezoids minus 2uv is h(u+v). The two possible errors add to at most [u²−(v−h)²+v²−(u−h)²]/2 = h(u+v−h). Thus

    h² ≤ H(s) ≤ 2h(u+v)−h² = (u+v)²−(u+v−h)² ≤ (u+v)².

At the largest gap h=M/2, so H is positive somewhere. H is continuous and zero at each endpoint. A maximum is attained in the interior.

## Why the peak is a square

Before substituting u(s),v(s), regard H as a function of three independent variables. Its integral part equals ∫ from s−u to s+v of g minus ∫ from s−v to s+u of f. The two width partial derivatives are 2F(−u)−2v and 2F(v)−2u. Both vanish at the chosen widths. The primitives of the graph functions are continuously differentiable. Their first-order remainder along the Lipschitz path is o(|Δs|), so the derivative of H exists even where the widths have corners. The derivative is

    H′(s) = [g(s+v)+f(s−v)]−[g(s−u)+f(s+u)]
          = 2 × (height of the rising midpoint − height of the falling midpoint).

At an interior maximum the derivative is zero. The two diagonals therefore share a center and are the diagonals of a square. Its bottom side CB has vector (p,q)=(u+v,u−v). Its other side CA has vector (−q,p). Since p²≥H(max)≥M²/4, p≥M/2. Both upward edges rise by p while running sideways by |q|. If any endpoint lay on a common constant extension, one of the two graphs would have to change by p in only |q| horizontal units. This contradicts p>k|q|. Thus all vertices lie on the original graphs.

## The endpoint value k=1

Apply the strict case to λf and λg, for 0<λ<1 tending up to one. All four abscissae stay in [a,b]. Compactness of [a,b]⁴ gives a subsequence along which all four converge. Continuity passes the graph heights and the square's vector identities to the limit. Also p≥lim λM/2=M/2>0, so the limit has four distinct corners.

## The opposing tents and every orientation

For 0<k<1, take g(x)=1−k|x|, f=−g on [−1/k,1/k]. M=2. With r=1/(1+k), the four corners (±r,±r) form a square of side 2r. At k=1/2 the vertices are (−2/3,−2/3), (2/3,−2/3), (−2/3,2/3), (2/3,2/3). The side is 4/3 and the side-to-gap ratio is 2/3.

To account for all squares, relabel any nondegenerate square so a flatter side is (p,q) with p>0, |q|≤p, and the other side points up as (−q,p). On either steep edge the upper endpoint must be on g and the lower on f. An edge on one graph would require p≤k|q|. Starting on g and ending on f would imply the same bound using f≤g and the Lipschitz property of g. Let x and x+p be the abscissae of the bottom side. As f=−g, that side gives g(x+p)−g(x)=−q. The top side gives g(x+p−q)−g(x−q)=q. Subtracting and applying the Lipschitz condition twice gives 2|q|≤2k|q|, forcing q=0. Hence the top endpoints have equal height and lie at −p/2 and p/2. Substitution gives (1+k)p=2. Consequently every square has ratio 1/(1+k). For k=9/10 this is 10/19. As k approaches one strictly from below, these ratios approach 1/2. For any c>1/2 choose k=1/(2c) to get 1/(1+k)<c. At precisely k=1 the outer diamond itself is also a square. The sharpness argument uses k<1 throughout.

## The moving diagram

The main animation uses g(x)=x/4+1−|x|/2 and f(x)=x/4−1+|x|/2 on [−2,2]. The common slope bound is 3/4 and M=2. For the guide at s=0 the exact half-widths are u=12/13, v=4/13, giving p=16/13, q=8/13. The red diagonal is (−12/13,4/13) to (12/13,−4/13), and the green one is (−4/13,−12/13) to (4/13,12/13).

Here Fₛ(r)=1+r/4−max(|s|,|r|)/2 wherever both arguments are within the interval. For the same unrestricted piecewise linear formulas, v≤h and u≤h+v/4≤5h/4, where h=1−|s|/2. Positivity follows as above. Thus both widths fit inside the distance 2−|s| to the nearest endpoint. Consequently the displayed formula holds on the entire integration interval. It is even in s. For 0<s<2, differentiation of its two moving straight pieces and the width cancellations give H′(s) = −length([−u,v] ∩ (−s,s)) < 0. Hence the score peaks at zero exactly, as drawn. geometry.py also checks the measured illustration at 201 guide positions.

## Verification record

The independent written review checked contraction, the integral estimate, stationarity for nonsmooth graphs, the endpoint limit, orientation and sharpness. A fresh replay of the full formal source for this production exited 0. See proof/SquarePeg1127.lean, proof/replay.py and proof/lean-check.txt. Both the source and expanded input hashes matched the private review. The diagram's sample tests are checks of production code. Primary references and the status of the publication search are in sources.txt.
