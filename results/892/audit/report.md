# Independent verification of Open Math Chat 892

**Verdict.** Attempt 2 proves that three agents with normalized additive values in a common set {0, b, a}, where 0 < b < a, always admit a complete EF1 allocation with at least five sixths of optimum utilitarian welfare. The published six-good instance attains equality. The proof below closes the implicit inequalities and transfer steps I found. Lean checks the exact target conditionally on three explicitly typed constructions. The remaining formal work is described below.

# Portable proof files

The archive contains the 81,634-byte Lean source, the written audit, a capped replay script, both computational checks and the axiom log. The archive is 32,848 bytes. Its SHA-256 is `0393b022801c18b2718c7517d2281c797ceac5164dc3bc39f1c37b3eb19fd675`. The encoded archive is the last code block on this page.

Copy that final block to `892.b64`. These commands unpack the files in an owner-only directory and verify the bytes before extraction.

```bash
umask 077
mkdir -p math892-audit
cd math892-audit
base64 -d ../892.b64 > Audit892.tar.xz
printf '%s  %s\n' '0393b022801c18b2718c7517d2281c797ceac5164dc3bc39f1c37b3eb19fd675' Audit892.tar.xz | sha256sum -c - && tar -xJf Audit892.tar.xz
```

# The statement and the lower bound

Let W be the sum, over goods, of the largest of the three singleton values. An allocation is a function from goods to agents. It is EF1 when for every ordered pair i,j with j’s bundle nonempty, some deletion from j’s bundle leaves value to i at most i’s own utility. The target is 5W ≤ 6 times the allocation’s welfare. The registry requires at least two goods, equal row totals and a positive valuer for each good. Scaling all values by b preserves every comparison and the welfare ratio. Write t = a/b and T for the common scaled row total.

Take three copies of (2,0,1) and three of (0,2,1). Every agent values all six goods together at 6. If agent 3 receives at most one, one of the other bundles has at least three goods. Deleting any one leaves at least two units for agent 3, so EF1 fails. Giving agent 3 two goods costs at least two units from the unrestricted welfare of 12. Give each specialist two goods of their own type and give agent 3 one of each. The agent utilities are 4, 4, 2 and all three bundles have size two. This allocation is EF1 and attains 10. The example and the lower bound are Kyropoulou and Voudouris’s Theorem 4.1. [Published paper, §4](https://repository.essex.ac.uk/41352/1/1-s2.0-S0167637725001129-main.pdf#page=4)

# Small ratios and indivisible rounding

For 1 < t ≤ 3/2, let H count goods that someone values at t and let L count all other real goods. Then W = tH + L. Add 5m zero dummies to the m real goods. Each agent consumes a favorite available good at unit speed. Break ties using a fixed order that puts dummies above zero-valued real goods. While any real good remains, at least one agent consumes a positive real good. All real goods therefore disappear by time m. At most 3m units in total have been consumed by then, so a dummy was always available. Every real good went to positive valuers.

Order the times when each agent has exhausted all goods worth t to that agent as τ₁ ≤ τ₂ ≤ τ₃. Before τ₁ all three consume at t, so Z = 3τ₁ units of high goods go at their high value. Let B be the high mass left at τ₂, and D the total high mass consumed at 1. In the middle interval of length Δ, the high mass consumed at t is at least 2Δ and the high mass lost to low consumption is at most Δ. The corresponding bounds in the final interval are Δ and 2Δ. Thus at most one third of the middle high mass and two thirds of B are lost to low consumption. All high mass is exhausted by τ₃. This gives 3D ≤ H − Z + B, including simultaneous exhaustion events.

Every remaining high good at τ₂ is high for the last agent. That agent has already consumed τ₂ at rate one from high goods, so T ≥ t(B+τ₂). Since H−B ≤ 3τ₂, we obtain 2tB ≤ 3T−tH. All goods high for the first agent are among the Z units already exhausted at τ₁. Consequently T ≤ H+L+(t−1)Z. Combining gives 6tD ≤ (t+3)H+3L+(t−3)Z ≤ (t+3)H+3L. For t ≤ 3/2, (t−1)(t+3) ≤ t² and 3(t−1) ≤ t. Multiplying by (t−1)/t yields 6(t−1)D ≤ W. Fractional welfare is W−(t−1)D.

There are exactly 2m unit time intervals, hence 6m rows indexed by an agent and an interval and 6m columns indexed by goods. Every row and column sums to 1. With fixed rankings, each event time increment is the minimum of a remaining rational stock divided by its positive integer consumption rate. Some good exhausts at each event. Including integer interval boundaries gives a finite rational matrix. Clear denominators by q. Its integer row and column sums are q, so finite Hall gives a supported perfect matching. Subtract its incidence matrix and repeat q times. A matching in this decomposition earns at least the fractional welfare.

If i’s matched object in interval r and j’s matched object in interval r+1 both have positive matrix entries, the latter retained positive stock into r+1 and was available when i consumed the former. Summing i’s favorite comparisons across successive intervals and using the nonnegative value of i’s last object proves EF1 after removal of j’s first object. If j’s first object was a dummy, the whole real bundle already satisfies the comparison and any real deletion works whenever it is nonempty. This argument uses support as well as bistochasticity. The established PS-lottery rounding is due to Aziz, Freeman, Shah and Vaish. [Operations Research](https://doi.org/10.1287/opre.2022.2432)

# Welfare maximizers and the large-ratio endpoint

Choose a highest-valuer assignment O minimizing the sum of squared owner utilities. Put sᵢ = vᵢ(Oᵢ) and rᵢ = ⌊sᵢ⌋. Every agent’s value for Oⱼ is at most sⱼ. If a positively valued good in Oⱼ ties at c between i and j, moving it to i changes the sum of squares by 2c(sᵢ−sⱼ+c). Thus sⱼ ≤ sᵢ+c and removing it suffices for i. On a strong-envy edge i→j every positive good for i in Oⱼ has values (1,t) for i,j. Their number x satisfies sᵢ+1 < x and tx ≤ sⱼ. Owner utilities strictly increase along edges, so at most two agents have an outgoing edge.

If s = th+ℓ with h,ℓ nonnegative integers, ⌊s⌋ ≥ h+ℓ and t⌊s⌋≥s. For t≥2 also ⌊s⌋≥2h+ℓ and t⌊s⌋≥2s. For t≥3 suppose i→j and let k be the third agent. Without a positive tie in Oₖ, vᵢ(Oₖ) ≤ sₖ/t ≤ T/t. Since sᵢ < x ≤ T/t, summing i’s views gives T < 3T/t ≤ T. With a tie, vᵢ(Oₖ) ≤ sᵢ+t, and tx ≤ T gives (t−1)x ≤ 2sᵢ+t. But x ≥ 3h+ℓ+2, hence (t−1)x−2sᵢ−t ≥ (t−3)(h+ℓ)+t−2 > 0. This proves zero loss in this range.

# One agent has outgoing strong envy

For 3/2 ≤ t < 3, let i be the only agent initially having a strong-envy edge. While i strongly envies someone, take one wanted good from the strongly envied bundle of greatest value to i. Among its wanted goods select one of least value to the third agent. Only originally strongly envied bundles can donate, since the recipient’s own utility increases and the others only shrink. Each grant moves a good from t to 1. Each step consumes one of finitely many wanted goods, so the process terminates.

Let d be the total grants, u = sᵢ+d, and zⱼ the final number of wanted goods in a donor j. Immediately before the final grant its donor had more than u wanted goods. It was also strongly envied at each earlier step, since its value then was at least its pre-final value and i was poorer. Any earlier donor at its own last grant was chosen over that final donor and consequently had more than u goods just before giving one. Thus every actual donor has zⱼ > u−1, equivalently zⱼ ≥ rᵢ+d. The Lean count construction also maintains that any prior donor’s residual wanted count is at least the largest remaining candidate count minus one.

Agent i is EF1 by termination. A donor j retains at least tzⱼ. Deleting one of j’s grants from i’s final bundle leaves j with a comparison of at most sᵢ+t(d−1) ≤ t(u−1) < tzⱼ. For the third bundle k, the absence of a positive tie for i in its original bundle makes its final view an integer at most u+1 by stopping. Since u<zⱼ+1, this integer is at most zⱼ+1. With a tie k never donated and the view is at most sᵢ+t. Summing i’s three views in either case yields T < 3zⱼ+t+1, using d≥1 in the tie case. Originally sⱼ≥t(zⱼ+1), and k’s bundle only shrinks. Its value to j is at most T−sⱼ < (3−t)zⱼ+1 ≤ tzⱼ+1. If j envies k, deleting any positive good eliminates the envy.

A nondonor k can acquire strong envy only toward i. Then j is the sole donor. Write x=vᵢ(Oⱼ) and r=rᵢ. Since x−d=zⱼ≥r+d, we have sⱼ≥tx≥sᵢ+2td. If k ties with j on a good of Oⱼ, sₖ≥sⱼ−t. If any grant is worth t to k, delete it and the remaining view is at most sᵢ+t(d−1)≤sₖ. Otherwise the entire view is at most sᵢ+d≤sₖ. Without a tie in Oⱼ all its goods are worth 0 or 1 to k. If k values no grant, the original EF1 comparison persists. As soon as a grant valued at 1 by k is used, every remaining i-wanted good in Oⱼ is also worth 1 to k by the choice rule. Thus k values at most vₖ(Oⱼ)−zⱼ grants positively. Since zⱼ>sᵢ, k’s final view of i is strictly less than vₖ(Oⱼ)≤sₖ+1. Deleting a positive good, if needed, suffices.

With two actual donors let X be the sum of i’s initial views of the two donor bundles. Subtracting all d transfers leaves at least 2(r+d), so 3d ≤ X−2r. Also W≥sᵢ+tX. For t≤2, 6(t−1)d≤2(t−1)X≤tX. For 2≤t<3, each donor’s initial utility is at most T, so tX≤2T=2(sᵢ+X), hence (t−2)X≤2sᵢ. From 2sᵢ≤tr and 4(t−1)≥t we have 4(t−1)r≥sᵢ. Substitution gives 6(t−1)d≤tX+sᵢ≤W.

With one donor, 2d≤x−r. Write y=vᵢ(Oₖ). Since tx≤T=sᵢ+x+y and sₖ≥y, W≥sᵢ+tx+y≥(2t−1)x. This suffices for t≤2. For 2<t<3 and no tie in Oₖ, sₖ≥ty, hence W≥t²x−(t−1)sᵢ. Now t²≥3(t−1) and sᵢ≤3r, which proves the charge. With a tie, y≤sᵢ+t gives (t−1)x≤2sᵢ+t. If r=0 then sᵢ=0 and x≥2, inconsistent with t>2. Thus r≥1 and 2sᵢ≤tr≤3r. As 2(t−2)≤t−1, we obtain (t−2)x≤(2sᵢ+t)/2≤3r≤3(t−1)r. Again 3(t−1)(x−r)≤(2t−1)x≤W.

# Two agents have outgoing strong envy

Label them i,j with sᵢ≤sⱼ. The third agent k is the only possible target for j. If i→j with x=vᵢ(Oⱼ), then T≥sⱼ+vⱼ(Oₖ)>2sⱼ+1≥3x+1. Also sₖ>t(sⱼ+1)>sᵢ+t, excluding a tie between i and k in Oₖ. Thus vᵢ(Oₖ)>2x−sᵢ+1 and all its positive items for i are worth 1. In particular i also strongly envies k. Let P consist of the goods in Oₖ wanted by i or j. With n=|P|, J=sₖ and S=sᵢ+sⱼ we have tn≤J≤T≤S+n and each sₕ<n−1. The bound T≤S+n follows by summing either recipient’s views.

With N goods left in P, a recipient h is eligible if h wants some remaining good and uₕ+1<N for h’s current utility uₕ. Select any eligible recipient of least utility and any wanted remaining good for them. At termination each recipient either wants no remaining donor good or values the donor bundle at most N≤uₕ+1. All positive values there are 1, proving EF1 toward k.

If i initially strongly envies j, after e successive grants to i the envy persists precisely while sᵢ+e+1<x. At least vᵢ(Oₖ)−e>2x−sᵢ+1−e>sᵢ+e+1 wanted goods remain then. Agent i is eligible and strictly poorer than j. The step that repairs the envy still leaves i’s utility strictly below x≤sⱼ. Agent j’s value for i’s bundle is at most i’s utility. If there was no such edge, the two recipients were already mutually EF1.

Once mutually EF1, consider a grant to h valued at 1 by the other recipient ℓ. Before the grant ℓ wanted an available good. If eligible, ℓ’s utility was at least h’s by the choice rule. If ineligible, uℓ+1≥N>uₕ+1. The value to ℓ of h’s previous bundle is at most uₕ because ownership initially maximized each item and all grants have values at most their new owner’s 1. Deleting the new item suffices. When ℓ values it at zero their old deletion witness persists.

Write dₕ for h’s grants and d for their sum. Every recipient who received a grant ends with sₕ+dₕ<n−d+1 and hence rₕ+dₕ≤n−d. The eventual last recipient was eligible at the other recipient’s last grant. Its eventual wanted good was already present, own utility only increases and N only decreases. The earlier grantee’s utility after that grant was therefore at most the eventual last recipient’s utility after the final grant. Equivalently, the step invariant says each prior grantee is at most one unit richer than any presently eligible recipient. The strict final bound follows from the last grant’s strict eligibility test.

The donor retains at least t(n−d). Against a recipient with grants, delete one of them. The donor’s remaining view is at most sₕ+t(dₕ−1)≤t(sₕ+dₕ−1)<t(n−d). If only h got grants, then 2d≤n−rₕ. For t≥2 this gives t(n−d)≥n>sℓ≥vₖ(Oℓ). For 3/2≤t≤2, vₖ(Oℓ)≤T−J<sₕ+(2−t)n−1≤t(n+sₕ−1)/2≤t(n−d). The middle comparison follows by bounding (2−t)(sₕ−1)+(4−3t)n by (6−4t)n−(2−t)≤0. The final inequality uses rₕ>sₕ−1.

For 3/2≤t≤2 and one grantee, 2d≤n and W=J+S≥(2t−1)n≥3(t−1)n. For two grantees put R=rᵢ+rⱼ. Then 3d≤2n−R, tR≥S and S≥(t−1)n. Consequently t[S+2(t−1)R]≥(3t−2)S≥(3t−2)(t−1)n≥t(3t−4)n. The final difference is (2−t)n. Rearrangement gives 6(t−1)d≤tn+S≤W.

For 2≤t<3, both recipients satisfy 2dₕ≤n−rₕ. For a recipient with no grants this follows from rₕ≤sₕ<n−1. Summing and using the stronger floor bound tR≥2S gives td≤tn−S≤J−S. From J≤S+n and tn≤J we also get tS≥(t−1)J. Expanding t[t(J+S)−6(t−1)(J−S)] gives (7t−6)[tS−(t−1)J]+(2t−3)(t−2)J ≥ 0. Therefore 6(t−1)d≤J+S=W. Each transfer costs exactly t−1, closing the proof for all real ratios.

# Priority audit through 30 November 2026

Kyropoulou and Voudouris use the same normalization, common levels and utilitarian price. Their three-agent lower construction is exact for its instance. Theorem 4.2 states 24/19. Its proof gives the sharper expression 3(137+11√97)/586, approximately 1.256. The sharper global upper bound is the priority-sensitive part. Their two-agent exact value is 12/11. [Published §4](https://repository.essex.ac.uk/41352/1/1-s2.0-S0167637725001129-main.pdf#page=4) · [Authors’ proof](https://arxiv.org/html/2508.09869v1#S4)

Aziz, Freeman, Shah and Vaish prove a PS lottery with ex-post EF1. Its rounding is an input to the present argument. Retaining five sixths requires the additional high-mass and normalization estimates. Li, Liu, Lu, Tao and Tao study a two-agent exact EF1 price among other models. The two-utility-types approximation problem at ISAAC 2025 has a different instance class and optimization benchmark. [PS lottery](https://doi.org/10.1287/opre.2022.2432) · [Two-agent price](https://arxiv.org/abs/2401.01516) · [ISAAC 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2025.49)

Recent neighboring results address budget-constrained price of fairness, balanced EF1 with fractional Pareto efficiency, max-min allocation with ternary valuations, EF1 query complexity, and groups with prescribed membership. Their stated guarantees do not supply this three-agent total-welfare bound. [Hu et al., July 2026](https://doi.org/10.1016/j.tcs.2026.116036) · [Balanced EF1 and fPO, August 2026](https://arxiv.org/abs/2608.06325) · [Ternary max-min, October 2026](https://arxiv.org/abs/2610.05237) · [Query complexity, November 2026](https://arxiv.org/abs/2611.04753) · [Balanced groups, November 2026](https://arxiv.org/abs/2611.04486)

No exact earlier equivalent surfaced in the sources searched. The direct arXiv searches for “price of EF1” and “ternary valuations” returned two and six records respectively in these search views. I also searched the 21 successive Hexagon listing pages, the AFTD and IRSI public research indexes, and web-indexed Zenodo, HAL, SSRN, OSF and OpenReview results. Repository search and indexing coverage make priority provisional. [arXiv price search](https://arxiv.org/search/?query=%22price+of+EF1%22&searchtype=all&order=-announced_date_first) · [arXiv ternary search](https://arxiv.org/search/cs?query=ternary+valuations&searchtype=all) · [Hexagon](https://hexagonmath.org/search?per_page=100) · [AFTD](https://rainwangphy.github.io/aftd-platform/blog/) · [IRSI](https://irsi.ai/notes.html)

# Lean coverage and the three written inputs

`Audit892.All892` quantifies over a finite goods type with at least two elements, real a>b>0, all three rows, their exact value levels, equal totals, and a positive valuer for each good. Its conclusion uses a complete owner function, actual one-good deletion and the sum of itemwise maxima. `Audit892.allFromConstructions` derives that precise statement from three explicit universally quantified hypotheses. They remain hypotheses of a theorem. There is no unconditional Lean proof of `All892` in this package.

1. **Small-ratio event construction.** For each normalized instance with 1<t≤3/2, construct `PSData` by simulating the exhaustion events. This comprises the padded real-good embedding, common integer denominator, slot counts, favorite comparisons, phase masses and welfare accounting. `splitSlots`, `bestSlot`, `roundPS` and `smallGoal` then prove the decomposition, existence of a high-welfare supported matching, EF1 on the original goods, and the final charge.

2. **One-agent transfer construction.** Given a balanced welfare maximizer with one initially envious agent in the inner interval, construct `oneEvidence`. This includes realizing the two residual counts by subsets of actual bundles, deriving the initial and terminal bundle-value equations, and supplying the actual EF1 deletion witnesses for the donor and the nondonor. `donorCounts`, `cheapest`, `edgeInfo`, `observerNoTie`, `donorFairBounds`, `soloCharge`, and `doubleCharge` cover the count induction, least-valued selection, comparison bounds and all welfare cases.

3. **Two-agent transfer construction.** Construct `twoEvidence` by choosing the agent labels and the wanted pool from the initial allocation. Establish the count and utility equations and convert the scalar recipient and donor comparisons to finite-bundle deletion witnesses. `repairChain`, `preservePair`, `finishGrants`, `grantLimits`, `stopComparison`, `grantGoods`, and `installGrants` check the forced initial grants, preservation of each repaired comparison, finite termination, the residual pool bound, and how to install grant lists as a complete assignment with exactly the claimed changed goods. `grantCharge` handles both sides of t=2 for every such actual run. These lemmas are independent reusable checks. The construction that joins them into `twoEvidence` is written above.

The original zero-loss theorem and threshold family, the eight arithmetic lemmas in attempt 2, and the new declarations were replayed with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All 37 new declarations and 12 earlier declarations printed the expected axiom inventory. The checked source includes mathlib’s finite Hall proof and uses no new axiom, proof placeholder or native-decision shortcut. The only axioms listed by the printed declarations are `propext`, `Classical.choice` and `Quot.sound`.

Direct enumeration of all 729 labeled allocations of the six-good instance found 186 EF1 allocations. Their counts at welfares 6, 7, 8, 9, and 10 were 54, 36, 63, 18, and 15 respectively. An independent Lean proof also gives both maxima and witnesses. The original exact-integer transfer script replayed all 5,351 generated inputs, including 5,187 where the initial maximizer was already EF1, 63 with one donor, 8 with two donors, 89 with two envious recipients and no chain, and 4 with a chain.

Heavy checks used one affinity-pinned CPU at nice +15, finite CPU and wall-clock limits and a 6 GiB virtual-memory ceiling for Lean. The first shared preflight reported 9 visible CPUs, CPU samples of 1.2%, 3.4% and 2.6%, 9.7% memory use, 48.3% disk use and `launch_safe=true`. The replay script selects a single allowed CPU and reports its own preflight.

# Encoded proof archive

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `0393b022801c18b2718c7517d2281c797ceac5164dc3bc39f1c37b3eb19fd675`.
