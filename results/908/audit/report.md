# A limit for adaptive yes/no card guessing

Open Math 908 — independent verification
30 November 2026. The Lean 4.19 source begins after this comment.


Result


For every fixed positive multiplicity m, the optimal expected score V(m,n) for yes/no guessing on a uniform word with m copies of each of n labels converges as n grows. Put N=mn. In the comparison game W(m,b), b labels independently place m ordered uniform marks each into b slots. A query earns one point if its label occupies that slot. Both optima maximize over adaptive policies. Conditioning on all private random coins shows that a deterministic policy attains each optimum.


With L_m = sup_{b≥1} W(m,b) and C_m = (4m³+3m²) exp(2m), the audited bounds are


    0 ≤ L_m − W(m,b) ≤ C_m/b,
    −C_m/n − C_m/(mn) ≤ V(m,n) − L_m ≤ C_m/(mn).


For m=2 one can take C=29 exp(4). The registered two-copy value satisfies 2.99105007 ≤ L_2 ≤ 2(e−1). Its effective rational series, and that for every fixed positive m, is


    L_m = 1 + Σ_{k≥0} (W(m,2^(k+1)) − W(m,2^k)).


The terms are nonnegative. Stopping at W(m,2^K) leaves error at most C_m/2^K. This computes the limit to arbitrary prescribed accuracy. Replacing exp(2m) by the rational upper bound 9^m allows the truncation index to be selected with integer arithmetic. The coarse upper bound makes the series expensive as a numerical procedure. The gap from Luo's disclosed-schedule optimum converges to m(e−1)−L_m. Its strict positivity for a given m>1 is a separate question.


Why thinning preserves the relevant coefficients


Fix the complete hypothetical set I of successful turns. At turn t feed the policy I strictly before t, producing a fixed guess g_t(I). The actual transcript equals I exactly when all the prescribed equalities hold on I and fail on its complement. Inclusion–exclusion yields a term for every I⊆J, with coefficient |I|(−1)^(|J|−|I|). Freezing the path matters even on J outside I. Only the equalities on J are imposed there.


Let q=|J| and d_i count occurrences of label i among those q fixed guesses. Distinguish the copies in a shuffled deck. Every word has (m!)^n lifts. The q positions contain a uniform ordered injection of physical cards, so the deck probability is P=Π_i(m)_(d_i)/(N)_q, where (a)_q is the falling factorial. If some d_i>m both conjunctions are impossible.


For b≤N choose a uniform b-subset R independently of all marks. Feed a miss off R and query in increasing rank order on R. One may first give every virtual label an independent mark array. On the selected turns a fresh virtual label is assigned the next unused physical label. Conditional on any realized path, a never-used label has its original independent array. This implements the same law using at most b physical labels, including when n>b. Unselected guesses consume no labels. Alternatively, for fixed I and R the labels requested on R are a deterministic finite list, which avoids any independence claim conditional on the actual successes.


A conjunction survives only for J⊆R. If q≤b, the fraction of such selections is choose(N−q,b−q)/choose(N,b)=(b)_q/(N)_q. For q>b it is zero. For each label let H(d) be the probability that its m marks hit all d distinct prescribed slots. The exact probability in the thinned word is (b)_q/(N)_q times Π_i H(d_i). For feasible q,d this is ρP, where


    ρ = ((b)_q/b^q) Π_i [ b^(d_i) H(d_i)/(m)_(d_i) ].


This computation uses the distinct ranks of the required turns given R. All mark arrays are independent across labels. For d=0 the bracket is 1. For d≥1, H(d) is also b^(−m) Σ_{j=0}^d (−1)^j choose(d,j)(b−j)^m. The injection union bound gives H(d)≤(m)_d/b^d. Requiring exactly one assigned mark in each of the d slots and the other m−d marks to avoid those slots gives the disjoint lower count (m)_d b^(−d)(1−d/b)^(m−d). Use 0^0=1. Bernoulli's inequality bounds the single-label ratio loss by d(m−d)/b. Summing product losses gives 0≤1−ρ≤[q(q−1)/2+mq]/b. For q>b this upper bound is at least one. At m=2 the bracket is 1−1/(2b) for d=1 and 1 for d=2. Thus the sharper loss is ≤q²/(2b).


Since P≤m^q/(N)_q, summing over J of size q cancels the falling denominator up to 1/q!. The absolute weights for a fixed nonempty J sum to q 2^(q−1). The uniform total expected-score error is therefore at most


    [1/b] Σ_{q≥1} [q(2m)^q/(2q!)] [q(q−1)/2 + mq].


For λ=2m the exponential moments of q² and q³−q² are (λ²+λ)e^λ and (λ³+2λ²)e^λ. Substitution gives the stated C_m. At m=2 the sharpened expression is Σ q³4^q/(4q!) =29e^4. The general expression specializes to 44e^4 and stays valid.


Reverse comparison and the limit


For b=N all turns are selected. The pointwise policy comparison applies to policies using the n deck labels. Given d≤n dividing N, embed d labels among those n. Divide the N slots into d consecutive equal blocks and repeat a coarse guess for its whole block. Send the OR of the answers to the coarse policy. The image of the fine successful slots under the block map is exactly the set of coarse successes. Each coordinate independently chooses a uniform block. Consequently W(m,d)−C_m/N ≤ V(m,n). The forward simulation gives V(m,n) ≤ W(m,b)+C_m/b, also when b>n.


Fix b,d and take n through large multiples of d. The two inequalities give W(m,d) ≤ W(m,b)+C_m/b. Taking b=1 bounds the supremum. Taking the supremum over d yields the slot bounds above. Then d=n in the reverse inequality and b=mn in the forward inequality give both bounds on V. Grouping pairs in the slot experiment gives W(m,2b)≥W(m,b), and W(m,1)=1 for m>0.


Rational computation and checks


For one label with s earlier queries and c positive answers, put r=b−s. Exactly
    D(r,c)=Σ_{j=0}^c (−1)^j choose(c,j)(r+c−j)^m
ordered placements are compatible. The c positive slots must all be occupied and the r unqueried slots are unrestricted. On a reachable state before the current turn D(r,c)>0 and r≥1. The next query hits with probability D(r−1,c+1)/D(r,c). The product posterior holds conditional on a fixed transcript. Finite Bellman maximization over labels thus computes W(m,b) with rationals for all m. At m=2 the success probabilities at c=0,1,2 reduce to (2r−1)/r², 2/(2r+1), 0. Enumeration of all full mark arrays with a separate optimal decision-tree calculation reproduced W(2,1)=1, W(2,2)=25/16, W(2,3)=1376/729, W(2,4)=136305/65536, W(3,2)=113/64 and W(3,3)=44254/19683.


The numerical lower certificate uses a fresh label until the first hit. If that hit comes on query j of this label, exactly c=2(b−j)+1 ordered placements permit it. A second hit at any one particular subsequent slot has two compatible placements. With i=t−j slots left, compare restarting for H_i with waiting until a second hit for (2/c)Σ_{u<i}(1+H_u). Previously elapsed slots remain among the possible first-mark locations for a fresh label and are accounted for by the full denominator b². The zero-payoff no-hit branch is automatic. At scale M=10^8, set a_0=0 and P_i=Σ_{u<i}(M+a_u). For t=1,…,b set


    a_t=floor((Σ_{i=0}^{t−1} [(2(b−t+i)+1)M + max((2(b−t+i)+1)a_i,2P_i)]) / b²).


All coefficients are nonnegative, so a_t/M≤H_t by induction. Independent integer replay gave a_4096=299105007. The lower endpoint uses a feasible policy. For m=1 Luo records the classical exact value Σ_{k=1}^n 1/k!, hence L_1=e−1.


As a separate test, direct shuffled-word enumeration and legal lazy-renaming simulations agreed exactly with the signed expansion for six adaptive examples. For (m,n,b)=(2,3,2) the deck mean was 161/90 and the simulator mean 119/80. This case uses more virtual labels than physical labels. For (3,2,2) they were 7/2 and 211/120. The one-label occupancy formula and both bounds passed direct enumeration of all 100 triples 1≤m,b≤5 and 0≤d≤b.


Priority screen


Luo's arXiv submission history listed only v1, 14 September 2026. The author's Zenodo deposit was also marked v1, 15 September. Theorem 1.2 gives V(m,n) ≤ m Σ_{k=1}^n 1/k!, and Appendix A already contains finite-history inclusion–exclusion counts. Section 5.1 asks for convergence and the fixed-m value, emphasizing two copies.
https://arxiv.org/abs/2609.25062
https://arxiv.org/html/2609.25062v1#S5.SS1
https://arxiv.org/html/2609.25062v1#A1
https://zenodo.org/records/22762230


Diaconis and Graham's single-copy optimum is classical. Chung, Diaconis, Graham and Mallows and the Diaconis–Graham–Holmes survey develop restricted-permutation/permanent methods. Finite counting of frozen guesses has substantial prior art. Diaconis, Graham, He and Spiro prove boundedness for fixed multiplicity and a large-m estimate. Nie proves the explicit upper bound m+500√m when n≥1200√m. Together with convergence this gives m(e−1)−L_m>0 whenever m>(500/(e−2))². It does not decide strictness at m=2.
https://statistics.stanford.edu/technical-reports/analysis-sequential-experiments-feedback-subjects
https://statistics.stanford.edu/technical-reports/permanents-complements-direct-sum-identity-matrices
https://statistics.stanford.edu/technical-reports/statistical-problems-involving-permutations-restricted-positions
https://arxiv.org/abs/2010.05059
https://arxiv.org/abs/2212.08113


Diaconis, Graham and Spiro's v2 of July 2021 and published 2022 article give a strategy lower bound. The proof of Theorem 2 gives liminf V(2,n)≥2.9143. Clifton, Deb, Huang, Spiro and Yoo compute a limit for each m for an increasing-label policy. At m=2 it is e(cos 1+sin 1)−1. Their limit is a different optimization target.
https://arxiv.org/abs/2012.04019
https://doi.org/10.1080/00029890.2022.2069986
https://arxiv.org/html/2110.10315v1#S1.SS1


October's arXiv:2610.17479 reveals the discarded card on every turn. November's arXiv:2611.04339 studies an initially ordered, riffle-shuffled deck with no feedback. Neither supplies these fixed-m partial-feedback optima. Targeted searches of arXiv, Zenodo, the trureturing research index, the Demonstrandum results catalog and indexed Hexagon records surfaced no previous equivalent for m≥2. The Hexagon query API and an exhaustive citation graph could not be verified. Negative search results cannot establish priority.
https://arxiv.org/abs/2610.17479
https://arxiv.org/abs/2611.04339
https://www.trureturing.org/research
https://github.com/demonstrandum-research/artifacts/blob/main/RESULTS.md
https://hexagonmath.org/search


Formal status and replay


The source defines a policy as a function of the previous correctness bits at the current time. Word is the finite type of words having exactly the prescribed multiplicities. Marks is the full finite array of labeled uniform marks. V and W are exact rational maxima of uniform averages for these spaces.


Lean proves the following unconditional statements.


• totalIE gives the signed score identity for each policy and every finite population of worlds. The extra set K is J minus I.
• deck_probability gives the exact joint deck probability for every I,J and deterministic policy. The proof double-counts injections of J into the positions of an actual word and extends each such injection to a permutation of positions.
• selected_supersets counts selections R containing J. thin_support and thin_count prove the support restriction and the independent label factors for fixed R. occupied_count gives the exact single-label occupancy sum over subsets of prescribed slots. absolute_weights counts the sum of the absolute multiplicities over paths I for fixed J.
• group_transcript, group_score_le and grouped_marks give the adaptive blockwise OR and fine score domination. equal_block_fibers gives the multiplicity of each coarse coordinate array under an equal-fiber map. one_slot proves W(m,1)=1 for every m>0.


There are explicit hypotheses in the analytic theorems. Transfers.upper and Transfers.lower are precisely the two finite game-value comparisons proved in writing above. Given these inputs, Lean proves the supremum description, slot and deck error bounds, and convergence of the two actual sequences. The HasSum theorem additionally takes W(m,b)≤W(m,2b) from the written block argument. It proves the series for the actual values with these hypotheses.


The remaining written steps are the legality and distribution of lazy online renaming, identifying distinct ranks in the conditional product, the occupancy union and disjoint lower bounds, multiplication of these bounds, summing the signed absolute error over all q and evaluating its exponential moments. Embedding the d coarse labels into the n-label alphabet, instantiating equal consecutive blocks, averaging the proved pathwise comparison, and taking finite maxima complete the reverse comparison and dyadic monotonicity. The posterior Bellman and restricted-policy recurrences, their connection to the two-copy numerical certificate, and the external upper bound also remain written inputs.


Replay used Lean 4.19.0 and mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Save the plain-text export as Guess908.txt. Google Docs adds a UTF-8 byte-order mark. In the mathlib checkout the following commands produce the UTF-8 Lean source and check it.


python3 -c 'from pathlib import Path as P; P("Guess908.lean").write_text(P("Guess908.txt").read_text(encoding="utf-8-sig"), encoding="utf-8")'
lake env lean Guess908.lean


The #print axioms commands report only propext, Classical.choice and Quot.sound. The #eval at the end evaluates the actual two-slot, two-copy optimum to 25/16.


Independent integer replay of the lower endpoint, Python 3


def two_copy_lower(b, scale):
    scores = [0]
    prefixes = [0]
    for t in range(1, b + 1):
        prefixes.append(prefixes[-1] + scale + scores[-1])
        total = 0
        for i in range(t):
            c = 2 * (b - t + i) + 1
            total += c * scale + max(c * scores[i], 2 * prefixes[i])
        scores.append(total // (b * b))
    return scores[b]


assert two_copy_lower(4096, 10**8) == 299105007
