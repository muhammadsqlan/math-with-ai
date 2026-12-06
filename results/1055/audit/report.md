# An eighteen-day obstruction in polyamorous scheduling

Open Math 1055    |    Independent verification    |    1 December 2026


The literal 23-vertex tree in results/1055.md has maximum degree three,
maximum vertex load 5/6 and poly density 5/6. Its longest matching schedule
that meets every deadline window wholly contained in the time horizon lasts
17 days. This gives a negative answer to Biktairov et al., Question 6.1.


Replay
Download this document as plain text named Math1055.txt. Google Docs adds
a UTF-8 byte-order mark. In a Lean 4.19.0 project with mathlib v4.19.0,
the following command decodes the export and sends the source to Lean.
    python3 -c 'from pathlib import Path; print(Path("Math1055.txt").read_text(encoding="utf-8-sig"))' | lake env lean -j1 --stdin
The standalone proof below includes the derived clauses. Its replay needs no
SAT solver, certificate file or network connection once mathlib is available.
The final declaration is Audit.counterexample. Lean reports propext,
Classical.choice and Quot.sound as its complete axiom list.


Graph
The vertices are 0 through 22. Edge i joins parent(i) to i+1, and the arrays
parent and period below are indexed from zero. Every parent is smaller than
the child. The 22 edges successively attach 22 new leaves to the initial
vertex. Ten vertices have degree one, five have degree two and eight have
degree three. The four internal types have periods (2,3), (2,4,12), (3,3,6)
and (3,4,4). Each has load 5/6. Leaves have load 1/4, 1/6 or 1/12.


Direct scheduling proof
Use integer days for a putative periodic schedule. An arm has period-3 edge
A = xy, period-2 edge P = yz and edges D, F at z of periods 4 and 12.
Every day at y is occupied by A or P. If a day were idle, P would occupy
its two neighbors and A would miss the whole three-day window. Whenever F
occurs at t, P is absent there and present at t-1 and t+1. D is excluded
through those three days, so the two adjoining four-day windows force D at
t-2 and t+2. Hence A occurs at t-2,t,t+2.


At each of the two centers, the two arms have edges A and B of period 3
and the remaining edge C has period 6. An F occurrence in either arm forces
a five-day alternating pattern, with that arm's edge at the ends and center.
Thus C occurs at t-3 and t+3. An event at t+1 through t+5 would exclude C
at t+3. Simultaneous events would require A and B on the same day. Every
12 consecutive days must contain each kind of event and can contain at
most two. Each kind therefore occurs once per 12 days. Sliding the window
by one proves 12-periodicity, and the two phases must differ by six.


Relative to a left event at zero, the center word is
    A B A C B A B A B C A B .
The left D is eligible only at residues 2,5,7,10 mod 12. Omitting one of
these opportunities makes two neighboring gaps coalesce into a gap of at
least five. D takes all four opportunities. At root 0 the corresponding
two D edges consume eight slots in every 12 days, regardless of their
phases. The third edge, of period 3, needs the remaining four slots.
Partitioning a 12-day interval into four triples shows that every triple
has exactly one occurrence of that edge. The root arm's F forces two
occurrences two days apart. This contradicts the triple condition.


Density
The ten maximal matchings in colors contain each edge e exactly 12/p(e)
times, counting repeated colors. For any nonnegative dual weights z summing
to one, their ten scores sum to 12, where the score of M is the sum over
e in M of z(e)p(e). Some maximal matching has score at least 6/5.
Conversely, put weights 2/5, 3/10 and 3/10 on root edges 0, 4 and 13 and
zero elsewhere. Any matching has score at most 6/5. Taking the reciprocal
of the maximum matching score and maximizing over z gives exactly 5/6,
as in Definition 4.4 of Biktairov et al. In the unit-time primal, each
color may be given weight 1/10. In the rescaled fractional cover the
corresponding weight is 1/12.


Finite proof and scope
Legal requires a matching on every day and service in every fully contained
window of p(e) days. For 18 days there are 396 Boolean variables and 823
clauses. Number variable (t,e) by 1+22*t+e. Emit a negative binary clause
for each conflicting pair in day, vertex and ascending edge-pair order.
Then emit the positive sliding windows in edge and increasing start order.
Using standard DIMACS with one space between numbers and LF after each
line, the SHA-256 digests are
18 days  8b88e1b827db61df566d8890db451f5e53029edf4620512eb7803c38dd31cb52
48 days  ba86a8440c626a282ff8d09618f734cb9b588bd07f6eba7efcdae9e1e146609a
The 48-day encoding reproduces 1,056 variables and 2,353 clauses. CaDiCaL
2.1.2 supplied reverse-unit-propagation hints. Each input clause used here
is proved directly from Legal, and each used deduction is translated into
a Lean implication below. Audit.yes17 checks the explicit 17 daily masks.
Restriction proves the precise cutoff and excludes arbitrary one-sided and
two-sided schedules, including every positive period.


TreeOn formalizes connected acyclic graphs by successive attachment of a
fresh leaf. Matching tests endpoint disjointness, and Maximal tests that
every edge outside a list conflicts with a listed edge. Matching also rules
out duplicate edges. The sum-one and nonnegativity conditions on z imply
the individual upper bound z(e) <= 1 used in the paper. DualValue takes
the reciprocal of a maximizing matching's score. These identify the Lean
definitions with the conventional graph and LP definitions. The direct
temporal argument and the priority audit are written parts of this report.


Literature
Biktairov et al. ask the inclusive endpoint question and prove the general
1/4 guarantee. Their bipartite hardness gadgets already force phases, but
include vertices of load 1. The use of multigraph edge coloring and the
fractional matching relaxation also predates this example.
https://arxiv.org/pdf/2411.06292#page=29


Gasieniec, Smith and Wild introduced poly scheduling, its star specialization
and the original threshold problem. The classical (2,3,M) obstruction has
load 5/6 + 1/M. Kawamura's positive 5/6 theorem applies to a single server.
https://doi.org/10.4230/LIPIcs.FUN.2024.15
https://doi.org/10.1073/pnas.2530214123


Mendoza-Cadena et al., Theorem 4.3 and Corollary 2.3, prove low-density
obstructions for general set systems. In their k-subset construction, for
k >= 2 one can choose A and B meeting only in 1 and a third k-set meeting
each away from 1 and omitting 1. The three tasks are pairwise compatible
without being jointly compatible. A family of matchings has joint
compatibility whenever its edges are pairwise compatible.
https://doi.org/10.4230/LIPIcs.ICALP.2026.142


Jones and Modiano describe pinwheel coloring on a conflict graph. Taking
the conflict graph to be the line graph of this tree gives the same
scheduling model. Their Theorem 6 is a problem generalization and their
weighted-coloring method provides schedules for a sufficient condition.
Agarwal's matching-scheduling preprint was withdrawn on 2 November 2026
after failure of the algorithmic heat bound. Kanellopoulos et al.'s
finite k-Visits variant uses a single server and a fixed number of visits.
https://arxiv.org/pdf/2604.17493#page=10
https://arxiv.org/abs/2609.10641v3
https://arxiv.org/abs/2604.16030v7


I found no earlier exact equivalent in the primary papers, arXiv full-text
searches, forward/search references, or indexed results from Zenodo, HAL,
OSF, Figshare and GitHub. Direct parameterized archive queries and the
full text of Benjamin Smith's Liverpool thesis were unavailable in this
audit. Priority remains provisional. This witness addresses equality at
5/6. The strict-below threshold and minimum counterexample size remain
outside the proved conclusions.
https://livrepository.liverpool.ac.uk/3194461/
