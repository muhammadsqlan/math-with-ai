/-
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
-/
import Std
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
set_option Elab.async false
namespace Audit
abbrev Edge := Fin 22
abbrev Schedule := Nat → Edge → Prop
def parent (e : Edge) : Nat := ([0,1,2,2,0,5,5,7,8,8,10,11,11,0,14,14,16,17,17,19,20,20] : List Nat)[e.val]!
def child (e : Edge) : Nat := e.val + 1
def period (e : Edge) : Nat := ([3,2,4,12,4,12,2,3,6,3,2,4,12,4,12,2,3,6,3,2,4,12] : List Nat)[e.val]!
def inc (e : Edge) (v : Nat) : Bool := parent e == v || child e == v
def clash (e f : Edge) : Bool := e != f && (inc e (parent f) || inc e (child f))
structure Legal (len : Nat) (s : Schedule) : Prop where
  matching : ∀ t : Fin len, ∀ e f : Edge, clash e f → s t e → s t f → False
  cover : ∀ t : Fin len, ∀ e : Edge, t.val + period e ≤ len →
    ∃ k : Fin (period e), s (t.val + k.val) e
def Always (s : Schedule) : Prop :=
  (∀ t e f, clash e f → s t e → s t f → False) ∧
  (∀ t e, ∃ k : Fin (period e), s (t + k.val) e)
def A (s : Schedule) (i : Nat) := s ((i-1)/22) ⟨(i-1)%22, Nat.mod_lt _ (by decide)⟩
def Reject (q : Nat → Prop) : Nat → Nat → Prop
  | 0, _ => False
  | n+1, t => (¬ q t) → Reject q n (t+1)
theorem rejectOfHit {q : Nat → Prop} (n t : Nat)
    (w : ∃ k : Fin n, q (t + k.val)) : Reject q n t := by
  induction n generalizing t with
  | zero => obtain ⟨k, _⟩ := w; exact Fin.elim0 k
  | succ n ih =>
    intro no
    obtain ⟨⟨k, hk⟩, h⟩ := w
    cases k with
    | zero => exact (no (by simpa using h)).elim
    | succ k =>
      exact ih (t+1) ⟨⟨k, by omega⟩, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h⟩
section
variable {s : Schedule} (h : Legal 18 s)
include h
-- Each derived clause is a theorem of propositional logic.
theorem c5 : (A s 2) → (A s 3) → False :=
  h.matching 0 1 2 (by decide)
theorem c6 : (A s 2) → (A s 4) → False :=
  h.matching 0 1 3 (by decide)
theorem c11 : (A s 7) → (A s 8) → False :=
  h.matching 0 6 7 (by decide)
theorem c15 : (A s 10) → (A s 11) → False :=
  h.matching 0 9 10 (by decide)
theorem c16 : (A s 11) → (A s 12) → False :=
  h.matching 0 10 11 (by decide)
theorem c17 : (A s 11) → (A s 13) → False :=
  h.matching 0 10 12 (by decide)
theorem c22 : (A s 16) → (A s 17) → False :=
  h.matching 0 15 16 (by decide)
theorem c26 : (A s 19) → (A s 20) → False :=
  h.matching 0 18 19 (by decide)
theorem c27 : (A s 20) → (A s 21) → False :=
  h.matching 0 19 20 (by decide)
theorem c28 : (A s 20) → (A s 22) → False :=
  h.matching 0 19 21 (by decide)
theorem c33 : (A s 23) → (A s 24) → False :=
  h.matching 1 0 1 (by decide)
theorem c34 : (A s 24) → (A s 25) → False :=
  h.matching 1 1 2 (by decide)
theorem c35 : (A s 24) → (A s 26) → False :=
  h.matching 1 1 3 (by decide)
theorem c36 : (A s 25) → (A s 26) → False :=
  h.matching 1 2 3 (by decide)
theorem c38 : (A s 27) → (A s 29) → False :=
  h.matching 1 4 6 (by decide)
theorem c40 : (A s 29) → (A s 30) → False :=
  h.matching 1 6 7 (by decide)
theorem c41 : (A s 30) → (A s 31) → False :=
  h.matching 1 7 8 (by decide)
theorem c42 : (A s 30) → (A s 32) → False :=
  h.matching 1 7 9 (by decide)
theorem c43 : (A s 31) → (A s 32) → False :=
  h.matching 1 8 9 (by decide)
theorem c44 : (A s 32) → (A s 33) → False :=
  h.matching 1 9 10 (by decide)
theorem c45 : (A s 33) → (A s 34) → False :=
  h.matching 1 10 11 (by decide)
theorem c46 : (A s 33) → (A s 35) → False :=
  h.matching 1 10 12 (by decide)
theorem c47 : (A s 34) → (A s 35) → False :=
  h.matching 1 11 12 (by decide)
theorem c49 : (A s 36) → (A s 38) → False :=
  h.matching 1 13 15 (by decide)
theorem c50 : (A s 37) → (A s 38) → False :=
  h.matching 1 14 15 (by decide)
theorem c51 : (A s 38) → (A s 39) → False :=
  h.matching 1 15 16 (by decide)
theorem c52 : (A s 39) → (A s 40) → False :=
  h.matching 1 16 17 (by decide)
theorem c54 : (A s 40) → (A s 41) → False :=
  h.matching 1 17 18 (by decide)
theorem c55 : (A s 41) → (A s 42) → False :=
  h.matching 1 18 19 (by decide)
theorem c56 : (A s 42) → (A s 43) → False :=
  h.matching 1 19 20 (by decide)
theorem c57 : (A s 42) → (A s 44) → False :=
  h.matching 1 19 21 (by decide)
theorem c58 : (A s 43) → (A s 44) → False :=
  h.matching 1 20 21 (by decide)
theorem c59 : (A s 45) → (A s 49) → False :=
  h.matching 2 0 4 (by decide)
theorem c62 : (A s 45) → (A s 46) → False :=
  h.matching 2 0 1 (by decide)
theorem c63 : (A s 46) → (A s 47) → False :=
  h.matching 2 1 2 (by decide)
theorem c64 : (A s 46) → (A s 48) → False :=
  h.matching 2 1 3 (by decide)
theorem c65 : (A s 47) → (A s 48) → False :=
  h.matching 2 2 3 (by decide)
theorem c67 : (A s 49) → (A s 51) → False :=
  h.matching 2 4 6 (by decide)
theorem c69 : (A s 51) → (A s 52) → False :=
  h.matching 2 6 7 (by decide)
theorem c70 : (A s 52) → (A s 53) → False :=
  h.matching 2 7 8 (by decide)
theorem c71 : (A s 52) → (A s 54) → False :=
  h.matching 2 7 9 (by decide)
theorem c72 : (A s 53) → (A s 54) → False :=
  h.matching 2 8 9 (by decide)
theorem c73 : (A s 54) → (A s 55) → False :=
  h.matching 2 9 10 (by decide)
theorem c74 : (A s 55) → (A s 56) → False :=
  h.matching 2 10 11 (by decide)
theorem c75 : (A s 55) → (A s 57) → False :=
  h.matching 2 10 12 (by decide)
theorem c76 : (A s 56) → (A s 57) → False :=
  h.matching 2 11 12 (by decide)
theorem c77 : (A s 58) → (A s 59) → False :=
  h.matching 2 13 14 (by decide)
theorem c78 : (A s 58) → (A s 60) → False :=
  h.matching 2 13 15 (by decide)
theorem c79 : (A s 59) → (A s 60) → False :=
  h.matching 2 14 15 (by decide)
theorem c80 : (A s 60) → (A s 61) → False :=
  h.matching 2 15 16 (by decide)
theorem c81 : (A s 61) → (A s 62) → False :=
  h.matching 2 16 17 (by decide)
theorem c82 : (A s 61) → (A s 63) → False :=
  h.matching 2 16 18 (by decide)
theorem c83 : (A s 62) → (A s 63) → False :=
  h.matching 2 17 18 (by decide)
theorem c84 : (A s 63) → (A s 64) → False :=
  h.matching 2 18 19 (by decide)
theorem c85 : (A s 64) → (A s 65) → False :=
  h.matching 2 19 20 (by decide)
theorem c86 : (A s 64) → (A s 66) → False :=
  h.matching 2 19 21 (by decide)
theorem c87 : (A s 65) → (A s 66) → False :=
  h.matching 2 20 21 (by decide)
theorem c88 : (A s 67) → (A s 71) → False :=
  h.matching 3 0 4 (by decide)
theorem c89 : (A s 67) → (A s 80) → False :=
  h.matching 3 0 13 (by decide)
theorem c90 : (A s 71) → (A s 80) → False :=
  h.matching 3 4 13 (by decide)
theorem c91 : (A s 67) → (A s 68) → False :=
  h.matching 3 0 1 (by decide)
theorem c92 : (A s 68) → (A s 69) → False :=
  h.matching 3 1 2 (by decide)
theorem c93 : (A s 68) → (A s 70) → False :=
  h.matching 3 1 3 (by decide)
theorem c94 : (A s 69) → (A s 70) → False :=
  h.matching 3 2 3 (by decide)
theorem c96 : (A s 71) → (A s 73) → False :=
  h.matching 3 4 6 (by decide)
theorem c98 : (A s 73) → (A s 74) → False :=
  h.matching 3 6 7 (by decide)
theorem c99 : (A s 74) → (A s 75) → False :=
  h.matching 3 7 8 (by decide)
theorem c100 : (A s 74) → (A s 76) → False :=
  h.matching 3 7 9 (by decide)
theorem c101 : (A s 75) → (A s 76) → False :=
  h.matching 3 8 9 (by decide)
theorem c102 : (A s 76) → (A s 77) → False :=
  h.matching 3 9 10 (by decide)
theorem c103 : (A s 77) → (A s 78) → False :=
  h.matching 3 10 11 (by decide)
theorem c104 : (A s 77) → (A s 79) → False :=
  h.matching 3 10 12 (by decide)
theorem c105 : (A s 78) → (A s 79) → False :=
  h.matching 3 11 12 (by decide)
theorem c106 : (A s 80) → (A s 81) → False :=
  h.matching 3 13 14 (by decide)
theorem c107 : (A s 80) → (A s 82) → False :=
  h.matching 3 13 15 (by decide)
theorem c108 : (A s 81) → (A s 82) → False :=
  h.matching 3 14 15 (by decide)
theorem c109 : (A s 82) → (A s 83) → False :=
  h.matching 3 15 16 (by decide)
theorem c110 : (A s 83) → (A s 84) → False :=
  h.matching 3 16 17 (by decide)
theorem c111 : (A s 83) → (A s 85) → False :=
  h.matching 3 16 18 (by decide)
theorem c112 : (A s 84) → (A s 85) → False :=
  h.matching 3 17 18 (by decide)
theorem c113 : (A s 85) → (A s 86) → False :=
  h.matching 3 18 19 (by decide)
theorem c114 : (A s 86) → (A s 87) → False :=
  h.matching 3 19 20 (by decide)
theorem c115 : (A s 86) → (A s 88) → False :=
  h.matching 3 19 21 (by decide)
theorem c116 : (A s 87) → (A s 88) → False :=
  h.matching 3 20 21 (by decide)
theorem c117 : (A s 89) → (A s 93) → False :=
  h.matching 4 0 4 (by decide)
theorem c118 : (A s 89) → (A s 102) → False :=
  h.matching 4 0 13 (by decide)
theorem c119 : (A s 93) → (A s 102) → False :=
  h.matching 4 4 13 (by decide)
theorem c120 : (A s 89) → (A s 90) → False :=
  h.matching 4 0 1 (by decide)
theorem c121 : (A s 90) → (A s 91) → False :=
  h.matching 4 1 2 (by decide)
theorem c122 : (A s 90) → (A s 92) → False :=
  h.matching 4 1 3 (by decide)
theorem c123 : (A s 91) → (A s 92) → False :=
  h.matching 4 2 3 (by decide)
theorem c125 : (A s 93) → (A s 95) → False :=
  h.matching 4 4 6 (by decide)
theorem c127 : (A s 95) → (A s 96) → False :=
  h.matching 4 6 7 (by decide)
theorem c128 : (A s 96) → (A s 97) → False :=
  h.matching 4 7 8 (by decide)
theorem c129 : (A s 96) → (A s 98) → False :=
  h.matching 4 7 9 (by decide)
theorem c130 : (A s 97) → (A s 98) → False :=
  h.matching 4 8 9 (by decide)
theorem c131 : (A s 98) → (A s 99) → False :=
  h.matching 4 9 10 (by decide)
theorem c132 : (A s 99) → (A s 100) → False :=
  h.matching 4 10 11 (by decide)
theorem c133 : (A s 99) → (A s 101) → False :=
  h.matching 4 10 12 (by decide)
theorem c134 : (A s 100) → (A s 101) → False :=
  h.matching 4 11 12 (by decide)
theorem c135 : (A s 102) → (A s 103) → False :=
  h.matching 4 13 14 (by decide)
theorem c136 : (A s 102) → (A s 104) → False :=
  h.matching 4 13 15 (by decide)
theorem c137 : (A s 103) → (A s 104) → False :=
  h.matching 4 14 15 (by decide)
theorem c138 : (A s 104) → (A s 105) → False :=
  h.matching 4 15 16 (by decide)
theorem c139 : (A s 105) → (A s 106) → False :=
  h.matching 4 16 17 (by decide)
theorem c140 : (A s 105) → (A s 107) → False :=
  h.matching 4 16 18 (by decide)
theorem c141 : (A s 106) → (A s 107) → False :=
  h.matching 4 17 18 (by decide)
theorem c142 : (A s 107) → (A s 108) → False :=
  h.matching 4 18 19 (by decide)
theorem c143 : (A s 108) → (A s 109) → False :=
  h.matching 4 19 20 (by decide)
theorem c144 : (A s 108) → (A s 110) → False :=
  h.matching 4 19 21 (by decide)
theorem c145 : (A s 109) → (A s 110) → False :=
  h.matching 4 20 21 (by decide)
theorem c146 : (A s 111) → (A s 115) → False :=
  h.matching 5 0 4 (by decide)
theorem c147 : (A s 111) → (A s 124) → False :=
  h.matching 5 0 13 (by decide)
theorem c148 : (A s 115) → (A s 124) → False :=
  h.matching 5 4 13 (by decide)
theorem c149 : (A s 111) → (A s 112) → False :=
  h.matching 5 0 1 (by decide)
theorem c150 : (A s 112) → (A s 113) → False :=
  h.matching 5 1 2 (by decide)
theorem c151 : (A s 112) → (A s 114) → False :=
  h.matching 5 1 3 (by decide)
theorem c152 : (A s 113) → (A s 114) → False :=
  h.matching 5 2 3 (by decide)
theorem c154 : (A s 115) → (A s 117) → False :=
  h.matching 5 4 6 (by decide)
theorem c156 : (A s 117) → (A s 118) → False :=
  h.matching 5 6 7 (by decide)
theorem c157 : (A s 118) → (A s 119) → False :=
  h.matching 5 7 8 (by decide)
theorem c158 : (A s 118) → (A s 120) → False :=
  h.matching 5 7 9 (by decide)
theorem c159 : (A s 119) → (A s 120) → False :=
  h.matching 5 8 9 (by decide)
theorem c160 : (A s 120) → (A s 121) → False :=
  h.matching 5 9 10 (by decide)
theorem c161 : (A s 121) → (A s 122) → False :=
  h.matching 5 10 11 (by decide)
theorem c162 : (A s 121) → (A s 123) → False :=
  h.matching 5 10 12 (by decide)
theorem c163 : (A s 122) → (A s 123) → False :=
  h.matching 5 11 12 (by decide)
theorem c164 : (A s 124) → (A s 125) → False :=
  h.matching 5 13 14 (by decide)
theorem c165 : (A s 124) → (A s 126) → False :=
  h.matching 5 13 15 (by decide)
theorem c166 : (A s 125) → (A s 126) → False :=
  h.matching 5 14 15 (by decide)
theorem c167 : (A s 126) → (A s 127) → False :=
  h.matching 5 15 16 (by decide)
theorem c168 : (A s 127) → (A s 128) → False :=
  h.matching 5 16 17 (by decide)
theorem c169 : (A s 127) → (A s 129) → False :=
  h.matching 5 16 18 (by decide)
theorem c170 : (A s 128) → (A s 129) → False :=
  h.matching 5 17 18 (by decide)
theorem c171 : (A s 129) → (A s 130) → False :=
  h.matching 5 18 19 (by decide)
theorem c172 : (A s 130) → (A s 131) → False :=
  h.matching 5 19 20 (by decide)
theorem c173 : (A s 130) → (A s 132) → False :=
  h.matching 5 19 21 (by decide)
theorem c174 : (A s 131) → (A s 132) → False :=
  h.matching 5 20 21 (by decide)
theorem c175 : (A s 133) → (A s 137) → False :=
  h.matching 6 0 4 (by decide)
theorem c176 : (A s 133) → (A s 146) → False :=
  h.matching 6 0 13 (by decide)
theorem c177 : (A s 137) → (A s 146) → False :=
  h.matching 6 4 13 (by decide)
theorem c178 : (A s 133) → (A s 134) → False :=
  h.matching 6 0 1 (by decide)
theorem c179 : (A s 134) → (A s 135) → False :=
  h.matching 6 1 2 (by decide)
theorem c180 : (A s 134) → (A s 136) → False :=
  h.matching 6 1 3 (by decide)
theorem c181 : (A s 135) → (A s 136) → False :=
  h.matching 6 2 3 (by decide)
theorem c183 : (A s 137) → (A s 139) → False :=
  h.matching 6 4 6 (by decide)
theorem c185 : (A s 139) → (A s 140) → False :=
  h.matching 6 6 7 (by decide)
theorem c186 : (A s 140) → (A s 141) → False :=
  h.matching 6 7 8 (by decide)
theorem c187 : (A s 140) → (A s 142) → False :=
  h.matching 6 7 9 (by decide)
theorem c188 : (A s 141) → (A s 142) → False :=
  h.matching 6 8 9 (by decide)
theorem c189 : (A s 142) → (A s 143) → False :=
  h.matching 6 9 10 (by decide)
theorem c190 : (A s 143) → (A s 144) → False :=
  h.matching 6 10 11 (by decide)
theorem c191 : (A s 143) → (A s 145) → False :=
  h.matching 6 10 12 (by decide)
theorem c192 : (A s 144) → (A s 145) → False :=
  h.matching 6 11 12 (by decide)
theorem c193 : (A s 146) → (A s 147) → False :=
  h.matching 6 13 14 (by decide)
theorem c194 : (A s 146) → (A s 148) → False :=
  h.matching 6 13 15 (by decide)
theorem c195 : (A s 147) → (A s 148) → False :=
  h.matching 6 14 15 (by decide)
theorem c196 : (A s 148) → (A s 149) → False :=
  h.matching 6 15 16 (by decide)
theorem c197 : (A s 149) → (A s 150) → False :=
  h.matching 6 16 17 (by decide)
theorem c198 : (A s 149) → (A s 151) → False :=
  h.matching 6 16 18 (by decide)
theorem c199 : (A s 150) → (A s 151) → False :=
  h.matching 6 17 18 (by decide)
theorem c200 : (A s 151) → (A s 152) → False :=
  h.matching 6 18 19 (by decide)
theorem c201 : (A s 152) → (A s 153) → False :=
  h.matching 6 19 20 (by decide)
theorem c202 : (A s 152) → (A s 154) → False :=
  h.matching 6 19 21 (by decide)
theorem c203 : (A s 153) → (A s 154) → False :=
  h.matching 6 20 21 (by decide)
theorem c204 : (A s 155) → (A s 159) → False :=
  h.matching 7 0 4 (by decide)
theorem c205 : (A s 155) → (A s 168) → False :=
  h.matching 7 0 13 (by decide)
theorem c206 : (A s 159) → (A s 168) → False :=
  h.matching 7 4 13 (by decide)
theorem c207 : (A s 155) → (A s 156) → False :=
  h.matching 7 0 1 (by decide)
theorem c208 : (A s 156) → (A s 157) → False :=
  h.matching 7 1 2 (by decide)
theorem c209 : (A s 156) → (A s 158) → False :=
  h.matching 7 1 3 (by decide)
theorem c210 : (A s 157) → (A s 158) → False :=
  h.matching 7 2 3 (by decide)
theorem c212 : (A s 159) → (A s 161) → False :=
  h.matching 7 4 6 (by decide)
theorem c214 : (A s 161) → (A s 162) → False :=
  h.matching 7 6 7 (by decide)
theorem c215 : (A s 162) → (A s 163) → False :=
  h.matching 7 7 8 (by decide)
theorem c216 : (A s 162) → (A s 164) → False :=
  h.matching 7 7 9 (by decide)
theorem c217 : (A s 163) → (A s 164) → False :=
  h.matching 7 8 9 (by decide)
theorem c218 : (A s 164) → (A s 165) → False :=
  h.matching 7 9 10 (by decide)
theorem c219 : (A s 165) → (A s 166) → False :=
  h.matching 7 10 11 (by decide)
theorem c220 : (A s 165) → (A s 167) → False :=
  h.matching 7 10 12 (by decide)
theorem c221 : (A s 166) → (A s 167) → False :=
  h.matching 7 11 12 (by decide)
theorem c222 : (A s 168) → (A s 169) → False :=
  h.matching 7 13 14 (by decide)
theorem c223 : (A s 168) → (A s 170) → False :=
  h.matching 7 13 15 (by decide)
theorem c224 : (A s 169) → (A s 170) → False :=
  h.matching 7 14 15 (by decide)
theorem c225 : (A s 170) → (A s 171) → False :=
  h.matching 7 15 16 (by decide)
theorem c226 : (A s 171) → (A s 172) → False :=
  h.matching 7 16 17 (by decide)
theorem c227 : (A s 171) → (A s 173) → False :=
  h.matching 7 16 18 (by decide)
theorem c228 : (A s 172) → (A s 173) → False :=
  h.matching 7 17 18 (by decide)
theorem c229 : (A s 173) → (A s 174) → False :=
  h.matching 7 18 19 (by decide)
theorem c230 : (A s 174) → (A s 175) → False :=
  h.matching 7 19 20 (by decide)
theorem c231 : (A s 174) → (A s 176) → False :=
  h.matching 7 19 21 (by decide)
theorem c232 : (A s 175) → (A s 176) → False :=
  h.matching 7 20 21 (by decide)
theorem c233 : (A s 177) → (A s 181) → False :=
  h.matching 8 0 4 (by decide)
theorem c234 : (A s 177) → (A s 190) → False :=
  h.matching 8 0 13 (by decide)
theorem c235 : (A s 181) → (A s 190) → False :=
  h.matching 8 4 13 (by decide)
theorem c236 : (A s 177) → (A s 178) → False :=
  h.matching 8 0 1 (by decide)
theorem c237 : (A s 178) → (A s 179) → False :=
  h.matching 8 1 2 (by decide)
theorem c238 : (A s 178) → (A s 180) → False :=
  h.matching 8 1 3 (by decide)
theorem c239 : (A s 179) → (A s 180) → False :=
  h.matching 8 2 3 (by decide)
theorem c241 : (A s 181) → (A s 183) → False :=
  h.matching 8 4 6 (by decide)
theorem c243 : (A s 183) → (A s 184) → False :=
  h.matching 8 6 7 (by decide)
theorem c244 : (A s 184) → (A s 185) → False :=
  h.matching 8 7 8 (by decide)
theorem c245 : (A s 184) → (A s 186) → False :=
  h.matching 8 7 9 (by decide)
theorem c246 : (A s 185) → (A s 186) → False :=
  h.matching 8 8 9 (by decide)
theorem c247 : (A s 186) → (A s 187) → False :=
  h.matching 8 9 10 (by decide)
theorem c248 : (A s 187) → (A s 188) → False :=
  h.matching 8 10 11 (by decide)
theorem c249 : (A s 187) → (A s 189) → False :=
  h.matching 8 10 12 (by decide)
theorem c250 : (A s 188) → (A s 189) → False :=
  h.matching 8 11 12 (by decide)
theorem c251 : (A s 190) → (A s 191) → False :=
  h.matching 8 13 14 (by decide)
theorem c252 : (A s 190) → (A s 192) → False :=
  h.matching 8 13 15 (by decide)
theorem c253 : (A s 191) → (A s 192) → False :=
  h.matching 8 14 15 (by decide)
theorem c254 : (A s 192) → (A s 193) → False :=
  h.matching 8 15 16 (by decide)
theorem c255 : (A s 193) → (A s 194) → False :=
  h.matching 8 16 17 (by decide)
theorem c256 : (A s 193) → (A s 195) → False :=
  h.matching 8 16 18 (by decide)
theorem c257 : (A s 194) → (A s 195) → False :=
  h.matching 8 17 18 (by decide)
theorem c258 : (A s 195) → (A s 196) → False :=
  h.matching 8 18 19 (by decide)
theorem c259 : (A s 196) → (A s 197) → False :=
  h.matching 8 19 20 (by decide)
theorem c260 : (A s 196) → (A s 198) → False :=
  h.matching 8 19 21 (by decide)
theorem c261 : (A s 197) → (A s 198) → False :=
  h.matching 8 20 21 (by decide)
theorem c262 : (A s 199) → (A s 203) → False :=
  h.matching 9 0 4 (by decide)
theorem c263 : (A s 199) → (A s 212) → False :=
  h.matching 9 0 13 (by decide)
theorem c264 : (A s 203) → (A s 212) → False :=
  h.matching 9 4 13 (by decide)
theorem c265 : (A s 199) → (A s 200) → False :=
  h.matching 9 0 1 (by decide)
theorem c266 : (A s 200) → (A s 201) → False :=
  h.matching 9 1 2 (by decide)
theorem c267 : (A s 200) → (A s 202) → False :=
  h.matching 9 1 3 (by decide)
theorem c268 : (A s 201) → (A s 202) → False :=
  h.matching 9 2 3 (by decide)
theorem c270 : (A s 203) → (A s 205) → False :=
  h.matching 9 4 6 (by decide)
theorem c272 : (A s 205) → (A s 206) → False :=
  h.matching 9 6 7 (by decide)
theorem c273 : (A s 206) → (A s 207) → False :=
  h.matching 9 7 8 (by decide)
theorem c274 : (A s 206) → (A s 208) → False :=
  h.matching 9 7 9 (by decide)
theorem c275 : (A s 207) → (A s 208) → False :=
  h.matching 9 8 9 (by decide)
theorem c276 : (A s 208) → (A s 209) → False :=
  h.matching 9 9 10 (by decide)
theorem c277 : (A s 209) → (A s 210) → False :=
  h.matching 9 10 11 (by decide)
theorem c278 : (A s 209) → (A s 211) → False :=
  h.matching 9 10 12 (by decide)
theorem c279 : (A s 210) → (A s 211) → False :=
  h.matching 9 11 12 (by decide)
theorem c280 : (A s 212) → (A s 213) → False :=
  h.matching 9 13 14 (by decide)
theorem c281 : (A s 212) → (A s 214) → False :=
  h.matching 9 13 15 (by decide)
theorem c282 : (A s 213) → (A s 214) → False :=
  h.matching 9 14 15 (by decide)
theorem c283 : (A s 214) → (A s 215) → False :=
  h.matching 9 15 16 (by decide)
theorem c284 : (A s 215) → (A s 216) → False :=
  h.matching 9 16 17 (by decide)
theorem c285 : (A s 215) → (A s 217) → False :=
  h.matching 9 16 18 (by decide)
theorem c286 : (A s 216) → (A s 217) → False :=
  h.matching 9 17 18 (by decide)
theorem c287 : (A s 217) → (A s 218) → False :=
  h.matching 9 18 19 (by decide)
theorem c288 : (A s 218) → (A s 219) → False :=
  h.matching 9 19 20 (by decide)
theorem c289 : (A s 218) → (A s 220) → False :=
  h.matching 9 19 21 (by decide)
theorem c290 : (A s 219) → (A s 220) → False :=
  h.matching 9 20 21 (by decide)
theorem c291 : (A s 221) → (A s 225) → False :=
  h.matching 10 0 4 (by decide)
theorem c292 : (A s 221) → (A s 234) → False :=
  h.matching 10 0 13 (by decide)
theorem c293 : (A s 225) → (A s 234) → False :=
  h.matching 10 4 13 (by decide)
theorem c294 : (A s 221) → (A s 222) → False :=
  h.matching 10 0 1 (by decide)
theorem c295 : (A s 222) → (A s 223) → False :=
  h.matching 10 1 2 (by decide)
theorem c296 : (A s 222) → (A s 224) → False :=
  h.matching 10 1 3 (by decide)
theorem c297 : (A s 223) → (A s 224) → False :=
  h.matching 10 2 3 (by decide)
theorem c299 : (A s 225) → (A s 227) → False :=
  h.matching 10 4 6 (by decide)
theorem c301 : (A s 227) → (A s 228) → False :=
  h.matching 10 6 7 (by decide)
theorem c302 : (A s 228) → (A s 229) → False :=
  h.matching 10 7 8 (by decide)
theorem c303 : (A s 228) → (A s 230) → False :=
  h.matching 10 7 9 (by decide)
theorem c304 : (A s 229) → (A s 230) → False :=
  h.matching 10 8 9 (by decide)
theorem c305 : (A s 230) → (A s 231) → False :=
  h.matching 10 9 10 (by decide)
theorem c306 : (A s 231) → (A s 232) → False :=
  h.matching 10 10 11 (by decide)
theorem c307 : (A s 231) → (A s 233) → False :=
  h.matching 10 10 12 (by decide)
theorem c308 : (A s 232) → (A s 233) → False :=
  h.matching 10 11 12 (by decide)
theorem c309 : (A s 234) → (A s 235) → False :=
  h.matching 10 13 14 (by decide)
theorem c310 : (A s 234) → (A s 236) → False :=
  h.matching 10 13 15 (by decide)
theorem c311 : (A s 235) → (A s 236) → False :=
  h.matching 10 14 15 (by decide)
theorem c312 : (A s 236) → (A s 237) → False :=
  h.matching 10 15 16 (by decide)
theorem c313 : (A s 237) → (A s 238) → False :=
  h.matching 10 16 17 (by decide)
theorem c314 : (A s 237) → (A s 239) → False :=
  h.matching 10 16 18 (by decide)
theorem c315 : (A s 238) → (A s 239) → False :=
  h.matching 10 17 18 (by decide)
theorem c316 : (A s 239) → (A s 240) → False :=
  h.matching 10 18 19 (by decide)
theorem c317 : (A s 240) → (A s 241) → False :=
  h.matching 10 19 20 (by decide)
theorem c318 : (A s 240) → (A s 242) → False :=
  h.matching 10 19 21 (by decide)
theorem c319 : (A s 241) → (A s 242) → False :=
  h.matching 10 20 21 (by decide)
theorem c320 : (A s 243) → (A s 247) → False :=
  h.matching 11 0 4 (by decide)
theorem c321 : (A s 243) → (A s 256) → False :=
  h.matching 11 0 13 (by decide)
theorem c322 : (A s 247) → (A s 256) → False :=
  h.matching 11 4 13 (by decide)
theorem c323 : (A s 243) → (A s 244) → False :=
  h.matching 11 0 1 (by decide)
theorem c324 : (A s 244) → (A s 245) → False :=
  h.matching 11 1 2 (by decide)
theorem c325 : (A s 244) → (A s 246) → False :=
  h.matching 11 1 3 (by decide)
theorem c326 : (A s 245) → (A s 246) → False :=
  h.matching 11 2 3 (by decide)
theorem c328 : (A s 247) → (A s 249) → False :=
  h.matching 11 4 6 (by decide)
theorem c330 : (A s 249) → (A s 250) → False :=
  h.matching 11 6 7 (by decide)
theorem c331 : (A s 250) → (A s 251) → False :=
  h.matching 11 7 8 (by decide)
theorem c332 : (A s 250) → (A s 252) → False :=
  h.matching 11 7 9 (by decide)
theorem c333 : (A s 251) → (A s 252) → False :=
  h.matching 11 8 9 (by decide)
theorem c334 : (A s 252) → (A s 253) → False :=
  h.matching 11 9 10 (by decide)
theorem c335 : (A s 253) → (A s 254) → False :=
  h.matching 11 10 11 (by decide)
theorem c336 : (A s 253) → (A s 255) → False :=
  h.matching 11 10 12 (by decide)
theorem c337 : (A s 254) → (A s 255) → False :=
  h.matching 11 11 12 (by decide)
theorem c338 : (A s 256) → (A s 257) → False :=
  h.matching 11 13 14 (by decide)
theorem c339 : (A s 256) → (A s 258) → False :=
  h.matching 11 13 15 (by decide)
theorem c340 : (A s 257) → (A s 258) → False :=
  h.matching 11 14 15 (by decide)
theorem c341 : (A s 258) → (A s 259) → False :=
  h.matching 11 15 16 (by decide)
theorem c342 : (A s 259) → (A s 260) → False :=
  h.matching 11 16 17 (by decide)
theorem c343 : (A s 259) → (A s 261) → False :=
  h.matching 11 16 18 (by decide)
theorem c344 : (A s 260) → (A s 261) → False :=
  h.matching 11 17 18 (by decide)
theorem c345 : (A s 261) → (A s 262) → False :=
  h.matching 11 18 19 (by decide)
theorem c346 : (A s 262) → (A s 263) → False :=
  h.matching 11 19 20 (by decide)
theorem c347 : (A s 262) → (A s 264) → False :=
  h.matching 11 19 21 (by decide)
theorem c348 : (A s 263) → (A s 264) → False :=
  h.matching 11 20 21 (by decide)
theorem c349 : (A s 265) → (A s 269) → False :=
  h.matching 12 0 4 (by decide)
theorem c350 : (A s 265) → (A s 278) → False :=
  h.matching 12 0 13 (by decide)
theorem c351 : (A s 269) → (A s 278) → False :=
  h.matching 12 4 13 (by decide)
theorem c352 : (A s 265) → (A s 266) → False :=
  h.matching 12 0 1 (by decide)
theorem c353 : (A s 266) → (A s 267) → False :=
  h.matching 12 1 2 (by decide)
theorem c354 : (A s 266) → (A s 268) → False :=
  h.matching 12 1 3 (by decide)
theorem c355 : (A s 267) → (A s 268) → False :=
  h.matching 12 2 3 (by decide)
theorem c357 : (A s 269) → (A s 271) → False :=
  h.matching 12 4 6 (by decide)
theorem c359 : (A s 271) → (A s 272) → False :=
  h.matching 12 6 7 (by decide)
theorem c360 : (A s 272) → (A s 273) → False :=
  h.matching 12 7 8 (by decide)
theorem c361 : (A s 272) → (A s 274) → False :=
  h.matching 12 7 9 (by decide)
theorem c362 : (A s 273) → (A s 274) → False :=
  h.matching 12 8 9 (by decide)
theorem c363 : (A s 274) → (A s 275) → False :=
  h.matching 12 9 10 (by decide)
theorem c364 : (A s 275) → (A s 276) → False :=
  h.matching 12 10 11 (by decide)
theorem c365 : (A s 275) → (A s 277) → False :=
  h.matching 12 10 12 (by decide)
theorem c366 : (A s 276) → (A s 277) → False :=
  h.matching 12 11 12 (by decide)
theorem c367 : (A s 278) → (A s 279) → False :=
  h.matching 12 13 14 (by decide)
theorem c368 : (A s 278) → (A s 280) → False :=
  h.matching 12 13 15 (by decide)
theorem c369 : (A s 279) → (A s 280) → False :=
  h.matching 12 14 15 (by decide)
theorem c370 : (A s 280) → (A s 281) → False :=
  h.matching 12 15 16 (by decide)
theorem c371 : (A s 281) → (A s 282) → False :=
  h.matching 12 16 17 (by decide)
theorem c372 : (A s 281) → (A s 283) → False :=
  h.matching 12 16 18 (by decide)
theorem c373 : (A s 282) → (A s 283) → False :=
  h.matching 12 17 18 (by decide)
theorem c374 : (A s 283) → (A s 284) → False :=
  h.matching 12 18 19 (by decide)
theorem c375 : (A s 284) → (A s 285) → False :=
  h.matching 12 19 20 (by decide)
theorem c376 : (A s 284) → (A s 286) → False :=
  h.matching 12 19 21 (by decide)
theorem c377 : (A s 285) → (A s 286) → False :=
  h.matching 12 20 21 (by decide)
theorem c378 : (A s 287) → (A s 291) → False :=
  h.matching 13 0 4 (by decide)
theorem c379 : (A s 287) → (A s 300) → False :=
  h.matching 13 0 13 (by decide)
theorem c380 : (A s 291) → (A s 300) → False :=
  h.matching 13 4 13 (by decide)
theorem c381 : (A s 287) → (A s 288) → False :=
  h.matching 13 0 1 (by decide)
theorem c382 : (A s 288) → (A s 289) → False :=
  h.matching 13 1 2 (by decide)
theorem c383 : (A s 288) → (A s 290) → False :=
  h.matching 13 1 3 (by decide)
theorem c384 : (A s 289) → (A s 290) → False :=
  h.matching 13 2 3 (by decide)
theorem c386 : (A s 291) → (A s 293) → False :=
  h.matching 13 4 6 (by decide)
theorem c388 : (A s 293) → (A s 294) → False :=
  h.matching 13 6 7 (by decide)
theorem c389 : (A s 294) → (A s 295) → False :=
  h.matching 13 7 8 (by decide)
theorem c390 : (A s 294) → (A s 296) → False :=
  h.matching 13 7 9 (by decide)
theorem c391 : (A s 295) → (A s 296) → False :=
  h.matching 13 8 9 (by decide)
theorem c392 : (A s 296) → (A s 297) → False :=
  h.matching 13 9 10 (by decide)
theorem c393 : (A s 297) → (A s 298) → False :=
  h.matching 13 10 11 (by decide)
theorem c394 : (A s 297) → (A s 299) → False :=
  h.matching 13 10 12 (by decide)
theorem c395 : (A s 298) → (A s 299) → False :=
  h.matching 13 11 12 (by decide)
theorem c396 : (A s 300) → (A s 301) → False :=
  h.matching 13 13 14 (by decide)
theorem c397 : (A s 300) → (A s 302) → False :=
  h.matching 13 13 15 (by decide)
theorem c398 : (A s 301) → (A s 302) → False :=
  h.matching 13 14 15 (by decide)
theorem c399 : (A s 302) → (A s 303) → False :=
  h.matching 13 15 16 (by decide)
theorem c400 : (A s 303) → (A s 304) → False :=
  h.matching 13 16 17 (by decide)
theorem c401 : (A s 303) → (A s 305) → False :=
  h.matching 13 16 18 (by decide)
theorem c402 : (A s 304) → (A s 305) → False :=
  h.matching 13 17 18 (by decide)
theorem c403 : (A s 305) → (A s 306) → False :=
  h.matching 13 18 19 (by decide)
theorem c404 : (A s 306) → (A s 307) → False :=
  h.matching 13 19 20 (by decide)
theorem c405 : (A s 306) → (A s 308) → False :=
  h.matching 13 19 21 (by decide)
theorem c406 : (A s 307) → (A s 308) → False :=
  h.matching 13 20 21 (by decide)
theorem c407 : (A s 309) → (A s 313) → False :=
  h.matching 14 0 4 (by decide)
theorem c408 : (A s 309) → (A s 322) → False :=
  h.matching 14 0 13 (by decide)
theorem c409 : (A s 313) → (A s 322) → False :=
  h.matching 14 4 13 (by decide)
theorem c410 : (A s 309) → (A s 310) → False :=
  h.matching 14 0 1 (by decide)
theorem c411 : (A s 310) → (A s 311) → False :=
  h.matching 14 1 2 (by decide)
theorem c412 : (A s 310) → (A s 312) → False :=
  h.matching 14 1 3 (by decide)
theorem c413 : (A s 311) → (A s 312) → False :=
  h.matching 14 2 3 (by decide)
theorem c415 : (A s 313) → (A s 315) → False :=
  h.matching 14 4 6 (by decide)
theorem c417 : (A s 315) → (A s 316) → False :=
  h.matching 14 6 7 (by decide)
theorem c418 : (A s 316) → (A s 317) → False :=
  h.matching 14 7 8 (by decide)
theorem c419 : (A s 316) → (A s 318) → False :=
  h.matching 14 7 9 (by decide)
theorem c420 : (A s 317) → (A s 318) → False :=
  h.matching 14 8 9 (by decide)
theorem c421 : (A s 318) → (A s 319) → False :=
  h.matching 14 9 10 (by decide)
theorem c422 : (A s 319) → (A s 320) → False :=
  h.matching 14 10 11 (by decide)
theorem c423 : (A s 319) → (A s 321) → False :=
  h.matching 14 10 12 (by decide)
theorem c424 : (A s 320) → (A s 321) → False :=
  h.matching 14 11 12 (by decide)
theorem c425 : (A s 322) → (A s 323) → False :=
  h.matching 14 13 14 (by decide)
theorem c426 : (A s 322) → (A s 324) → False :=
  h.matching 14 13 15 (by decide)
theorem c427 : (A s 323) → (A s 324) → False :=
  h.matching 14 14 15 (by decide)
theorem c428 : (A s 324) → (A s 325) → False :=
  h.matching 14 15 16 (by decide)
theorem c429 : (A s 325) → (A s 326) → False :=
  h.matching 14 16 17 (by decide)
theorem c430 : (A s 325) → (A s 327) → False :=
  h.matching 14 16 18 (by decide)
theorem c431 : (A s 326) → (A s 327) → False :=
  h.matching 14 17 18 (by decide)
theorem c432 : (A s 327) → (A s 328) → False :=
  h.matching 14 18 19 (by decide)
theorem c433 : (A s 328) → (A s 329) → False :=
  h.matching 14 19 20 (by decide)
theorem c434 : (A s 328) → (A s 330) → False :=
  h.matching 14 19 21 (by decide)
theorem c435 : (A s 329) → (A s 330) → False :=
  h.matching 14 20 21 (by decide)
theorem c436 : (A s 331) → (A s 335) → False :=
  h.matching 15 0 4 (by decide)
theorem c437 : (A s 331) → (A s 344) → False :=
  h.matching 15 0 13 (by decide)
theorem c438 : (A s 335) → (A s 344) → False :=
  h.matching 15 4 13 (by decide)
theorem c439 : (A s 331) → (A s 332) → False :=
  h.matching 15 0 1 (by decide)
theorem c440 : (A s 332) → (A s 333) → False :=
  h.matching 15 1 2 (by decide)
theorem c441 : (A s 332) → (A s 334) → False :=
  h.matching 15 1 3 (by decide)
theorem c442 : (A s 333) → (A s 334) → False :=
  h.matching 15 2 3 (by decide)
theorem c444 : (A s 335) → (A s 337) → False :=
  h.matching 15 4 6 (by decide)
theorem c446 : (A s 337) → (A s 338) → False :=
  h.matching 15 6 7 (by decide)
theorem c447 : (A s 338) → (A s 339) → False :=
  h.matching 15 7 8 (by decide)
theorem c448 : (A s 338) → (A s 340) → False :=
  h.matching 15 7 9 (by decide)
theorem c449 : (A s 339) → (A s 340) → False :=
  h.matching 15 8 9 (by decide)
theorem c450 : (A s 340) → (A s 341) → False :=
  h.matching 15 9 10 (by decide)
theorem c451 : (A s 341) → (A s 342) → False :=
  h.matching 15 10 11 (by decide)
theorem c452 : (A s 341) → (A s 343) → False :=
  h.matching 15 10 12 (by decide)
theorem c453 : (A s 342) → (A s 343) → False :=
  h.matching 15 11 12 (by decide)
theorem c454 : (A s 344) → (A s 345) → False :=
  h.matching 15 13 14 (by decide)
theorem c455 : (A s 344) → (A s 346) → False :=
  h.matching 15 13 15 (by decide)
theorem c456 : (A s 345) → (A s 346) → False :=
  h.matching 15 14 15 (by decide)
theorem c457 : (A s 346) → (A s 347) → False :=
  h.matching 15 15 16 (by decide)
theorem c458 : (A s 347) → (A s 348) → False :=
  h.matching 15 16 17 (by decide)
theorem c459 : (A s 347) → (A s 349) → False :=
  h.matching 15 16 18 (by decide)
theorem c460 : (A s 348) → (A s 349) → False :=
  h.matching 15 17 18 (by decide)
theorem c461 : (A s 349) → (A s 350) → False :=
  h.matching 15 18 19 (by decide)
theorem c462 : (A s 350) → (A s 351) → False :=
  h.matching 15 19 20 (by decide)
theorem c463 : (A s 350) → (A s 352) → False :=
  h.matching 15 19 21 (by decide)
theorem c464 : (A s 351) → (A s 352) → False :=
  h.matching 15 20 21 (by decide)
theorem c465 : (A s 353) → (A s 357) → False :=
  h.matching 16 0 4 (by decide)
theorem c468 : (A s 353) → (A s 354) → False :=
  h.matching 16 0 1 (by decide)
theorem c469 : (A s 354) → (A s 355) → False :=
  h.matching 16 1 2 (by decide)
theorem c470 : (A s 354) → (A s 356) → False :=
  h.matching 16 1 3 (by decide)
theorem c471 : (A s 355) → (A s 356) → False :=
  h.matching 16 2 3 (by decide)
theorem c473 : (A s 357) → (A s 359) → False :=
  h.matching 16 4 6 (by decide)
theorem c475 : (A s 359) → (A s 360) → False :=
  h.matching 16 6 7 (by decide)
theorem c476 : (A s 360) → (A s 361) → False :=
  h.matching 16 7 8 (by decide)
theorem c477 : (A s 360) → (A s 362) → False :=
  h.matching 16 7 9 (by decide)
theorem c478 : (A s 361) → (A s 362) → False :=
  h.matching 16 8 9 (by decide)
theorem c479 : (A s 362) → (A s 363) → False :=
  h.matching 16 9 10 (by decide)
theorem c480 : (A s 363) → (A s 364) → False :=
  h.matching 16 10 11 (by decide)
theorem c481 : (A s 363) → (A s 365) → False :=
  h.matching 16 10 12 (by decide)
theorem c484 : (A s 366) → (A s 368) → False :=
  h.matching 16 13 15 (by decide)
theorem c485 : (A s 367) → (A s 368) → False :=
  h.matching 16 14 15 (by decide)
theorem c486 : (A s 368) → (A s 369) → False :=
  h.matching 16 15 16 (by decide)
theorem c487 : (A s 369) → (A s 370) → False :=
  h.matching 16 16 17 (by decide)
theorem c488 : (A s 369) → (A s 371) → False :=
  h.matching 16 16 18 (by decide)
theorem c489 : (A s 370) → (A s 371) → False :=
  h.matching 16 17 18 (by decide)
theorem c490 : (A s 371) → (A s 372) → False :=
  h.matching 16 18 19 (by decide)
theorem c491 : (A s 372) → (A s 373) → False :=
  h.matching 16 19 20 (by decide)
theorem c492 : (A s 372) → (A s 374) → False :=
  h.matching 16 19 21 (by decide)
theorem c493 : (A s 373) → (A s 374) → False :=
  h.matching 16 20 21 (by decide)
theorem c497 : (A s 375) → (A s 376) → False :=
  h.matching 17 0 1 (by decide)
theorem c498 : (A s 376) → (A s 377) → False :=
  h.matching 17 1 2 (by decide)
theorem c499 : (A s 376) → (A s 378) → False :=
  h.matching 17 1 3 (by decide)
theorem c502 : (A s 379) → (A s 381) → False :=
  h.matching 17 4 6 (by decide)
theorem c504 : (A s 381) → (A s 382) → False :=
  h.matching 17 6 7 (by decide)
theorem c508 : (A s 384) → (A s 385) → False :=
  h.matching 17 9 10 (by decide)
theorem c510 : (A s 385) → (A s 387) → False :=
  h.matching 17 10 12 (by decide)
theorem c511 : (A s 386) → (A s 387) → False :=
  h.matching 17 11 12 (by decide)
theorem c515 : (A s 390) → (A s 391) → False :=
  h.matching 17 15 16 (by decide)
theorem c519 : (A s 393) → (A s 394) → False :=
  h.matching 17 18 19 (by decide)
theorem c520 : (A s 394) → (A s 395) → False :=
  h.matching 17 19 20 (by decide)
theorem c524 : (¬ A s 23) → (¬ A s 45) → (¬ A s 67) → False :=
  rejectOfHit (q := fun t => s t 0) 3 1 (h.cover 1 0 (by decide))
theorem c525 : (¬ A s 45) → (¬ A s 67) → (¬ A s 89) → False :=
  rejectOfHit (q := fun t => s t 0) 3 2 (h.cover 2 0 (by decide))
theorem c526 : (¬ A s 67) → (¬ A s 89) → (¬ A s 111) → False :=
  rejectOfHit (q := fun t => s t 0) 3 3 (h.cover 3 0 (by decide))
theorem c527 : (¬ A s 89) → (¬ A s 111) → (¬ A s 133) → False :=
  rejectOfHit (q := fun t => s t 0) 3 4 (h.cover 4 0 (by decide))
theorem c528 : (¬ A s 111) → (¬ A s 133) → (¬ A s 155) → False :=
  rejectOfHit (q := fun t => s t 0) 3 5 (h.cover 5 0 (by decide))
theorem c529 : (¬ A s 133) → (¬ A s 155) → (¬ A s 177) → False :=
  rejectOfHit (q := fun t => s t 0) 3 6 (h.cover 6 0 (by decide))
theorem c530 : (¬ A s 155) → (¬ A s 177) → (¬ A s 199) → False :=
  rejectOfHit (q := fun t => s t 0) 3 7 (h.cover 7 0 (by decide))
theorem c531 : (¬ A s 177) → (¬ A s 199) → (¬ A s 221) → False :=
  rejectOfHit (q := fun t => s t 0) 3 8 (h.cover 8 0 (by decide))
theorem c532 : (¬ A s 199) → (¬ A s 221) → (¬ A s 243) → False :=
  rejectOfHit (q := fun t => s t 0) 3 9 (h.cover 9 0 (by decide))
theorem c533 : (¬ A s 221) → (¬ A s 243) → (¬ A s 265) → False :=
  rejectOfHit (q := fun t => s t 0) 3 10 (h.cover 10 0 (by decide))
theorem c534 : (¬ A s 243) → (¬ A s 265) → (¬ A s 287) → False :=
  rejectOfHit (q := fun t => s t 0) 3 11 (h.cover 11 0 (by decide))
theorem c535 : (¬ A s 265) → (¬ A s 287) → (¬ A s 309) → False :=
  rejectOfHit (q := fun t => s t 0) 3 12 (h.cover 12 0 (by decide))
theorem c536 : (¬ A s 287) → (¬ A s 309) → (¬ A s 331) → False :=
  rejectOfHit (q := fun t => s t 0) 3 13 (h.cover 13 0 (by decide))
theorem c537 : (¬ A s 309) → (¬ A s 331) → (¬ A s 353) → False :=
  rejectOfHit (q := fun t => s t 0) 3 14 (h.cover 14 0 (by decide))
theorem c538 : (¬ A s 331) → (¬ A s 353) → (¬ A s 375) → False :=
  rejectOfHit (q := fun t => s t 0) 3 15 (h.cover 15 0 (by decide))
theorem c539 : (¬ A s 2) → (¬ A s 24) → False :=
  rejectOfHit (q := fun t => s t 1) 2 0 (h.cover 0 1 (by decide))
theorem c540 : (¬ A s 24) → (¬ A s 46) → False :=
  rejectOfHit (q := fun t => s t 1) 2 1 (h.cover 1 1 (by decide))
theorem c541 : (¬ A s 46) → (¬ A s 68) → False :=
  rejectOfHit (q := fun t => s t 1) 2 2 (h.cover 2 1 (by decide))
theorem c542 : (¬ A s 68) → (¬ A s 90) → False :=
  rejectOfHit (q := fun t => s t 1) 2 3 (h.cover 3 1 (by decide))
theorem c543 : (¬ A s 90) → (¬ A s 112) → False :=
  rejectOfHit (q := fun t => s t 1) 2 4 (h.cover 4 1 (by decide))
theorem c544 : (¬ A s 112) → (¬ A s 134) → False :=
  rejectOfHit (q := fun t => s t 1) 2 5 (h.cover 5 1 (by decide))
theorem c545 : (¬ A s 134) → (¬ A s 156) → False :=
  rejectOfHit (q := fun t => s t 1) 2 6 (h.cover 6 1 (by decide))
theorem c546 : (¬ A s 156) → (¬ A s 178) → False :=
  rejectOfHit (q := fun t => s t 1) 2 7 (h.cover 7 1 (by decide))
theorem c547 : (¬ A s 178) → (¬ A s 200) → False :=
  rejectOfHit (q := fun t => s t 1) 2 8 (h.cover 8 1 (by decide))
theorem c548 : (¬ A s 200) → (¬ A s 222) → False :=
  rejectOfHit (q := fun t => s t 1) 2 9 (h.cover 9 1 (by decide))
theorem c549 : (¬ A s 222) → (¬ A s 244) → False :=
  rejectOfHit (q := fun t => s t 1) 2 10 (h.cover 10 1 (by decide))
theorem c550 : (¬ A s 244) → (¬ A s 266) → False :=
  rejectOfHit (q := fun t => s t 1) 2 11 (h.cover 11 1 (by decide))
theorem c551 : (¬ A s 266) → (¬ A s 288) → False :=
  rejectOfHit (q := fun t => s t 1) 2 12 (h.cover 12 1 (by decide))
theorem c552 : (¬ A s 288) → (¬ A s 310) → False :=
  rejectOfHit (q := fun t => s t 1) 2 13 (h.cover 13 1 (by decide))
theorem c553 : (¬ A s 310) → (¬ A s 332) → False :=
  rejectOfHit (q := fun t => s t 1) 2 14 (h.cover 14 1 (by decide))
theorem c554 : (¬ A s 332) → (¬ A s 354) → False :=
  rejectOfHit (q := fun t => s t 1) 2 15 (h.cover 15 1 (by decide))
theorem c555 : (¬ A s 354) → (¬ A s 376) → False :=
  rejectOfHit (q := fun t => s t 1) 2 16 (h.cover 16 1 (by decide))
theorem c556 : (¬ A s 3) → (¬ A s 25) → (¬ A s 47) → (¬ A s 69) → False :=
  rejectOfHit (q := fun t => s t 2) 4 0 (h.cover 0 2 (by decide))
theorem c557 : (¬ A s 25) → (¬ A s 47) → (¬ A s 69) → (¬ A s 91) → False :=
  rejectOfHit (q := fun t => s t 2) 4 1 (h.cover 1 2 (by decide))
theorem c558 : (¬ A s 47) → (¬ A s 69) → (¬ A s 91) → (¬ A s 113) → False :=
  rejectOfHit (q := fun t => s t 2) 4 2 (h.cover 2 2 (by decide))
theorem c559 : (¬ A s 69) → (¬ A s 91) → (¬ A s 113) → (¬ A s 135) → False :=
  rejectOfHit (q := fun t => s t 2) 4 3 (h.cover 3 2 (by decide))
theorem c560 : (¬ A s 91) → (¬ A s 113) → (¬ A s 135) → (¬ A s 157) → False :=
  rejectOfHit (q := fun t => s t 2) 4 4 (h.cover 4 2 (by decide))
theorem c561 : (¬ A s 113) → (¬ A s 135) → (¬ A s 157) → (¬ A s 179) → False :=
  rejectOfHit (q := fun t => s t 2) 4 5 (h.cover 5 2 (by decide))
theorem c562 : (¬ A s 135) → (¬ A s 157) → (¬ A s 179) → (¬ A s 201) → False :=
  rejectOfHit (q := fun t => s t 2) 4 6 (h.cover 6 2 (by decide))
theorem c563 : (¬ A s 157) → (¬ A s 179) → (¬ A s 201) → (¬ A s 223) → False :=
  rejectOfHit (q := fun t => s t 2) 4 7 (h.cover 7 2 (by decide))
theorem c564 : (¬ A s 179) → (¬ A s 201) → (¬ A s 223) → (¬ A s 245) → False :=
  rejectOfHit (q := fun t => s t 2) 4 8 (h.cover 8 2 (by decide))
theorem c565 : (¬ A s 201) → (¬ A s 223) → (¬ A s 245) → (¬ A s 267) → False :=
  rejectOfHit (q := fun t => s t 2) 4 9 (h.cover 9 2 (by decide))
theorem c566 : (¬ A s 223) → (¬ A s 245) → (¬ A s 267) → (¬ A s 289) → False :=
  rejectOfHit (q := fun t => s t 2) 4 10 (h.cover 10 2 (by decide))
theorem c567 : (¬ A s 245) → (¬ A s 267) → (¬ A s 289) → (¬ A s 311) → False :=
  rejectOfHit (q := fun t => s t 2) 4 11 (h.cover 11 2 (by decide))
theorem c568 : (¬ A s 267) → (¬ A s 289) → (¬ A s 311) → (¬ A s 333) → False :=
  rejectOfHit (q := fun t => s t 2) 4 12 (h.cover 12 2 (by decide))
theorem c569 : (¬ A s 289) → (¬ A s 311) → (¬ A s 333) → (¬ A s 355) → False :=
  rejectOfHit (q := fun t => s t 2) 4 13 (h.cover 13 2 (by decide))
theorem c570 : (¬ A s 311) → (¬ A s 333) → (¬ A s 355) → (¬ A s 377) → False :=
  rejectOfHit (q := fun t => s t 2) 4 14 (h.cover 14 2 (by decide))
theorem c571 : (¬ A s 4) → (¬ A s 26) → (¬ A s 48) → (¬ A s 70) → (¬ A s 92) → (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → False :=
  rejectOfHit (q := fun t => s t 3) 12 0 (h.cover 0 3 (by decide))
theorem c572 : (¬ A s 26) → (¬ A s 48) → (¬ A s 70) → (¬ A s 92) → (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → False :=
  rejectOfHit (q := fun t => s t 3) 12 1 (h.cover 1 3 (by decide))
theorem c573 : (¬ A s 48) → (¬ A s 70) → (¬ A s 92) → (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → False :=
  rejectOfHit (q := fun t => s t 3) 12 2 (h.cover 2 3 (by decide))
theorem c574 : (¬ A s 70) → (¬ A s 92) → (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 312) → False :=
  rejectOfHit (q := fun t => s t 3) 12 3 (h.cover 3 3 (by decide))
theorem c575 : (¬ A s 92) → (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 312) → (¬ A s 334) → False :=
  rejectOfHit (q := fun t => s t 3) 12 4 (h.cover 4 3 (by decide))
theorem c576 : (¬ A s 114) → (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 312) → (¬ A s 334) → (¬ A s 356) → False :=
  rejectOfHit (q := fun t => s t 3) 12 5 (h.cover 5 3 (by decide))
theorem c577 : (¬ A s 136) → (¬ A s 158) → (¬ A s 180) → (¬ A s 202) → (¬ A s 224) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 312) → (¬ A s 334) → (¬ A s 356) → (¬ A s 378) → False :=
  rejectOfHit (q := fun t => s t 3) 12 6 (h.cover 6 3 (by decide))
theorem c579 : (¬ A s 27) → (¬ A s 49) → (¬ A s 71) → (¬ A s 93) → False :=
  rejectOfHit (q := fun t => s t 4) 4 1 (h.cover 1 4 (by decide))
theorem c580 : (¬ A s 49) → (¬ A s 71) → (¬ A s 93) → (¬ A s 115) → False :=
  rejectOfHit (q := fun t => s t 4) 4 2 (h.cover 2 4 (by decide))
theorem c581 : (¬ A s 71) → (¬ A s 93) → (¬ A s 115) → (¬ A s 137) → False :=
  rejectOfHit (q := fun t => s t 4) 4 3 (h.cover 3 4 (by decide))
theorem c582 : (¬ A s 93) → (¬ A s 115) → (¬ A s 137) → (¬ A s 159) → False :=
  rejectOfHit (q := fun t => s t 4) 4 4 (h.cover 4 4 (by decide))
theorem c583 : (¬ A s 115) → (¬ A s 137) → (¬ A s 159) → (¬ A s 181) → False :=
  rejectOfHit (q := fun t => s t 4) 4 5 (h.cover 5 4 (by decide))
theorem c584 : (¬ A s 137) → (¬ A s 159) → (¬ A s 181) → (¬ A s 203) → False :=
  rejectOfHit (q := fun t => s t 4) 4 6 (h.cover 6 4 (by decide))
theorem c585 : (¬ A s 159) → (¬ A s 181) → (¬ A s 203) → (¬ A s 225) → False :=
  rejectOfHit (q := fun t => s t 4) 4 7 (h.cover 7 4 (by decide))
theorem c586 : (¬ A s 181) → (¬ A s 203) → (¬ A s 225) → (¬ A s 247) → False :=
  rejectOfHit (q := fun t => s t 4) 4 8 (h.cover 8 4 (by decide))
theorem c587 : (¬ A s 203) → (¬ A s 225) → (¬ A s 247) → (¬ A s 269) → False :=
  rejectOfHit (q := fun t => s t 4) 4 9 (h.cover 9 4 (by decide))
theorem c588 : (¬ A s 225) → (¬ A s 247) → (¬ A s 269) → (¬ A s 291) → False :=
  rejectOfHit (q := fun t => s t 4) 4 10 (h.cover 10 4 (by decide))
theorem c589 : (¬ A s 247) → (¬ A s 269) → (¬ A s 291) → (¬ A s 313) → False :=
  rejectOfHit (q := fun t => s t 4) 4 11 (h.cover 11 4 (by decide))
theorem c590 : (¬ A s 269) → (¬ A s 291) → (¬ A s 313) → (¬ A s 335) → False :=
  rejectOfHit (q := fun t => s t 4) 4 12 (h.cover 12 4 (by decide))
theorem c591 : (¬ A s 291) → (¬ A s 313) → (¬ A s 335) → (¬ A s 357) → False :=
  rejectOfHit (q := fun t => s t 4) 4 13 (h.cover 13 4 (by decide))
theorem c592 : (¬ A s 313) → (¬ A s 335) → (¬ A s 357) → (¬ A s 379) → False :=
  rejectOfHit (q := fun t => s t 4) 4 14 (h.cover 14 4 (by decide))
theorem c600 : (¬ A s 7) → (¬ A s 29) → False :=
  rejectOfHit (q := fun t => s t 6) 2 0 (h.cover 0 6 (by decide))
theorem c601 : (¬ A s 29) → (¬ A s 51) → False :=
  rejectOfHit (q := fun t => s t 6) 2 1 (h.cover 1 6 (by decide))
theorem c602 : (¬ A s 51) → (¬ A s 73) → False :=
  rejectOfHit (q := fun t => s t 6) 2 2 (h.cover 2 6 (by decide))
theorem c603 : (¬ A s 73) → (¬ A s 95) → False :=
  rejectOfHit (q := fun t => s t 6) 2 3 (h.cover 3 6 (by decide))
theorem c604 : (¬ A s 95) → (¬ A s 117) → False :=
  rejectOfHit (q := fun t => s t 6) 2 4 (h.cover 4 6 (by decide))
theorem c605 : (¬ A s 117) → (¬ A s 139) → False :=
  rejectOfHit (q := fun t => s t 6) 2 5 (h.cover 5 6 (by decide))
theorem c606 : (¬ A s 139) → (¬ A s 161) → False :=
  rejectOfHit (q := fun t => s t 6) 2 6 (h.cover 6 6 (by decide))
theorem c607 : (¬ A s 161) → (¬ A s 183) → False :=
  rejectOfHit (q := fun t => s t 6) 2 7 (h.cover 7 6 (by decide))
theorem c608 : (¬ A s 183) → (¬ A s 205) → False :=
  rejectOfHit (q := fun t => s t 6) 2 8 (h.cover 8 6 (by decide))
theorem c609 : (¬ A s 205) → (¬ A s 227) → False :=
  rejectOfHit (q := fun t => s t 6) 2 9 (h.cover 9 6 (by decide))
theorem c610 : (¬ A s 227) → (¬ A s 249) → False :=
  rejectOfHit (q := fun t => s t 6) 2 10 (h.cover 10 6 (by decide))
theorem c611 : (¬ A s 249) → (¬ A s 271) → False :=
  rejectOfHit (q := fun t => s t 6) 2 11 (h.cover 11 6 (by decide))
theorem c612 : (¬ A s 271) → (¬ A s 293) → False :=
  rejectOfHit (q := fun t => s t 6) 2 12 (h.cover 12 6 (by decide))
theorem c613 : (¬ A s 293) → (¬ A s 315) → False :=
  rejectOfHit (q := fun t => s t 6) 2 13 (h.cover 13 6 (by decide))
theorem c614 : (¬ A s 315) → (¬ A s 337) → False :=
  rejectOfHit (q := fun t => s t 6) 2 14 (h.cover 14 6 (by decide))
theorem c615 : (¬ A s 337) → (¬ A s 359) → False :=
  rejectOfHit (q := fun t => s t 6) 2 15 (h.cover 15 6 (by decide))
theorem c616 : (¬ A s 359) → (¬ A s 381) → False :=
  rejectOfHit (q := fun t => s t 6) 2 16 (h.cover 16 6 (by decide))
theorem c617 : (¬ A s 8) → (¬ A s 30) → (¬ A s 52) → False :=
  rejectOfHit (q := fun t => s t 7) 3 0 (h.cover 0 7 (by decide))
theorem c618 : (¬ A s 30) → (¬ A s 52) → (¬ A s 74) → False :=
  rejectOfHit (q := fun t => s t 7) 3 1 (h.cover 1 7 (by decide))
theorem c619 : (¬ A s 52) → (¬ A s 74) → (¬ A s 96) → False :=
  rejectOfHit (q := fun t => s t 7) 3 2 (h.cover 2 7 (by decide))
theorem c620 : (¬ A s 74) → (¬ A s 96) → (¬ A s 118) → False :=
  rejectOfHit (q := fun t => s t 7) 3 3 (h.cover 3 7 (by decide))
theorem c621 : (¬ A s 96) → (¬ A s 118) → (¬ A s 140) → False :=
  rejectOfHit (q := fun t => s t 7) 3 4 (h.cover 4 7 (by decide))
theorem c622 : (¬ A s 118) → (¬ A s 140) → (¬ A s 162) → False :=
  rejectOfHit (q := fun t => s t 7) 3 5 (h.cover 5 7 (by decide))
theorem c623 : (¬ A s 140) → (¬ A s 162) → (¬ A s 184) → False :=
  rejectOfHit (q := fun t => s t 7) 3 6 (h.cover 6 7 (by decide))
theorem c624 : (¬ A s 162) → (¬ A s 184) → (¬ A s 206) → False :=
  rejectOfHit (q := fun t => s t 7) 3 7 (h.cover 7 7 (by decide))
theorem c625 : (¬ A s 184) → (¬ A s 206) → (¬ A s 228) → False :=
  rejectOfHit (q := fun t => s t 7) 3 8 (h.cover 8 7 (by decide))
theorem c626 : (¬ A s 206) → (¬ A s 228) → (¬ A s 250) → False :=
  rejectOfHit (q := fun t => s t 7) 3 9 (h.cover 9 7 (by decide))
theorem c627 : (¬ A s 228) → (¬ A s 250) → (¬ A s 272) → False :=
  rejectOfHit (q := fun t => s t 7) 3 10 (h.cover 10 7 (by decide))
theorem c628 : (¬ A s 250) → (¬ A s 272) → (¬ A s 294) → False :=
  rejectOfHit (q := fun t => s t 7) 3 11 (h.cover 11 7 (by decide))
theorem c629 : (¬ A s 272) → (¬ A s 294) → (¬ A s 316) → False :=
  rejectOfHit (q := fun t => s t 7) 3 12 (h.cover 12 7 (by decide))
theorem c630 : (¬ A s 294) → (¬ A s 316) → (¬ A s 338) → False :=
  rejectOfHit (q := fun t => s t 7) 3 13 (h.cover 13 7 (by decide))
theorem c631 : (¬ A s 316) → (¬ A s 338) → (¬ A s 360) → False :=
  rejectOfHit (q := fun t => s t 7) 3 14 (h.cover 14 7 (by decide))
theorem c632 : (¬ A s 338) → (¬ A s 360) → (¬ A s 382) → False :=
  rejectOfHit (q := fun t => s t 7) 3 15 (h.cover 15 7 (by decide))
theorem c634 : (¬ A s 31) → (¬ A s 53) → (¬ A s 75) → (¬ A s 97) → (¬ A s 119) → (¬ A s 141) → False :=
  rejectOfHit (q := fun t => s t 8) 6 1 (h.cover 1 8 (by decide))
theorem c635 : (¬ A s 53) → (¬ A s 75) → (¬ A s 97) → (¬ A s 119) → (¬ A s 141) → (¬ A s 163) → False :=
  rejectOfHit (q := fun t => s t 8) 6 2 (h.cover 2 8 (by decide))
theorem c636 : (¬ A s 75) → (¬ A s 97) → (¬ A s 119) → (¬ A s 141) → (¬ A s 163) → (¬ A s 185) → False :=
  rejectOfHit (q := fun t => s t 8) 6 3 (h.cover 3 8 (by decide))
theorem c637 : (¬ A s 97) → (¬ A s 119) → (¬ A s 141) → (¬ A s 163) → (¬ A s 185) → (¬ A s 207) → False :=
  rejectOfHit (q := fun t => s t 8) 6 4 (h.cover 4 8 (by decide))
theorem c638 : (¬ A s 119) → (¬ A s 141) → (¬ A s 163) → (¬ A s 185) → (¬ A s 207) → (¬ A s 229) → False :=
  rejectOfHit (q := fun t => s t 8) 6 5 (h.cover 5 8 (by decide))
theorem c640 : (¬ A s 163) → (¬ A s 185) → (¬ A s 207) → (¬ A s 229) → (¬ A s 251) → (¬ A s 273) → False :=
  rejectOfHit (q := fun t => s t 8) 6 7 (h.cover 7 8 (by decide))
theorem c641 : (¬ A s 185) → (¬ A s 207) → (¬ A s 229) → (¬ A s 251) → (¬ A s 273) → (¬ A s 295) → False :=
  rejectOfHit (q := fun t => s t 8) 6 8 (h.cover 8 8 (by decide))
theorem c642 : (¬ A s 207) → (¬ A s 229) → (¬ A s 251) → (¬ A s 273) → (¬ A s 295) → (¬ A s 317) → False :=
  rejectOfHit (q := fun t => s t 8) 6 9 (h.cover 9 8 (by decide))
theorem c643 : (¬ A s 229) → (¬ A s 251) → (¬ A s 273) → (¬ A s 295) → (¬ A s 317) → (¬ A s 339) → False :=
  rejectOfHit (q := fun t => s t 8) 6 10 (h.cover 10 8 (by decide))
theorem c644 : (¬ A s 251) → (¬ A s 273) → (¬ A s 295) → (¬ A s 317) → (¬ A s 339) → (¬ A s 361) → False :=
  rejectOfHit (q := fun t => s t 8) 6 11 (h.cover 11 8 (by decide))
theorem c646 : (¬ A s 10) → (¬ A s 32) → (¬ A s 54) → False :=
  rejectOfHit (q := fun t => s t 9) 3 0 (h.cover 0 9 (by decide))
theorem c647 : (¬ A s 32) → (¬ A s 54) → (¬ A s 76) → False :=
  rejectOfHit (q := fun t => s t 9) 3 1 (h.cover 1 9 (by decide))
theorem c648 : (¬ A s 54) → (¬ A s 76) → (¬ A s 98) → False :=
  rejectOfHit (q := fun t => s t 9) 3 2 (h.cover 2 9 (by decide))
theorem c649 : (¬ A s 76) → (¬ A s 98) → (¬ A s 120) → False :=
  rejectOfHit (q := fun t => s t 9) 3 3 (h.cover 3 9 (by decide))
theorem c650 : (¬ A s 98) → (¬ A s 120) → (¬ A s 142) → False :=
  rejectOfHit (q := fun t => s t 9) 3 4 (h.cover 4 9 (by decide))
theorem c651 : (¬ A s 120) → (¬ A s 142) → (¬ A s 164) → False :=
  rejectOfHit (q := fun t => s t 9) 3 5 (h.cover 5 9 (by decide))
theorem c652 : (¬ A s 142) → (¬ A s 164) → (¬ A s 186) → False :=
  rejectOfHit (q := fun t => s t 9) 3 6 (h.cover 6 9 (by decide))
theorem c653 : (¬ A s 164) → (¬ A s 186) → (¬ A s 208) → False :=
  rejectOfHit (q := fun t => s t 9) 3 7 (h.cover 7 9 (by decide))
theorem c654 : (¬ A s 186) → (¬ A s 208) → (¬ A s 230) → False :=
  rejectOfHit (q := fun t => s t 9) 3 8 (h.cover 8 9 (by decide))
theorem c655 : (¬ A s 208) → (¬ A s 230) → (¬ A s 252) → False :=
  rejectOfHit (q := fun t => s t 9) 3 9 (h.cover 9 9 (by decide))
theorem c656 : (¬ A s 230) → (¬ A s 252) → (¬ A s 274) → False :=
  rejectOfHit (q := fun t => s t 9) 3 10 (h.cover 10 9 (by decide))
theorem c657 : (¬ A s 252) → (¬ A s 274) → (¬ A s 296) → False :=
  rejectOfHit (q := fun t => s t 9) 3 11 (h.cover 11 9 (by decide))
theorem c658 : (¬ A s 274) → (¬ A s 296) → (¬ A s 318) → False :=
  rejectOfHit (q := fun t => s t 9) 3 12 (h.cover 12 9 (by decide))
theorem c659 : (¬ A s 296) → (¬ A s 318) → (¬ A s 340) → False :=
  rejectOfHit (q := fun t => s t 9) 3 13 (h.cover 13 9 (by decide))
theorem c660 : (¬ A s 318) → (¬ A s 340) → (¬ A s 362) → False :=
  rejectOfHit (q := fun t => s t 9) 3 14 (h.cover 14 9 (by decide))
theorem c661 : (¬ A s 340) → (¬ A s 362) → (¬ A s 384) → False :=
  rejectOfHit (q := fun t => s t 9) 3 15 (h.cover 15 9 (by decide))
theorem c662 : (¬ A s 11) → (¬ A s 33) → False :=
  rejectOfHit (q := fun t => s t 10) 2 0 (h.cover 0 10 (by decide))
theorem c663 : (¬ A s 33) → (¬ A s 55) → False :=
  rejectOfHit (q := fun t => s t 10) 2 1 (h.cover 1 10 (by decide))
theorem c664 : (¬ A s 55) → (¬ A s 77) → False :=
  rejectOfHit (q := fun t => s t 10) 2 2 (h.cover 2 10 (by decide))
theorem c665 : (¬ A s 77) → (¬ A s 99) → False :=
  rejectOfHit (q := fun t => s t 10) 2 3 (h.cover 3 10 (by decide))
theorem c666 : (¬ A s 99) → (¬ A s 121) → False :=
  rejectOfHit (q := fun t => s t 10) 2 4 (h.cover 4 10 (by decide))
theorem c667 : (¬ A s 121) → (¬ A s 143) → False :=
  rejectOfHit (q := fun t => s t 10) 2 5 (h.cover 5 10 (by decide))
theorem c668 : (¬ A s 143) → (¬ A s 165) → False :=
  rejectOfHit (q := fun t => s t 10) 2 6 (h.cover 6 10 (by decide))
theorem c669 : (¬ A s 165) → (¬ A s 187) → False :=
  rejectOfHit (q := fun t => s t 10) 2 7 (h.cover 7 10 (by decide))
theorem c670 : (¬ A s 187) → (¬ A s 209) → False :=
  rejectOfHit (q := fun t => s t 10) 2 8 (h.cover 8 10 (by decide))
theorem c671 : (¬ A s 209) → (¬ A s 231) → False :=
  rejectOfHit (q := fun t => s t 10) 2 9 (h.cover 9 10 (by decide))
theorem c672 : (¬ A s 231) → (¬ A s 253) → False :=
  rejectOfHit (q := fun t => s t 10) 2 10 (h.cover 10 10 (by decide))
theorem c673 : (¬ A s 253) → (¬ A s 275) → False :=
  rejectOfHit (q := fun t => s t 10) 2 11 (h.cover 11 10 (by decide))
theorem c674 : (¬ A s 275) → (¬ A s 297) → False :=
  rejectOfHit (q := fun t => s t 10) 2 12 (h.cover 12 10 (by decide))
theorem c675 : (¬ A s 297) → (¬ A s 319) → False :=
  rejectOfHit (q := fun t => s t 10) 2 13 (h.cover 13 10 (by decide))
theorem c676 : (¬ A s 319) → (¬ A s 341) → False :=
  rejectOfHit (q := fun t => s t 10) 2 14 (h.cover 14 10 (by decide))
theorem c677 : (¬ A s 341) → (¬ A s 363) → False :=
  rejectOfHit (q := fun t => s t 10) 2 15 (h.cover 15 10 (by decide))
theorem c678 : (¬ A s 363) → (¬ A s 385) → False :=
  rejectOfHit (q := fun t => s t 10) 2 16 (h.cover 16 10 (by decide))
theorem c679 : (¬ A s 12) → (¬ A s 34) → (¬ A s 56) → (¬ A s 78) → False :=
  rejectOfHit (q := fun t => s t 11) 4 0 (h.cover 0 11 (by decide))
theorem c680 : (¬ A s 34) → (¬ A s 56) → (¬ A s 78) → (¬ A s 100) → False :=
  rejectOfHit (q := fun t => s t 11) 4 1 (h.cover 1 11 (by decide))
theorem c681 : (¬ A s 56) → (¬ A s 78) → (¬ A s 100) → (¬ A s 122) → False :=
  rejectOfHit (q := fun t => s t 11) 4 2 (h.cover 2 11 (by decide))
theorem c682 : (¬ A s 78) → (¬ A s 100) → (¬ A s 122) → (¬ A s 144) → False :=
  rejectOfHit (q := fun t => s t 11) 4 3 (h.cover 3 11 (by decide))
theorem c683 : (¬ A s 100) → (¬ A s 122) → (¬ A s 144) → (¬ A s 166) → False :=
  rejectOfHit (q := fun t => s t 11) 4 4 (h.cover 4 11 (by decide))
theorem c684 : (¬ A s 122) → (¬ A s 144) → (¬ A s 166) → (¬ A s 188) → False :=
  rejectOfHit (q := fun t => s t 11) 4 5 (h.cover 5 11 (by decide))
theorem c685 : (¬ A s 144) → (¬ A s 166) → (¬ A s 188) → (¬ A s 210) → False :=
  rejectOfHit (q := fun t => s t 11) 4 6 (h.cover 6 11 (by decide))
theorem c686 : (¬ A s 166) → (¬ A s 188) → (¬ A s 210) → (¬ A s 232) → False :=
  rejectOfHit (q := fun t => s t 11) 4 7 (h.cover 7 11 (by decide))
theorem c687 : (¬ A s 188) → (¬ A s 210) → (¬ A s 232) → (¬ A s 254) → False :=
  rejectOfHit (q := fun t => s t 11) 4 8 (h.cover 8 11 (by decide))
theorem c688 : (¬ A s 210) → (¬ A s 232) → (¬ A s 254) → (¬ A s 276) → False :=
  rejectOfHit (q := fun t => s t 11) 4 9 (h.cover 9 11 (by decide))
theorem c689 : (¬ A s 232) → (¬ A s 254) → (¬ A s 276) → (¬ A s 298) → False :=
  rejectOfHit (q := fun t => s t 11) 4 10 (h.cover 10 11 (by decide))
theorem c690 : (¬ A s 254) → (¬ A s 276) → (¬ A s 298) → (¬ A s 320) → False :=
  rejectOfHit (q := fun t => s t 11) 4 11 (h.cover 11 11 (by decide))
theorem c691 : (¬ A s 276) → (¬ A s 298) → (¬ A s 320) → (¬ A s 342) → False :=
  rejectOfHit (q := fun t => s t 11) 4 12 (h.cover 12 11 (by decide))
theorem c692 : (¬ A s 298) → (¬ A s 320) → (¬ A s 342) → (¬ A s 364) → False :=
  rejectOfHit (q := fun t => s t 11) 4 13 (h.cover 13 11 (by decide))
theorem c693 : (¬ A s 320) → (¬ A s 342) → (¬ A s 364) → (¬ A s 386) → False :=
  rejectOfHit (q := fun t => s t 11) 4 14 (h.cover 14 11 (by decide))
theorem c694 : (¬ A s 13) → (¬ A s 35) → (¬ A s 57) → (¬ A s 79) → (¬ A s 101) → (¬ A s 123) → (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → False :=
  rejectOfHit (q := fun t => s t 12) 12 0 (h.cover 0 12 (by decide))
theorem c695 : (¬ A s 35) → (¬ A s 57) → (¬ A s 79) → (¬ A s 101) → (¬ A s 123) → (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → (¬ A s 277) → False :=
  rejectOfHit (q := fun t => s t 12) 12 1 (h.cover 1 12 (by decide))
theorem c696 : (¬ A s 57) → (¬ A s 79) → (¬ A s 101) → (¬ A s 123) → (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → (¬ A s 277) → (¬ A s 299) → False :=
  rejectOfHit (q := fun t => s t 12) 12 2 (h.cover 2 12 (by decide))
theorem c698 : (¬ A s 101) → (¬ A s 123) → (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → (¬ A s 277) → (¬ A s 299) → (¬ A s 321) → (¬ A s 343) → False :=
  rejectOfHit (q := fun t => s t 12) 12 4 (h.cover 4 12 (by decide))
theorem c699 : (¬ A s 123) → (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → (¬ A s 277) → (¬ A s 299) → (¬ A s 321) → (¬ A s 343) → (¬ A s 365) → False :=
  rejectOfHit (q := fun t => s t 12) 12 5 (h.cover 5 12 (by decide))
theorem c700 : (¬ A s 145) → (¬ A s 167) → (¬ A s 189) → (¬ A s 211) → (¬ A s 233) → (¬ A s 255) → (¬ A s 277) → (¬ A s 299) → (¬ A s 321) → (¬ A s 343) → (¬ A s 365) → (¬ A s 387) → False :=
  rejectOfHit (q := fun t => s t 12) 12 6 (h.cover 6 12 (by decide))
theorem c702 : (¬ A s 36) → (¬ A s 58) → (¬ A s 80) → (¬ A s 102) → False :=
  rejectOfHit (q := fun t => s t 13) 4 1 (h.cover 1 13 (by decide))
theorem c703 : (¬ A s 58) → (¬ A s 80) → (¬ A s 102) → (¬ A s 124) → False :=
  rejectOfHit (q := fun t => s t 13) 4 2 (h.cover 2 13 (by decide))
theorem c704 : (¬ A s 80) → (¬ A s 102) → (¬ A s 124) → (¬ A s 146) → False :=
  rejectOfHit (q := fun t => s t 13) 4 3 (h.cover 3 13 (by decide))
theorem c705 : (¬ A s 102) → (¬ A s 124) → (¬ A s 146) → (¬ A s 168) → False :=
  rejectOfHit (q := fun t => s t 13) 4 4 (h.cover 4 13 (by decide))
theorem c706 : (¬ A s 124) → (¬ A s 146) → (¬ A s 168) → (¬ A s 190) → False :=
  rejectOfHit (q := fun t => s t 13) 4 5 (h.cover 5 13 (by decide))
theorem c707 : (¬ A s 146) → (¬ A s 168) → (¬ A s 190) → (¬ A s 212) → False :=
  rejectOfHit (q := fun t => s t 13) 4 6 (h.cover 6 13 (by decide))
theorem c708 : (¬ A s 168) → (¬ A s 190) → (¬ A s 212) → (¬ A s 234) → False :=
  rejectOfHit (q := fun t => s t 13) 4 7 (h.cover 7 13 (by decide))
theorem c709 : (¬ A s 190) → (¬ A s 212) → (¬ A s 234) → (¬ A s 256) → False :=
  rejectOfHit (q := fun t => s t 13) 4 8 (h.cover 8 13 (by decide))
theorem c710 : (¬ A s 212) → (¬ A s 234) → (¬ A s 256) → (¬ A s 278) → False :=
  rejectOfHit (q := fun t => s t 13) 4 9 (h.cover 9 13 (by decide))
theorem c711 : (¬ A s 234) → (¬ A s 256) → (¬ A s 278) → (¬ A s 300) → False :=
  rejectOfHit (q := fun t => s t 13) 4 10 (h.cover 10 13 (by decide))
theorem c712 : (¬ A s 256) → (¬ A s 278) → (¬ A s 300) → (¬ A s 322) → False :=
  rejectOfHit (q := fun t => s t 13) 4 11 (h.cover 11 13 (by decide))
theorem c713 : (¬ A s 278) → (¬ A s 300) → (¬ A s 322) → (¬ A s 344) → False :=
  rejectOfHit (q := fun t => s t 13) 4 12 (h.cover 12 13 (by decide))
theorem c714 : (¬ A s 300) → (¬ A s 322) → (¬ A s 344) → (¬ A s 366) → False :=
  rejectOfHit (q := fun t => s t 13) 4 13 (h.cover 13 13 (by decide))
theorem c717 : (¬ A s 37) → (¬ A s 59) → (¬ A s 81) → (¬ A s 103) → (¬ A s 125) → (¬ A s 147) → (¬ A s 169) → (¬ A s 191) → (¬ A s 213) → (¬ A s 235) → (¬ A s 257) → (¬ A s 279) → False :=
  rejectOfHit (q := fun t => s t 14) 12 1 (h.cover 1 14 (by decide))
theorem c718 : (¬ A s 59) → (¬ A s 81) → (¬ A s 103) → (¬ A s 125) → (¬ A s 147) → (¬ A s 169) → (¬ A s 191) → (¬ A s 213) → (¬ A s 235) → (¬ A s 257) → (¬ A s 279) → (¬ A s 301) → False :=
  rejectOfHit (q := fun t => s t 14) 12 2 (h.cover 2 14 (by decide))
theorem c719 : (¬ A s 81) → (¬ A s 103) → (¬ A s 125) → (¬ A s 147) → (¬ A s 169) → (¬ A s 191) → (¬ A s 213) → (¬ A s 235) → (¬ A s 257) → (¬ A s 279) → (¬ A s 301) → (¬ A s 323) → False :=
  rejectOfHit (q := fun t => s t 14) 12 3 (h.cover 3 14 (by decide))
theorem c720 : (¬ A s 103) → (¬ A s 125) → (¬ A s 147) → (¬ A s 169) → (¬ A s 191) → (¬ A s 213) → (¬ A s 235) → (¬ A s 257) → (¬ A s 279) → (¬ A s 301) → (¬ A s 323) → (¬ A s 345) → False :=
  rejectOfHit (q := fun t => s t 14) 12 4 (h.cover 4 14 (by decide))
theorem c721 : (¬ A s 125) → (¬ A s 147) → (¬ A s 169) → (¬ A s 191) → (¬ A s 213) → (¬ A s 235) → (¬ A s 257) → (¬ A s 279) → (¬ A s 301) → (¬ A s 323) → (¬ A s 345) → (¬ A s 367) → False :=
  rejectOfHit (q := fun t => s t 14) 12 5 (h.cover 5 14 (by decide))
theorem c723 : (¬ A s 16) → (¬ A s 38) → False :=
  rejectOfHit (q := fun t => s t 15) 2 0 (h.cover 0 15 (by decide))
theorem c724 : (¬ A s 38) → (¬ A s 60) → False :=
  rejectOfHit (q := fun t => s t 15) 2 1 (h.cover 1 15 (by decide))
theorem c725 : (¬ A s 60) → (¬ A s 82) → False :=
  rejectOfHit (q := fun t => s t 15) 2 2 (h.cover 2 15 (by decide))
theorem c726 : (¬ A s 82) → (¬ A s 104) → False :=
  rejectOfHit (q := fun t => s t 15) 2 3 (h.cover 3 15 (by decide))
theorem c727 : (¬ A s 104) → (¬ A s 126) → False :=
  rejectOfHit (q := fun t => s t 15) 2 4 (h.cover 4 15 (by decide))
theorem c728 : (¬ A s 126) → (¬ A s 148) → False :=
  rejectOfHit (q := fun t => s t 15) 2 5 (h.cover 5 15 (by decide))
theorem c729 : (¬ A s 148) → (¬ A s 170) → False :=
  rejectOfHit (q := fun t => s t 15) 2 6 (h.cover 6 15 (by decide))
theorem c730 : (¬ A s 170) → (¬ A s 192) → False :=
  rejectOfHit (q := fun t => s t 15) 2 7 (h.cover 7 15 (by decide))
theorem c731 : (¬ A s 192) → (¬ A s 214) → False :=
  rejectOfHit (q := fun t => s t 15) 2 8 (h.cover 8 15 (by decide))
theorem c732 : (¬ A s 214) → (¬ A s 236) → False :=
  rejectOfHit (q := fun t => s t 15) 2 9 (h.cover 9 15 (by decide))
theorem c733 : (¬ A s 236) → (¬ A s 258) → False :=
  rejectOfHit (q := fun t => s t 15) 2 10 (h.cover 10 15 (by decide))
theorem c734 : (¬ A s 258) → (¬ A s 280) → False :=
  rejectOfHit (q := fun t => s t 15) 2 11 (h.cover 11 15 (by decide))
theorem c735 : (¬ A s 280) → (¬ A s 302) → False :=
  rejectOfHit (q := fun t => s t 15) 2 12 (h.cover 12 15 (by decide))
theorem c736 : (¬ A s 302) → (¬ A s 324) → False :=
  rejectOfHit (q := fun t => s t 15) 2 13 (h.cover 13 15 (by decide))
theorem c737 : (¬ A s 324) → (¬ A s 346) → False :=
  rejectOfHit (q := fun t => s t 15) 2 14 (h.cover 14 15 (by decide))
theorem c738 : (¬ A s 346) → (¬ A s 368) → False :=
  rejectOfHit (q := fun t => s t 15) 2 15 (h.cover 15 15 (by decide))
theorem c739 : (¬ A s 368) → (¬ A s 390) → False :=
  rejectOfHit (q := fun t => s t 15) 2 16 (h.cover 16 15 (by decide))
theorem c740 : (¬ A s 17) → (¬ A s 39) → (¬ A s 61) → False :=
  rejectOfHit (q := fun t => s t 16) 3 0 (h.cover 0 16 (by decide))
theorem c741 : (¬ A s 39) → (¬ A s 61) → (¬ A s 83) → False :=
  rejectOfHit (q := fun t => s t 16) 3 1 (h.cover 1 16 (by decide))
theorem c742 : (¬ A s 61) → (¬ A s 83) → (¬ A s 105) → False :=
  rejectOfHit (q := fun t => s t 16) 3 2 (h.cover 2 16 (by decide))
theorem c743 : (¬ A s 83) → (¬ A s 105) → (¬ A s 127) → False :=
  rejectOfHit (q := fun t => s t 16) 3 3 (h.cover 3 16 (by decide))
theorem c744 : (¬ A s 105) → (¬ A s 127) → (¬ A s 149) → False :=
  rejectOfHit (q := fun t => s t 16) 3 4 (h.cover 4 16 (by decide))
theorem c745 : (¬ A s 127) → (¬ A s 149) → (¬ A s 171) → False :=
  rejectOfHit (q := fun t => s t 16) 3 5 (h.cover 5 16 (by decide))
theorem c746 : (¬ A s 149) → (¬ A s 171) → (¬ A s 193) → False :=
  rejectOfHit (q := fun t => s t 16) 3 6 (h.cover 6 16 (by decide))
theorem c747 : (¬ A s 171) → (¬ A s 193) → (¬ A s 215) → False :=
  rejectOfHit (q := fun t => s t 16) 3 7 (h.cover 7 16 (by decide))
theorem c748 : (¬ A s 193) → (¬ A s 215) → (¬ A s 237) → False :=
  rejectOfHit (q := fun t => s t 16) 3 8 (h.cover 8 16 (by decide))
theorem c749 : (¬ A s 215) → (¬ A s 237) → (¬ A s 259) → False :=
  rejectOfHit (q := fun t => s t 16) 3 9 (h.cover 9 16 (by decide))
theorem c750 : (¬ A s 237) → (¬ A s 259) → (¬ A s 281) → False :=
  rejectOfHit (q := fun t => s t 16) 3 10 (h.cover 10 16 (by decide))
theorem c751 : (¬ A s 259) → (¬ A s 281) → (¬ A s 303) → False :=
  rejectOfHit (q := fun t => s t 16) 3 11 (h.cover 11 16 (by decide))
theorem c752 : (¬ A s 281) → (¬ A s 303) → (¬ A s 325) → False :=
  rejectOfHit (q := fun t => s t 16) 3 12 (h.cover 12 16 (by decide))
theorem c753 : (¬ A s 303) → (¬ A s 325) → (¬ A s 347) → False :=
  rejectOfHit (q := fun t => s t 16) 3 13 (h.cover 13 16 (by decide))
theorem c754 : (¬ A s 325) → (¬ A s 347) → (¬ A s 369) → False :=
  rejectOfHit (q := fun t => s t 16) 3 14 (h.cover 14 16 (by decide))
theorem c755 : (¬ A s 347) → (¬ A s 369) → (¬ A s 391) → False :=
  rejectOfHit (q := fun t => s t 16) 3 15 (h.cover 15 16 (by decide))
theorem c757 : (¬ A s 40) → (¬ A s 62) → (¬ A s 84) → (¬ A s 106) → (¬ A s 128) → (¬ A s 150) → False :=
  rejectOfHit (q := fun t => s t 17) 6 1 (h.cover 1 17 (by decide))
theorem c758 : (¬ A s 62) → (¬ A s 84) → (¬ A s 106) → (¬ A s 128) → (¬ A s 150) → (¬ A s 172) → False :=
  rejectOfHit (q := fun t => s t 17) 6 2 (h.cover 2 17 (by decide))
theorem c759 : (¬ A s 84) → (¬ A s 106) → (¬ A s 128) → (¬ A s 150) → (¬ A s 172) → (¬ A s 194) → False :=
  rejectOfHit (q := fun t => s t 17) 6 3 (h.cover 3 17 (by decide))
theorem c760 : (¬ A s 106) → (¬ A s 128) → (¬ A s 150) → (¬ A s 172) → (¬ A s 194) → (¬ A s 216) → False :=
  rejectOfHit (q := fun t => s t 17) 6 4 (h.cover 4 17 (by decide))
theorem c761 : (¬ A s 128) → (¬ A s 150) → (¬ A s 172) → (¬ A s 194) → (¬ A s 216) → (¬ A s 238) → False :=
  rejectOfHit (q := fun t => s t 17) 6 5 (h.cover 5 17 (by decide))
theorem c762 : (¬ A s 150) → (¬ A s 172) → (¬ A s 194) → (¬ A s 216) → (¬ A s 238) → (¬ A s 260) → False :=
  rejectOfHit (q := fun t => s t 17) 6 6 (h.cover 6 17 (by decide))
theorem c763 : (¬ A s 172) → (¬ A s 194) → (¬ A s 216) → (¬ A s 238) → (¬ A s 260) → (¬ A s 282) → False :=
  rejectOfHit (q := fun t => s t 17) 6 7 (h.cover 7 17 (by decide))
theorem c764 : (¬ A s 194) → (¬ A s 216) → (¬ A s 238) → (¬ A s 260) → (¬ A s 282) → (¬ A s 304) → False :=
  rejectOfHit (q := fun t => s t 17) 6 8 (h.cover 8 17 (by decide))
theorem c765 : (¬ A s 216) → (¬ A s 238) → (¬ A s 260) → (¬ A s 282) → (¬ A s 304) → (¬ A s 326) → False :=
  rejectOfHit (q := fun t => s t 17) 6 9 (h.cover 9 17 (by decide))
theorem c766 : (¬ A s 238) → (¬ A s 260) → (¬ A s 282) → (¬ A s 304) → (¬ A s 326) → (¬ A s 348) → False :=
  rejectOfHit (q := fun t => s t 17) 6 10 (h.cover 10 17 (by decide))
theorem c767 : (¬ A s 260) → (¬ A s 282) → (¬ A s 304) → (¬ A s 326) → (¬ A s 348) → (¬ A s 370) → False :=
  rejectOfHit (q := fun t => s t 17) 6 11 (h.cover 11 17 (by decide))
theorem c769 : (¬ A s 19) → (¬ A s 41) → (¬ A s 63) → False :=
  rejectOfHit (q := fun t => s t 18) 3 0 (h.cover 0 18 (by decide))
theorem c770 : (¬ A s 41) → (¬ A s 63) → (¬ A s 85) → False :=
  rejectOfHit (q := fun t => s t 18) 3 1 (h.cover 1 18 (by decide))
theorem c771 : (¬ A s 63) → (¬ A s 85) → (¬ A s 107) → False :=
  rejectOfHit (q := fun t => s t 18) 3 2 (h.cover 2 18 (by decide))
theorem c772 : (¬ A s 85) → (¬ A s 107) → (¬ A s 129) → False :=
  rejectOfHit (q := fun t => s t 18) 3 3 (h.cover 3 18 (by decide))
theorem c773 : (¬ A s 107) → (¬ A s 129) → (¬ A s 151) → False :=
  rejectOfHit (q := fun t => s t 18) 3 4 (h.cover 4 18 (by decide))
theorem c774 : (¬ A s 129) → (¬ A s 151) → (¬ A s 173) → False :=
  rejectOfHit (q := fun t => s t 18) 3 5 (h.cover 5 18 (by decide))
theorem c775 : (¬ A s 151) → (¬ A s 173) → (¬ A s 195) → False :=
  rejectOfHit (q := fun t => s t 18) 3 6 (h.cover 6 18 (by decide))
theorem c776 : (¬ A s 173) → (¬ A s 195) → (¬ A s 217) → False :=
  rejectOfHit (q := fun t => s t 18) 3 7 (h.cover 7 18 (by decide))
theorem c777 : (¬ A s 195) → (¬ A s 217) → (¬ A s 239) → False :=
  rejectOfHit (q := fun t => s t 18) 3 8 (h.cover 8 18 (by decide))
theorem c778 : (¬ A s 217) → (¬ A s 239) → (¬ A s 261) → False :=
  rejectOfHit (q := fun t => s t 18) 3 9 (h.cover 9 18 (by decide))
theorem c779 : (¬ A s 239) → (¬ A s 261) → (¬ A s 283) → False :=
  rejectOfHit (q := fun t => s t 18) 3 10 (h.cover 10 18 (by decide))
theorem c780 : (¬ A s 261) → (¬ A s 283) → (¬ A s 305) → False :=
  rejectOfHit (q := fun t => s t 18) 3 11 (h.cover 11 18 (by decide))
theorem c781 : (¬ A s 283) → (¬ A s 305) → (¬ A s 327) → False :=
  rejectOfHit (q := fun t => s t 18) 3 12 (h.cover 12 18 (by decide))
theorem c782 : (¬ A s 305) → (¬ A s 327) → (¬ A s 349) → False :=
  rejectOfHit (q := fun t => s t 18) 3 13 (h.cover 13 18 (by decide))
theorem c783 : (¬ A s 327) → (¬ A s 349) → (¬ A s 371) → False :=
  rejectOfHit (q := fun t => s t 18) 3 14 (h.cover 14 18 (by decide))
theorem c784 : (¬ A s 349) → (¬ A s 371) → (¬ A s 393) → False :=
  rejectOfHit (q := fun t => s t 18) 3 15 (h.cover 15 18 (by decide))
theorem c785 : (¬ A s 20) → (¬ A s 42) → False :=
  rejectOfHit (q := fun t => s t 19) 2 0 (h.cover 0 19 (by decide))
theorem c786 : (¬ A s 42) → (¬ A s 64) → False :=
  rejectOfHit (q := fun t => s t 19) 2 1 (h.cover 1 19 (by decide))
theorem c787 : (¬ A s 64) → (¬ A s 86) → False :=
  rejectOfHit (q := fun t => s t 19) 2 2 (h.cover 2 19 (by decide))
theorem c788 : (¬ A s 86) → (¬ A s 108) → False :=
  rejectOfHit (q := fun t => s t 19) 2 3 (h.cover 3 19 (by decide))
theorem c789 : (¬ A s 108) → (¬ A s 130) → False :=
  rejectOfHit (q := fun t => s t 19) 2 4 (h.cover 4 19 (by decide))
theorem c790 : (¬ A s 130) → (¬ A s 152) → False :=
  rejectOfHit (q := fun t => s t 19) 2 5 (h.cover 5 19 (by decide))
theorem c791 : (¬ A s 152) → (¬ A s 174) → False :=
  rejectOfHit (q := fun t => s t 19) 2 6 (h.cover 6 19 (by decide))
theorem c792 : (¬ A s 174) → (¬ A s 196) → False :=
  rejectOfHit (q := fun t => s t 19) 2 7 (h.cover 7 19 (by decide))
theorem c793 : (¬ A s 196) → (¬ A s 218) → False :=
  rejectOfHit (q := fun t => s t 19) 2 8 (h.cover 8 19 (by decide))
theorem c794 : (¬ A s 218) → (¬ A s 240) → False :=
  rejectOfHit (q := fun t => s t 19) 2 9 (h.cover 9 19 (by decide))
theorem c795 : (¬ A s 240) → (¬ A s 262) → False :=
  rejectOfHit (q := fun t => s t 19) 2 10 (h.cover 10 19 (by decide))
theorem c796 : (¬ A s 262) → (¬ A s 284) → False :=
  rejectOfHit (q := fun t => s t 19) 2 11 (h.cover 11 19 (by decide))
theorem c797 : (¬ A s 284) → (¬ A s 306) → False :=
  rejectOfHit (q := fun t => s t 19) 2 12 (h.cover 12 19 (by decide))
theorem c798 : (¬ A s 306) → (¬ A s 328) → False :=
  rejectOfHit (q := fun t => s t 19) 2 13 (h.cover 13 19 (by decide))
theorem c799 : (¬ A s 328) → (¬ A s 350) → False :=
  rejectOfHit (q := fun t => s t 19) 2 14 (h.cover 14 19 (by decide))
theorem c800 : (¬ A s 350) → (¬ A s 372) → False :=
  rejectOfHit (q := fun t => s t 19) 2 15 (h.cover 15 19 (by decide))
theorem c801 : (¬ A s 372) → (¬ A s 394) → False :=
  rejectOfHit (q := fun t => s t 19) 2 16 (h.cover 16 19 (by decide))
theorem c802 : (¬ A s 21) → (¬ A s 43) → (¬ A s 65) → (¬ A s 87) → False :=
  rejectOfHit (q := fun t => s t 20) 4 0 (h.cover 0 20 (by decide))
theorem c803 : (¬ A s 43) → (¬ A s 65) → (¬ A s 87) → (¬ A s 109) → False :=
  rejectOfHit (q := fun t => s t 20) 4 1 (h.cover 1 20 (by decide))
theorem c804 : (¬ A s 65) → (¬ A s 87) → (¬ A s 109) → (¬ A s 131) → False :=
  rejectOfHit (q := fun t => s t 20) 4 2 (h.cover 2 20 (by decide))
theorem c805 : (¬ A s 87) → (¬ A s 109) → (¬ A s 131) → (¬ A s 153) → False :=
  rejectOfHit (q := fun t => s t 20) 4 3 (h.cover 3 20 (by decide))
theorem c806 : (¬ A s 109) → (¬ A s 131) → (¬ A s 153) → (¬ A s 175) → False :=
  rejectOfHit (q := fun t => s t 20) 4 4 (h.cover 4 20 (by decide))
theorem c807 : (¬ A s 131) → (¬ A s 153) → (¬ A s 175) → (¬ A s 197) → False :=
  rejectOfHit (q := fun t => s t 20) 4 5 (h.cover 5 20 (by decide))
theorem c808 : (¬ A s 153) → (¬ A s 175) → (¬ A s 197) → (¬ A s 219) → False :=
  rejectOfHit (q := fun t => s t 20) 4 6 (h.cover 6 20 (by decide))
theorem c809 : (¬ A s 175) → (¬ A s 197) → (¬ A s 219) → (¬ A s 241) → False :=
  rejectOfHit (q := fun t => s t 20) 4 7 (h.cover 7 20 (by decide))
theorem c810 : (¬ A s 197) → (¬ A s 219) → (¬ A s 241) → (¬ A s 263) → False :=
  rejectOfHit (q := fun t => s t 20) 4 8 (h.cover 8 20 (by decide))
theorem c811 : (¬ A s 219) → (¬ A s 241) → (¬ A s 263) → (¬ A s 285) → False :=
  rejectOfHit (q := fun t => s t 20) 4 9 (h.cover 9 20 (by decide))
theorem c812 : (¬ A s 241) → (¬ A s 263) → (¬ A s 285) → (¬ A s 307) → False :=
  rejectOfHit (q := fun t => s t 20) 4 10 (h.cover 10 20 (by decide))
theorem c813 : (¬ A s 263) → (¬ A s 285) → (¬ A s 307) → (¬ A s 329) → False :=
  rejectOfHit (q := fun t => s t 20) 4 11 (h.cover 11 20 (by decide))
theorem c814 : (¬ A s 285) → (¬ A s 307) → (¬ A s 329) → (¬ A s 351) → False :=
  rejectOfHit (q := fun t => s t 20) 4 12 (h.cover 12 20 (by decide))
theorem c815 : (¬ A s 307) → (¬ A s 329) → (¬ A s 351) → (¬ A s 373) → False :=
  rejectOfHit (q := fun t => s t 20) 4 13 (h.cover 13 20 (by decide))
theorem c816 : (¬ A s 329) → (¬ A s 351) → (¬ A s 373) → (¬ A s 395) → False :=
  rejectOfHit (q := fun t => s t 20) 4 14 (h.cover 14 20 (by decide))
theorem c817 : (¬ A s 22) → (¬ A s 44) → (¬ A s 66) → (¬ A s 88) → (¬ A s 110) → (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → False :=
  rejectOfHit (q := fun t => s t 21) 12 0 (h.cover 0 21 (by decide))
theorem c818 : (¬ A s 44) → (¬ A s 66) → (¬ A s 88) → (¬ A s 110) → (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → (¬ A s 286) → False :=
  rejectOfHit (q := fun t => s t 21) 12 1 (h.cover 1 21 (by decide))
theorem c819 : (¬ A s 66) → (¬ A s 88) → (¬ A s 110) → (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → (¬ A s 286) → (¬ A s 308) → False :=
  rejectOfHit (q := fun t => s t 21) 12 2 (h.cover 2 21 (by decide))
theorem c820 : (¬ A s 88) → (¬ A s 110) → (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → (¬ A s 286) → (¬ A s 308) → (¬ A s 330) → False :=
  rejectOfHit (q := fun t => s t 21) 12 3 (h.cover 3 21 (by decide))
theorem c821 : (¬ A s 110) → (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → (¬ A s 286) → (¬ A s 308) → (¬ A s 330) → (¬ A s 352) → False :=
  rejectOfHit (q := fun t => s t 21) 12 4 (h.cover 4 21 (by decide))
theorem c822 : (¬ A s 132) → (¬ A s 154) → (¬ A s 176) → (¬ A s 198) → (¬ A s 220) → (¬ A s 242) → (¬ A s 264) → (¬ A s 286) → (¬ A s 308) → (¬ A s 330) → (¬ A s 352) → (¬ A s 374) → False :=
  rejectOfHit (q := fun t => s t 21) 12 5 (h.cover 5 21 (by decide))
theorem c824 : (A s 343) → (A s 387) → False :=
  fun x0 x1 =>
  let u385 : (¬ A s 385) := fun z => c510 h z x1
  let u363 : (A s 363) := Classical.byContradiction (fun z => c678 h z u385)
  let u364 : (¬ A s 364) := fun z => c480 h u363 z
  let u386 : (¬ A s 386) := fun z => c511 h z x1
  let u341 : (¬ A s 341) := fun z => c452 h z x0
  let u342 : (¬ A s 342) := fun z => c453 h z x0
  let u319 : (A s 319) := Classical.byContradiction (fun z => c676 h z u341)
  let u320 : (A s 320) := Classical.byContradiction (fun z => c693 h z u342 u364 u386)
  c422 h u319 u320
theorem c832 : (¬ A s 205) → (¬ A s 272) → (¬ A s 295) → (¬ A s 317) → (¬ A s 296) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z x0)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h x0 z)
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u250 : (A s 250) := Classical.byContradiction (fun z => c627 h u228 z x1)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u251 : (¬ A s 251) := fun z => c331 h u250 z
  let u252 : (¬ A s 252) := fun z => c332 h u250 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h u252 z x4)
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h u208 z u252)
  let u273 : (¬ A s 273) := fun z => c362 h z u274
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  c642 h u207 u229 u251 u273 x2 x3
theorem c839 : (A s 313) → (¬ A s 269) → (¬ A s 287) → (A s 203) → False :=
  fun x0 x1 x2 x3 =>
  let u205 : (¬ A s 205) := fun z => c270 h x3 z
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u225 : (¬ A s 225) := fun z => c299 h z u227
  let u212 : (¬ A s 212) := fun z => c264 h x3 z
  let u199 : (¬ A s 199) := fun z => c262 h z x3
  let u309 : (¬ A s 309) := fun z => c407 h z x0
  let u315 : (¬ A s 315) := fun z => c415 h x0 z
  let u265 : (A s 265) := Classical.byContradiction (fun z => c535 h z x2 u309)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c613 h z u315)
  let u278 : (¬ A s 278) := fun z => c350 h u265 z
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u247 : (A s 247) := Classical.byContradiction (fun z => c588 h u225 z x1 u291)
  let u243 : (¬ A s 243) := fun z => c323 h z u244
  let u256 : (¬ A s 256) := fun z => c322 h u247 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u234 : (A s 234) := Classical.byContradiction (fun z => c710 h u212 z u256 u278)
  c292 h u221 u234
theorem c846 : (¬ A s 293) → (¬ A s 237) → (¬ A s 261) → (¬ A s 260) → (¬ A s 205) → (A s 387) → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z x4)
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h x4 z)
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u181 : (¬ A s 181) := fun z => c241 h z u183
  let u343 : (¬ A s 343) := fun z => c824 h z x5
  let u385 : (¬ A s 385) := fun z => c510 h z x5
  let u363 : (A s 363) := Classical.byContradiction (fun z => c678 h z u385)
  let u365 : (¬ A s 365) := fun z => c481 h u363 z
  let u362 : (¬ A s 362) := fun z => c479 h z u363
  let u271 : (A s 271) := Classical.byContradiction (fun z => c612 h z x0)
  let u315 : (A s 315) := Classical.byContradiction (fun z => c613 h x0 z)
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u250 : (A s 250) := Classical.byContradiction (fun z => c627 h u228 z u272)
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u251 : (¬ A s 251) := fun z => c331 h u250 z
  let u252 : (¬ A s 252) := fun z => c332 h u250 z
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h u208 z u252)
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h u252 z u296)
  let u317 : (A s 317) := Classical.byContradiction (fun z => c832 h x4 u272 u295 z u296)
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  let u231 : (¬ A s 231) := fun z => c305 h u230 z
  let u273 : (¬ A s 273) := fun z => c362 h z u274
  let u275 : (¬ A s 275) := fun z => c363 h u274 z
  let u318 : (¬ A s 318) := fun z => c420 h u317 z
  let u185 : (A s 185) := Classical.byContradiction (fun z => c641 h z u207 u229 u251 u273 u295)
  let u209 : (A s 209) := Classical.byContradiction (fun z => c671 h z u231)
  let u253 : (A s 253) := Classical.byContradiction (fun z => c672 h u231 z)
  let u297 : (A s 297) := Classical.byContradiction (fun z => c674 h u275 z)
  let u340 : (A s 340) := Classical.byContradiction (fun z => c660 h u318 z u362)
  let u186 : (¬ A s 186) := fun z => c246 h u185 z
  let u210 : (¬ A s 210) := fun z => c277 h u209 z
  let u211 : (¬ A s 211) := fun z => c278 h u209 z
  let u254 : (¬ A s 254) := fun z => c335 h u253 z
  let u255 : (¬ A s 255) := fun z => c336 h u253 z
  let u298 : (¬ A s 298) := fun z => c393 h u297 z
  let u299 : (¬ A s 299) := fun z => c394 h u297 z
  let u341 : (¬ A s 341) := fun z => c450 h u340 z
  let u164 : (A s 164) := Classical.byContradiction (fun z => c653 h z u186 u208)
  let u319 : (A s 319) := Classical.byContradiction (fun z => c676 h z u341)
  let u162 : (¬ A s 162) := fun z => c216 h z u164
  let u163 : (¬ A s 163) := fun z => c217 h z u164
  let u165 : (¬ A s 165) := fun z => c218 h u164 z
  let u320 : (¬ A s 320) := fun z => c422 h u319 z
  let u321 : (¬ A s 321) := fun z => c423 h u319 z
  let u140 : (A s 140) := Classical.byContradiction (fun z => c623 h z u162 u184)
  let u143 : (A s 143) := Classical.byContradiction (fun z => c668 h z u165)
  let u187 : (A s 187) := Classical.byContradiction (fun z => c669 h u165 z)
  let u276 : (A s 276) := Classical.byContradiction (fun z => c690 h u254 z u298 u320)
  let u139 : (¬ A s 139) := fun z => c185 h z u140
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u144 : (¬ A s 144) := fun z => c190 h u143 z
  let u145 : (¬ A s 145) := fun z => c191 h u143 z
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u277 : (¬ A s 277) := fun z => c366 h u276 z
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c606 h u139 z)
  let u166 : (A s 166) := Classical.byContradiction (fun z => c685 h u144 z u188 u210)
  let u232 : (A s 232) := Classical.byContradiction (fun z => c687 h u188 u210 z u254)
  let u115 : (¬ A s 115) := fun z => c154 h z u117
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u159 : (¬ A s 159) := fun z => c212 h z u161
  let u167 : (¬ A s 167) := fun z => c221 h u166 z
  let u233 : (¬ A s 233) := fun z => c308 h u232 z
  let u137 : (A s 137) := Classical.byContradiction (fun z => c583 h u115 z u159 u181)
  let u123 : (A s 123) := Classical.byContradiction (fun z => c699 h z u145 u167 u189 u211 u233 u255 u277 u299 u321 u343 u365)
  let u133 : (¬ A s 133) := fun z => c175 h z u137
  let u146 : (¬ A s 146) := fun z => c177 h u137 z
  let u121 : (¬ A s 121) := fun z => c162 h z u123
  let u122 : (¬ A s 122) := fun z => c163 h z u123
  let u99 : (A s 99) := Classical.byContradiction (fun z => c666 h z u121)
  let u98 : (¬ A s 98) := fun z => c131 h z u99
  let u100 : (¬ A s 100) := fun z => c132 h u99 z
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u78 : (A s 78) := Classical.byContradiction (fun z => c682 h z u100 u122 u144)
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u77 : (¬ A s 77) := fun z => c103 h z u78
  let u55 : (A s 55) := Classical.byContradiction (fun z => c664 h z u77)
  let u54 : (¬ A s 54) := fun z => c73 h z u55
  let u76 : (A s 76) := Classical.byContradiction (fun z => c648 h u54 z u98)
  let u74 : (¬ A s 74) := fun z => c100 h z u76
  let u75 : (¬ A s 75) := fun z => c101 h z u76
  let u96 : (A s 96) := Classical.byContradiction (fun z => c620 h u74 z u118)
  let u95 : (¬ A s 95) := fun z => c127 h z u96
  let u97 : (¬ A s 97) := fun z => c128 h u96 z
  let u73 : (A s 73) := Classical.byContradiction (fun z => c603 h z u95)
  let u53 : (A s 53) := Classical.byContradiction (fun z => c635 h z u75 u97 u119 u141 u163)
  let u71 : (¬ A s 71) := fun z => c96 h z u73
  let u52 : (¬ A s 52) := fun z => c70 h z u53
  let u30 : (A s 30) := Classical.byContradiction (fun z => c618 h z u52 u74)
  let u29 : (¬ A s 29) := fun z => c40 h z u30
  let u51 : (A s 51) := Classical.byContradiction (fun z => c601 h u29 z)
  let u49 : (¬ A s 49) := fun z => c67 h z u51
  let u93 : (A s 93) := Classical.byContradiction (fun z => c580 h u49 u71 z u115)
  let u89 : (¬ A s 89) := fun z => c117 h z u93
  let u102 : (¬ A s 102) := fun z => c119 h u93 z
  let u111 : (A s 111) := Classical.byContradiction (fun z => c527 h u89 z u133)
  let u124 : (¬ A s 124) := fun z => c147 h u111 z
  let u168 : (A s 168) := Classical.byContradiction (fun z => c705 h u102 u124 u146 z)
  let u80 : (A s 80) := Classical.byContradiction (fun z => c704 h z u102 u124 u146)
  let u170 : (¬ A s 170) := fun z => c223 h u168 z
  let u82 : (¬ A s 82) := fun z => c107 h u80 z
  let u148 : (A s 148) := Classical.byContradiction (fun z => c729 h z u170)
  let u192 : (A s 192) := Classical.byContradiction (fun z => c730 h u170 z)
  let u104 : (A s 104) := Classical.byContradiction (fun z => c726 h u82 z)
  let u149 : (¬ A s 149) := fun z => c196 h u148 z
  let u193 : (¬ A s 193) := fun z => c254 h u192 z
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u171 : (A s 171) := Classical.byContradiction (fun z => c746 h u149 z u193)
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z x1)
  let u127 : (A s 127) := Classical.byContradiction (fun z => c744 h u105 z u149)
  let u172 : (¬ A s 172) := fun z => c226 h u171 z
  let u173 : (¬ A s 173) := fun z => c227 h u171 z
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u217 : (¬ A s 217) := fun z => c285 h u215 z
  let u129 : (¬ A s 129) := fun z => c169 h u127 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h u217 z x2)
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u151 : (A s 151) := Classical.byContradiction (fun z => c774 h u129 z u173)
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  c762 h u150 u172 u194 u216 u238 x3
theorem c853 : (¬ A s 121) → (¬ A s 207) → (¬ A s 186) → (¬ A s 185) → (¬ A s 229) → (¬ A s 162) → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let u99 : (A s 99) := Classical.byContradiction (fun z => c666 h z x0)
  let u143 : (A s 143) := Classical.byContradiction (fun z => c667 h x0 z)
  let u98 : (¬ A s 98) := fun z => c131 h z u99
  let u142 : (¬ A s 142) := fun z => c189 h z u143
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u164 : (A s 164) := Classical.byContradiction (fun z => c652 h u142 z x2)
  let u118 : (¬ A s 118) := fun z => c158 h z u120
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u163 : (¬ A s 163) := fun z => c217 h z u164
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z x5)
  let u141 : (A s 141) := Classical.byContradiction (fun z => c638 h u119 z u163 x3 x1 x4)
  c186 h u140 u141
theorem c854 : (A s 145) → (¬ A s 122) → (¬ A s 188) → False :=
  fun x0 x1 x2 =>
  let u143 : (¬ A s 143) := fun z => c191 h z x0
  let u144 : (¬ A s 144) := fun z => c192 h z x0
  let u165 : (A s 165) := Classical.byContradiction (fun z => c668 h u143 z)
  let u166 : (A s 166) := Classical.byContradiction (fun z => c684 h x1 u144 z x2)
  c219 h u165 u166
theorem c855 : (A s 167) → (¬ A s 122) → (¬ A s 188) → False :=
  fun x0 x1 x2 =>
  let u165 : (¬ A s 165) := fun z => c220 h z x0
  let u166 : (¬ A s 166) := fun z => c221 h z x0
  let u143 : (A s 143) := Classical.byContradiction (fun z => c668 h z u165)
  let u144 : (A s 144) := Classical.byContradiction (fun z => c684 h x1 z u166 x2)
  c190 h u143 u144
theorem c859 : (A s 132) → (¬ A s 215) → False :=
  fun x0 x1 =>
  let u130 : (¬ A s 130) := fun z => c173 h z x0
  let u131 : (¬ A s 131) := fun z => c174 h z x0
  let u108 : (A s 108) := Classical.byContradiction (fun z => c789 h z u130)
  let u152 : (A s 152) := Classical.byContradiction (fun z => c790 h u130 z)
  let u107 : (¬ A s 107) := fun z => c142 h z u108
  let u109 : (¬ A s 109) := fun z => c143 h u108 z
  let u151 : (¬ A s 151) := fun z => c200 h z u152
  let u153 : (¬ A s 153) := fun z => c201 h u152 z
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u87 : (A s 87) := Classical.byContradiction (fun z => c805 h z u109 u131 u153)
  let u175 : (A s 175) := Classical.byContradiction (fun z => c806 h u109 u131 u153 z)
  let u127 : (¬ A s 127) := fun z => c169 h z u129
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u86 : (¬ A s 86) := fun z => c114 h z u87
  let u174 : (¬ A s 174) := fun z => c230 h z u175
  let u64 : (A s 64) := Classical.byContradiction (fun z => c787 h z u86)
  let u196 : (A s 196) := Classical.byContradiction (fun z => c792 h u174 z)
  let u63 : (¬ A s 63) := fun z => c84 h z u64
  let u195 : (¬ A s 195) := fun z => c258 h z u196
  let u85 : (A s 85) := Classical.byContradiction (fun z => c771 h u63 z u107)
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z u195)
  let u83 : (¬ A s 83) := fun z => c111 h z u85
  let u84 : (¬ A s 84) := fun z => c112 h z u85
  let u171 : (¬ A s 171) := fun z => c227 h z u173
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u105 : (A s 105) := Classical.byContradiction (fun z => c743 h u83 z u127)
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z x1)
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z u171)
  let u106 : (¬ A s 106) := fun z => c139 h u105 z
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u150 : (¬ A s 150) := fun z => c197 h u149 z
  c759 h u84 u106 u128 u150 u172 u194
theorem c861 : (¬ A s 170) → (¬ A s 168) → (¬ A s 212) → False :=
  fun x0 x1 x2 =>
  let u148 : (A s 148) := Classical.byContradiction (fun z => c729 h z x0)
  let u192 : (A s 192) := Classical.byContradiction (fun z => c730 h x0 z)
  let u146 : (¬ A s 146) := fun z => c194 h z u148
  let u190 : (¬ A s 190) := fun z => c252 h z u192
  c707 h u146 x1 u190 x2
theorem c864 : (A s 237) → (A s 149) → (¬ A s 195) → (¬ A s 194) → (¬ A s 132) → (¬ A s 330) → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let u151 : (¬ A s 151) := fun z => c198 h x1 z
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z x2)
  let u174 : (¬ A s 174) := fun z => c229 h u173 z
  let u196 : (A s 196) := Classical.byContradiction (fun z => c792 h u174 z)
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u152 : (A s 152) := Classical.byContradiction (fun z => c791 h z u174)
  let u154 : (¬ A s 154) := fun z => c202 h u152 z
  let u153 : (¬ A s 153) := fun z => c201 h u152 z
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u150 : (¬ A s 150) := fun z => c197 h x1 z
  let u238 : (¬ A s 238) := fun z => c313 h x0 z
  let u239 : (¬ A s 239) := fun z => c314 h x0 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h x2 z u239)
  let u216 : (¬ A s 216) := fun z => c286 h z u217
  let u218 : (¬ A s 218) := fun z => c287 h u217 z
  let u260 : (A s 260) := Classical.byContradiction (fun z => c762 h u150 u172 x3 u216 u238 z)
  let u128 : (A s 128) := Classical.byContradiction (fun z => c761 h z u150 u172 x3 u216 u238)
  let u240 : (A s 240) := Classical.byContradiction (fun z => c794 h u218 z)
  let u261 : (¬ A s 261) := fun z => c344 h u260 z
  let u129 : (¬ A s 129) := fun z => c170 h u128 z
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u283 : (A s 283) := Classical.byContradiction (fun z => c779 h u239 u261 z)
  let u107 : (A s 107) := Classical.byContradiction (fun z => c773 h z u129 u151)
  let u284 : (¬ A s 284) := fun z => c374 h u283 z
  let u108 : (¬ A s 108) := fun z => c142 h u107 z
  let u262 : (A s 262) := Classical.byContradiction (fun z => c796 h z u284)
  let u306 : (A s 306) := Classical.byContradiction (fun z => c797 h u284 z)
  let u86 : (A s 86) := Classical.byContradiction (fun z => c788 h z u108)
  let u130 : (A s 130) := Classical.byContradiction (fun z => c789 h u108 z)
  let u263 : (¬ A s 263) := fun z => c346 h u262 z
  let u264 : (¬ A s 264) := fun z => c347 h u262 z
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u308 : (¬ A s 308) := fun z => c405 h u306 z
  let u87 : (¬ A s 87) := fun z => c114 h u86 z
  let u88 : (¬ A s 88) := fun z => c115 h u86 z
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u219 : (A s 219) := Classical.byContradiction (fun z => c810 h u197 z u241 u263)
  let u285 : (A s 285) := Classical.byContradiction (fun z => c812 h u241 u263 z u307)
  let u109 : (A s 109) := Classical.byContradiction (fun z => c805 h u87 z u131 u153)
  let u175 : (A s 175) := Classical.byContradiction (fun z => c807 h u131 u153 z u197)
  let u220 : (¬ A s 220) := fun z => c290 h u219 z
  let u286 : (¬ A s 286) := fun z => c377 h u285 z
  let u110 : (¬ A s 110) := fun z => c145 h u109 z
  let u176 : (¬ A s 176) := fun z => c232 h u175 z
  c820 h u88 u110 x4 u154 u176 u198 u220 u242 u264 u286 u308 x5
theorem c867 : (¬ A s 60) → (¬ A s 257) → (¬ A s 279) → (¬ A s 235) → (¬ A s 125) → (¬ A s 147) → (¬ A s 103) → (¬ A s 102) → (¬ A s 191) → (¬ A s 169) → (¬ A s 213) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u38 : (A s 38) := Classical.byContradiction (fun z => c724 h z x0)
  let u82 : (A s 82) := Classical.byContradiction (fun z => c725 h x0 z)
  let u36 : (¬ A s 36) := fun z => c49 h z u38
  let u37 : (¬ A s 37) := fun z => c50 h z u38
  let u80 : (¬ A s 80) := fun z => c107 h z u82
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u58 : (A s 58) := Classical.byContradiction (fun z => c702 h u36 z u80 x7)
  let u59 : (A s 59) := Classical.byContradiction (fun z => c717 h u37 z u81 x6 x4 x5 x9 x8 x10 x3 x1 x2)
  c77 h u58 u59
theorem c874 : (A s 278) → (¬ A s 81) → (¬ A s 59) → (¬ A s 103) → (¬ A s 301) → (¬ A s 213) → (¬ A s 147) → (¬ A s 169) → (¬ A s 125) → (¬ A s 235) → (¬ A s 191) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u279 : (¬ A s 279) := fun z => c367 h x0 z
  let u280 : (¬ A s 280) := fun z => c368 h x0 z
  let u257 : (A s 257) := Classical.byContradiction (fun z => c718 h x2 x1 x3 x8 x6 x7 x10 x5 x9 z u279 x4)
  let u258 : (A s 258) := Classical.byContradiction (fun z => c734 h z u280)
  c340 h u257 u258
theorem c875 : (A s 104) → (A s 302) → (¬ A s 213) → (¬ A s 147) → (¬ A s 169) → (¬ A s 127) → (¬ A s 125) → (¬ A s 124) → (¬ A s 235) → (¬ A s 234) → (¬ A s 191) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u301 : (¬ A s 301) := fun z => c398 h z x1
  let u300 : (¬ A s 300) := fun z => c397 h z x1
  let u102 : (¬ A s 102) := fun z => c136 h z x0
  let u103 : (¬ A s 103) := fun z => c137 h z x0
  let u105 : (¬ A s 105) := fun z => c138 h x0 z
  let u83 : (A s 83) := Classical.byContradiction (fun z => c743 h z u105 x5)
  let u82 : (¬ A s 82) := fun z => c109 h z u83
  let u60 : (A s 60) := Classical.byContradiction (fun z => c725 h z u82)
  let u58 : (¬ A s 58) := fun z => c78 h z u60
  let u59 : (¬ A s 59) := fun z => c79 h z u60
  let u80 : (A s 80) := Classical.byContradiction (fun z => c703 h u58 z u102 x7)
  let u81 : (¬ A s 81) := fun z => c106 h u80 z
  let u278 : (¬ A s 278) := fun z => c874 h z u81 u59 u103 u301 x2 x3 x4 x6 x8 x10
  let u256 : (A s 256) := Classical.byContradiction (fun z => c711 h x9 z u278 u300)
  let u257 : (¬ A s 257) := fun z => c338 h u256 z
  let u258 : (¬ A s 258) := fun z => c339 h u256 z
  let u279 : (A s 279) := Classical.byContradiction (fun z => c718 h u59 u81 u103 x6 x3 x4 x10 x2 x8 u257 z u301)
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h u258 z)
  c369 h u279 u280
theorem c876 : (A s 256) → (¬ A s 203) → (¬ A s 199) → (¬ A s 133) → (¬ A s 354) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u376 : (A s 376) := Classical.byContradiction (fun z => c555 h x4 z)
  let u378 : (¬ A s 378) := fun z => c499 h u376 z
  let u377 : (¬ A s 377) := fun z => c498 h u376 z
  let u332 : (A s 332) := Classical.byContradiction (fun z => c554 h z x4)
  let u334 : (¬ A s 334) := fun z => c441 h u332 z
  let u333 : (¬ A s 333) := fun z => c440 h u332 z
  let u243 : (¬ A s 243) := fun z => c321 h z x0
  let u247 : (¬ A s 247) := fun z => c322 h z x0
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h x2 z u243)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c586 h z x1 u225 u247)
  let u269 : (A s 269) := Classical.byContradiction (fun z => c587 h x1 u225 u247 z)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u177 : (¬ A s 177) := fun z => c233 h z u181
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h x3 z u177)
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u156 : (¬ A s 156) := fun z => c207 h u155 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z u156)
  let u178 : (A s 178) := Classical.byContradiction (fun z => c546 h u156 z)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u312 : (¬ A s 312) := fun z => c412 h u310 z
  let u157 : (A s 157) := Classical.byContradiction (fun z => c562 h u135 z u179 u201)
  let u223 : (A s 223) := Classical.byContradiction (fun z => c564 h u179 u201 z u245)
  let u355 : (A s 355) := Classical.byContradiction (fun z => c570 h u311 u333 z u377)
  let u289 : (A s 289) := Classical.byContradiction (fun z => c568 h u267 z u311 u333)
  let u158 : (¬ A s 158) := fun z => c210 h u157 z
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u356 : (¬ A s 356) := fun z => c471 h u355 z
  let u290 : (¬ A s 290) := fun z => c384 h u289 z
  c577 h u136 u158 u180 u202 u224 u246 u268 u290 u312 u334 u356 u378
theorem c877 : (¬ A s 156) → (¬ A s 290) → (¬ A s 356) → (¬ A s 224) → (¬ A s 312) → (¬ A s 268) → (¬ A s 246) → (¬ A s 202) → (¬ A s 201) → (¬ A s 354) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let u376 : (A s 376) := Classical.byContradiction (fun z => c555 h x9 z)
  let u378 : (¬ A s 378) := fun z => c499 h u376 z
  let u332 : (A s 332) := Classical.byContradiction (fun z => c554 h z x9)
  let u334 : (¬ A s 334) := fun z => c441 h u332 z
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z x0)
  let u178 : (A s 178) := Classical.byContradiction (fun z => c546 h x0 z)
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u157 : (A s 157) := Classical.byContradiction (fun z => c562 h u135 z u179 x8)
  let u158 : (A s 158) := Classical.byContradiction (fun z => c577 h u136 z u180 x7 x3 x6 x5 x1 x4 u334 x2 u378)
  c210 h u157 u158
theorem c878 : (¬ A s 243) → (¬ A s 265) → (¬ A s 199) → (¬ A s 133) → (¬ A s 354) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u376 : (A s 376) := Classical.byContradiction (fun z => c555 h x4 z)
  let u378 : (¬ A s 378) := fun z => c499 h u376 z
  let u377 : (¬ A s 377) := fun z => c498 h u376 z
  let u332 : (A s 332) := Classical.byContradiction (fun z => c554 h z x4)
  let u334 : (¬ A s 334) := fun z => c441 h u332 z
  let u333 : (¬ A s 333) := fun z => c440 h u332 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h x2 z x0)
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h x0 x1 z)
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u312 : (¬ A s 312) := fun z => c412 h u310 z
  let u223 : (A s 223) := Classical.byContradiction (fun z => c565 h u201 z u245 u267)
  let u355 : (A s 355) := Classical.byContradiction (fun z => c570 h u311 u333 z u377)
  let u289 : (A s 289) := Classical.byContradiction (fun z => c568 h u267 z u311 u333)
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u356 : (¬ A s 356) := fun z => c471 h u355 z
  let u290 : (¬ A s 290) := fun z => c384 h u289 z
  let u156 : (A s 156) := Classical.byContradiction (fun z => c877 h z u290 u356 u224 u312 u268 u246 u202 u201 x4)
  let u155 : (¬ A s 155) := fun z => c207 h z u156
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u111 : (A s 111) := Classical.byContradiction (fun z => c528 h z x3 u155)
  let u112 : (¬ A s 112) := fun z => c149 h u111 z
  let u134 : (A s 134) := Classical.byContradiction (fun z => c544 h u112 z)
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u179 : (A s 179) := Classical.byContradiction (fun z => c562 h u135 u157 z u201)
  let u180 : (A s 180) := Classical.byContradiction (fun z => c577 h u136 u158 z u202 u224 u246 u268 u290 u312 u334 u356 u378)
  c239 h u179 u180
theorem c879 : (A s 310) → (¬ A s 114) → (¬ A s 136) → (¬ A s 92) → (¬ A s 180) → (¬ A s 246) → (¬ A s 202) → (¬ A s 158) → (¬ A s 268) → (¬ A s 267) → (¬ A s 224) → (A s 332) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let u334 : (¬ A s 334) := fun z => c441 h x11 z
  let u333 : (¬ A s 333) := fun z => c440 h x11 z
  let u311 : (¬ A s 311) := fun z => c411 h x0 z
  let u312 : (¬ A s 312) := fun z => c412 h x0 z
  let u289 : (A s 289) := Classical.byContradiction (fun z => c568 h x9 z u311 u333)
  let u290 : (A s 290) := Classical.byContradiction (fun z => c575 h x3 x1 x2 x7 x4 x6 x10 x5 x8 z u312 u334)
  c384 h u289 u290
theorem c887 : (A s 214) → (¬ A s 193) → (¬ A s 190) → (¬ A s 234) → False :=
  fun x0 x1 x2 x3 =>
  let u212 : (¬ A s 212) := fun z => c281 h z x0
  let u215 : (¬ A s 215) := fun z => c283 h x0 z
  let u256 : (A s 256) := Classical.byContradiction (fun z => c709 h x2 u212 x3 z)
  let u237 : (A s 237) := Classical.byContradiction (fun z => c748 h x1 u215 z)
  let u258 : (¬ A s 258) := fun z => c339 h u256 z
  let u236 : (¬ A s 236) := fun z => c312 h z u237
  c733 h u236 u258
theorem c893 : (A s 287) → (¬ A s 353) → (¬ A s 313) → (¬ A s 357) → False :=
  fun x0 x1 x2 x3 =>
  let u291 : (¬ A s 291) := fun z => c378 h x0 z
  let u288 : (¬ A s 288) := fun z => c381 h x0 z
  let u335 : (A s 335) := Classical.byContradiction (fun z => c591 h u291 x2 z x3)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u331 : (¬ A s 331) := fun z => c436 h z u335
  let u309 : (¬ A s 309) := fun z => c410 h z u310
  c537 h u309 u331 x1
theorem c904 : (A s 133) → (¬ A s 124) → (¬ A s 268) → (¬ A s 202) → (¬ A s 224) → (¬ A s 180) → (¬ A s 179) → (¬ A s 290) → (¬ A s 246) → (¬ A s 168) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let u146 : (¬ A s 146) := fun z => c176 h x0 z
  let u134 : (¬ A s 134) := fun z => c178 h x0 z
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u111 : (¬ A s 111) := fun z => c149 h z u112
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u135 : (A s 135) := Classical.byContradiction (fun z => c561 h u113 z u157 x6)
  let u136 : (¬ A s 136) := fun z => c181 h u135 z
  let u102 : (A s 102) := Classical.byContradiction (fun z => c705 h z x1 u146 x9)
  let u89 : (¬ A s 89) := fun z => c118 h z u102
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z u89 u111)
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u46 : (A s 46) := Classical.byContradiction (fun z => c541 h z u68)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c542 h u68 z)
  let u47 : (¬ A s 47) := fun z => c63 h u46 z
  let u48 : (¬ A s 48) := fun z => c64 h u46 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u69 : (A s 69) := Classical.byContradiction (fun z => c558 h u47 z u91 u113)
  let u70 : (A s 70) := Classical.byContradiction (fun z => c573 h u48 z u92 u114 u136 u158 x5 x3 x4 x8 x2 x7)
  c94 h u69 u70
theorem c912 : (¬ A s 250) → (¬ A s 317) → (¬ A s 294) → (¬ A s 318) → (¬ A s 183) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u205 : (A s 205) := Classical.byContradiction (fun z => c608 h x4 z)
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z x4)
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u228 : (A s 228) := Classical.byContradiction (fun z => c626 h u206 z x0)
  let u272 : (A s 272) := Classical.byContradiction (fun z => c628 h x0 z x2)
  let u229 : (¬ A s 229) := fun z => c302 h u228 z
  let u230 : (¬ A s 230) := fun z => c303 h u228 z
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u274 : (¬ A s 274) := fun z => c361 h u272 z
  let u208 : (A s 208) := Classical.byContradiction (fun z => c654 h u186 z u230)
  let u296 : (A s 296) := Classical.byContradiction (fun z => c658 h u274 z x3)
  let u252 : (A s 252) := Classical.byContradiction (fun z => c656 h u230 z u274)
  let u207 : (¬ A s 207) := fun z => c275 h z u208
  let u295 : (¬ A s 295) := fun z => c391 h z u296
  let u251 : (¬ A s 251) := fun z => c333 h z u252
  c642 h u207 u229 u251 u273 u295 x1
theorem c916 : (A s 60) → (¬ A s 81) → (¬ A s 80) → (A s 278) → (¬ A s 301) → (¬ A s 147) → (¬ A s 125) → (¬ A s 124) → (¬ A s 235) → (¬ A s 191) → (¬ A s 213) → (¬ A s 169) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let u58 : (¬ A s 58) := fun z => c78 h z x0
  let u59 : (¬ A s 59) := fun z => c79 h z x0
  let u102 : (A s 102) := Classical.byContradiction (fun z => c703 h u58 x2 z x7)
  let u103 : (A s 103) := Classical.byContradiction (fun z => c874 h x3 x1 u59 z x4 x10 x5 x11 x6 x8 x9)
  c135 h u102 u103
theorem c920 : (¬ A s 368) → (¬ A s 88) → (¬ A s 132) → (¬ A s 198) → (¬ A s 44) → (¬ A s 220) → (¬ A s 219) → (¬ A s 176) → (¬ A s 66) → (¬ A s 154) → (¬ A s 110) → (¬ A s 283) → (¬ A s 282) → (¬ A s 217) → (¬ A s 303) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
  let u346 : (A s 346) := Classical.byContradiction (fun z => c738 h z x0)
  let u390 : (A s 390) := Classical.byContradiction (fun z => c739 h x0 z)
  let u347 : (¬ A s 347) := fun z => c457 h u346 z
  let u391 : (¬ A s 391) := fun z => c515 h u390 z
  let u369 : (A s 369) := Classical.byContradiction (fun z => c755 h u347 z u391)
  let u325 : (A s 325) := Classical.byContradiction (fun z => c753 h x14 z u347)
  let u370 : (¬ A s 370) := fun z => c487 h u369 z
  let u371 : (¬ A s 371) := fun z => c488 h u369 z
  let u326 : (¬ A s 326) := fun z => c429 h u325 z
  let u327 : (¬ A s 327) := fun z => c430 h u325 z
  let u349 : (A s 349) := Classical.byContradiction (fun z => c783 h u327 z u371)
  let u305 : (A s 305) := Classical.byContradiction (fun z => c781 h x11 z u327)
  let u348 : (¬ A s 348) := fun z => c460 h z u349
  let u304 : (¬ A s 304) := fun z => c402 h z u305
  let u306 : (¬ A s 306) := fun z => c403 h u305 z
  let u260 : (A s 260) := Classical.byContradiction (fun z => c767 h z x12 u304 u326 u348 u370)
  let u284 : (A s 284) := Classical.byContradiction (fun z => c797 h z u306)
  let u261 : (¬ A s 261) := fun z => c344 h u260 z
  let u285 : (¬ A s 285) := fun z => c375 h u284 z
  let u286 : (¬ A s 286) := fun z => c376 h u284 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h x13 z u261)
  let u240 : (¬ A s 240) := fun z => c316 h u239 z
  let u262 : (A s 262) := Classical.byContradiction (fun z => c795 h u240 z)
  let u263 : (¬ A s 263) := fun z => c346 h u262 z
  let u264 : (¬ A s 264) := fun z => c347 h u262 z
  let u241 : (A s 241) := Classical.byContradiction (fun z => c811 h x6 z u263 u285)
  let u242 : (A s 242) := Classical.byContradiction (fun z => c818 h x4 x8 x1 x10 x2 x9 x7 x3 x5 z u264 u286)
  c319 h u241 u242
theorem c921 : (A s 344) → (¬ A s 367) → (¬ A s 213) → (¬ A s 191) → (¬ A s 301) → (¬ A s 257) → (¬ A s 279) → (A s 146) → (¬ A s 235) → (¬ A s 169) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let u148 : (¬ A s 148) := fun z => c194 h x7 z
  let u126 : (A s 126) := Classical.byContradiction (fun z => c728 h z u148)
  let u125 : (¬ A s 125) := fun z => c166 h z u126
  let u147 : (¬ A s 147) := fun z => c193 h x7 z
  let u345 : (¬ A s 345) := fun z => c454 h x0 z
  let u346 : (¬ A s 346) := fun z => c455 h x0 z
  let u323 : (A s 323) := Classical.byContradiction (fun z => c721 h u125 u147 x9 x3 x2 x8 x5 x6 x4 z u345 x1)
  let u324 : (A s 324) := Classical.byContradiction (fun z => c737 h z u346)
  c427 h u323 u324
theorem c922 : (A s 278) → (¬ A s 322) → (A s 146) → (A s 236) → (A s 170) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u171 : (¬ A s 171) := fun z => c225 h x4 z
  let u148 : (¬ A s 148) := fun z => c194 h x2 z
  let u126 : (A s 126) := Classical.byContradiction (fun z => c728 h z u148)
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z u171)
  let u151 : (¬ A s 151) := fun z => c198 h u149 z
  let u150 : (¬ A s 150) := fun z => c197 h u149 z
  let u125 : (¬ A s 125) := fun z => c166 h z u126
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u147 : (¬ A s 147) := fun z => c193 h x2 z
  let u237 : (¬ A s 237) := fun z => c312 h x3 z
  let u235 : (¬ A s 235) := fun z => c311 h z x3
  let u234 : (¬ A s 234) := fun z => c310 h z x3
  let u169 : (¬ A s 169) := fun z => c224 h z x4
  let u168 : (¬ A s 168) := fun z => c223 h z x4
  let u279 : (¬ A s 279) := fun z => c367 h x0 z
  let u280 : (¬ A s 280) := fun z => c368 h x0 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c734 h z u280)
  let u302 : (A s 302) := Classical.byContradiction (fun z => c735 h u280 z)
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u301 : (¬ A s 301) := fun z => c398 h z u302
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u215 : (A s 215) := Classical.byContradiction (fun z => c749 h z u237 u259)
  let u281 : (A s 281) := Classical.byContradiction (fun z => c750 h u237 u259 z)
  let u214 : (¬ A s 214) := fun z => c283 h z u215
  let u217 : (¬ A s 217) := fun z => c285 h u215 z
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u192 : (A s 192) := Classical.byContradiction (fun z => c731 h z u214)
  let u190 : (¬ A s 190) := fun z => c252 h z u192
  let u191 : (¬ A s 191) := fun z => c253 h z u192
  let u212 : (A s 212) := Classical.byContradiction (fun z => c708 h u168 u190 z u234)
  let u213 : (¬ A s 213) := fun z => c280 h u212 z
  let u104 : (¬ A s 104) := fun z => c875 h z u302 u213 u147 u169 u127 u125 u124 u235 u234 u191
  let u82 : (A s 82) := Classical.byContradiction (fun z => c726 h z u104)
  let u80 : (¬ A s 80) := fun z => c107 h z u82
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u83 : (¬ A s 83) := fun z => c109 h u82 z
  let u60 : (¬ A s 60) := fun z => c916 h z u81 u80 x0 u301 u147 u125 u124 u235 u191 u213 u169
  let u105 : (A s 105) := Classical.byContradiction (fun z => c743 h u83 z u127)
  let u38 : (A s 38) := Classical.byContradiction (fun z => c724 h z u60)
  let u106 : (¬ A s 106) := fun z => c139 h u105 z
  let u107 : (¬ A s 107) := fun z => c140 h u105 z
  let u39 : (¬ A s 39) := fun z => c51 h u38 z
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u61 : (A s 61) := Classical.byContradiction (fun z => c741 h u39 z u83)
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u130 : (¬ A s 130) := fun z => c171 h u129 z
  let u62 : (¬ A s 62) := fun z => c81 h u61 z
  let u63 : (¬ A s 63) := fun z => c82 h u61 z
  let u108 : (A s 108) := Classical.byContradiction (fun z => c789 h z u130)
  let u152 : (A s 152) := Classical.byContradiction (fun z => c790 h u130 z)
  let u85 : (A s 85) := Classical.byContradiction (fun z => c771 h u63 z u107)
  let u109 : (¬ A s 109) := fun z => c143 h u108 z
  let u110 : (¬ A s 110) := fun z => c144 h u108 z
  let u153 : (¬ A s 153) := fun z => c201 h u152 z
  let u154 : (¬ A s 154) := fun z => c202 h u152 z
  let u84 : (¬ A s 84) := fun z => c112 h z u85
  let u86 : (¬ A s 86) := fun z => c113 h u85 z
  let u172 : (A s 172) := Classical.byContradiction (fun z => c758 h u62 u84 u106 u128 u150 z)
  let u40 : (A s 40) := Classical.byContradiction (fun z => c757 h z u62 u84 u106 u128 u150)
  let u64 : (A s 64) := Classical.byContradiction (fun z => c787 h z u86)
  let u173 : (¬ A s 173) := fun z => c228 h u172 z
  let u41 : (¬ A s 41) := fun z => c54 h u40 z
  let u65 : (¬ A s 65) := fun z => c85 h u64 z
  let u66 : (¬ A s 66) := fun z => c86 h u64 z
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u19 : (A s 19) := Classical.byContradiction (fun z => c769 h z u41 u63)
  let u196 : (¬ A s 196) := fun z => c258 h u195 z
  let u20 : (¬ A s 20) := fun z => c26 h u19 z
  let u174 : (A s 174) := Classical.byContradiction (fun z => c792 h z u196)
  let u218 : (A s 218) := Classical.byContradiction (fun z => c793 h u196 z)
  let u42 : (A s 42) := Classical.byContradiction (fun z => c785 h u20 z)
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u219 : (¬ A s 219) := fun z => c288 h u218 z
  let u220 : (¬ A s 220) := fun z => c289 h u218 z
  let u43 : (¬ A s 43) := fun z => c56 h u42 z
  let u44 : (¬ A s 44) := fun z => c57 h u42 z
  let u197 : (A s 197) := Classical.byContradiction (fun z => c808 h u153 u175 z u219)
  let u131 : (A s 131) := Classical.byContradiction (fun z => c806 h u109 z u153 u175)
  let u87 : (A s 87) := Classical.byContradiction (fun z => c803 h u43 u65 z u109)
  let u198 : (¬ A s 198) := fun z => c261 h u197 z
  let u132 : (¬ A s 132) := fun z => c174 h u131 z
  let u88 : (¬ A s 88) := fun z => c116 h u87 z
  let u368 : (A s 368) := Classical.byContradiction (fun z => c920 h z u88 u132 u198 u44 u220 u219 u176 u66 u154 u110 u283 u282 u217 u303)
  let u366 : (¬ A s 366) := fun z => c484 h z u368
  let u367 : (¬ A s 367) := fun z => c485 h z u368
  let u344 : (¬ A s 344) := fun z => c921 h z u367 u213 u191 u301 u257 u279 x2 u235 u169
  c714 h u300 x1 u344 u366
theorem c923 : (¬ A s 256) → (¬ A s 278) → (A s 146) → (A s 236) → (¬ A s 171) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u148 : (¬ A s 148) := fun z => c194 h x2 z
  let u126 : (A s 126) := Classical.byContradiction (fun z => c728 h z u148)
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z x4)
  let u151 : (¬ A s 151) := fun z => c198 h u149 z
  let u150 : (¬ A s 150) := fun z => c197 h u149 z
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u137 : (¬ A s 137) := fun z => c177 h z x2
  let u133 : (¬ A s 133) := fun z => c176 h z x2
  let u237 : (¬ A s 237) := fun z => c312 h x3 z
  let u234 : (¬ A s 234) := fun z => c310 h z x3
  let u300 : (A s 300) := Classical.byContradiction (fun z => c711 h u234 x0 x1 z)
  let u212 : (A s 212) := Classical.byContradiction (fun z => c710 h z u234 x0 x1)
  let u302 : (¬ A s 302) := fun z => c397 h u300 z
  let u199 : (¬ A s 199) := fun z => c263 h z u212
  let u203 : (¬ A s 203) := fun z => c264 h z u212
  let u214 : (¬ A s 214) := fun z => c281 h u212 z
  let u280 : (A s 280) := Classical.byContradiction (fun z => c735 h z u302)
  let u324 : (A s 324) := Classical.byContradiction (fun z => c736 h u302 z)
  let u192 : (A s 192) := Classical.byContradiction (fun z => c731 h z u214)
  let u281 : (¬ A s 281) := fun z => c370 h u280 z
  let u325 : (¬ A s 325) := fun z => c428 h u324 z
  let u193 : (¬ A s 193) := fun z => c254 h u192 z
  let u259 : (A s 259) := Classical.byContradiction (fun z => c750 h u237 z u281)
  let u303 : (A s 303) := Classical.byContradiction (fun z => c752 h u281 z u325)
  let u215 : (A s 215) := Classical.byContradiction (fun z => c747 h x4 u193 z)
  let u260 : (¬ A s 260) := fun z => c342 h u259 z
  let u261 : (¬ A s 261) := fun z => c343 h u259 z
  let u304 : (¬ A s 304) := fun z => c400 h u303 z
  let u305 : (¬ A s 305) := fun z => c401 h u303 z
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u217 : (¬ A s 217) := fun z => c285 h u215 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h u217 z u261)
  let u283 : (A s 283) := Classical.byContradiction (fun z => c780 h u261 z u305)
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u240 : (¬ A s 240) := fun z => c316 h u239 z
  let u282 : (¬ A s 282) := fun z => c373 h z u283
  let u284 : (¬ A s 284) := fun z => c374 h u283 z
  let u218 : (A s 218) := Classical.byContradiction (fun z => c794 h z u240)
  let u262 : (A s 262) := Classical.byContradiction (fun z => c795 h u240 z)
  let u194 : (A s 194) := Classical.byContradiction (fun z => c764 h z u216 u238 u260 u282 u304)
  let u326 : (A s 326) := Classical.byContradiction (fun z => c765 h u216 u238 u260 u282 u304 z)
  let u306 : (A s 306) := Classical.byContradiction (fun z => c797 h u284 z)
  let u219 : (¬ A s 219) := fun z => c288 h u218 z
  let u220 : (¬ A s 220) := fun z => c289 h u218 z
  let u263 : (¬ A s 263) := fun z => c346 h u262 z
  let u264 : (¬ A s 264) := fun z => c347 h u262 z
  let u195 : (¬ A s 195) := fun z => c257 h u194 z
  let u327 : (¬ A s 327) := fun z => c431 h u326 z
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u308 : (¬ A s 308) := fun z => c405 h u306 z
  let u173 : (A s 173) := Classical.byContradiction (fun z => c776 h z u195 u217)
  let u349 : (A s 349) := Classical.byContradiction (fun z => c782 h u305 u327 z)
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u174 : (¬ A s 174) := fun z => c229 h u173 z
  let u350 : (¬ A s 350) := fun z => c461 h u349 z
  let u152 : (A s 152) := Classical.byContradiction (fun z => c791 h z u174)
  let u196 : (A s 196) := Classical.byContradiction (fun z => c792 h u174 z)
  let u328 : (A s 328) := Classical.byContradiction (fun z => c799 h z u350)
  let u372 : (A s 372) := Classical.byContradiction (fun z => c800 h u350 z)
  let u153 : (¬ A s 153) := fun z => c201 h u152 z
  let u154 : (¬ A s 154) := fun z => c202 h u152 z
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u329 : (¬ A s 329) := fun z => c433 h u328 z
  let u330 : (¬ A s 330) := fun z => c434 h u328 z
  let u373 : (¬ A s 373) := fun z => c491 h u372 z
  let u374 : (¬ A s 374) := fun z => c492 h u372 z
  let u175 : (A s 175) := Classical.byContradiction (fun z => c808 h u153 z u197 u219)
  let u241 : (A s 241) := Classical.byContradiction (fun z => c810 h u197 u219 z u263)
  let u351 : (A s 351) := Classical.byContradiction (fun z => c815 h u307 u329 z u373)
  let u285 : (A s 285) := Classical.byContradiction (fun z => c813 h u263 z u307 u329)
  let u176 : (¬ A s 176) := fun z => c232 h u175 z
  let u242 : (¬ A s 242) := fun z => c319 h u241 z
  let u352 : (¬ A s 352) := fun z => c464 h u351 z
  let u286 : (¬ A s 286) := fun z => c377 h u285 z
  let u132 : (A s 132) := Classical.byContradiction (fun z => c822 h z u154 u176 u198 u220 u242 u264 u286 u308 u330 u352 u374)
  let u130 : (¬ A s 130) := fun z => c173 h z u132
  let u131 : (¬ A s 131) := fun z => c174 h z u132
  let u108 : (A s 108) := Classical.byContradiction (fun z => c789 h z u130)
  let u107 : (¬ A s 107) := fun z => c142 h z u108
  let u109 : (¬ A s 109) := fun z => c143 h u108 z
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u87 : (A s 87) := Classical.byContradiction (fun z => c805 h z u109 u131 u153)
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u86 : (¬ A s 86) := fun z => c114 h z u87
  let u64 : (A s 64) := Classical.byContradiction (fun z => c787 h z u86)
  let u63 : (¬ A s 63) := fun z => c84 h z u64
  let u85 : (A s 85) := Classical.byContradiction (fun z => c771 h u63 z u107)
  let u83 : (¬ A s 83) := fun z => c111 h z u85
  let u84 : (¬ A s 84) := fun z => c112 h z u85
  let u105 : (A s 105) := Classical.byContradiction (fun z => c743 h u83 z u127)
  let u104 : (¬ A s 104) := fun z => c138 h z u105
  let u106 : (¬ A s 106) := fun z => c139 h u105 z
  let u82 : (A s 82) := Classical.byContradiction (fun z => c726 h z u104)
  let u62 : (A s 62) := Classical.byContradiction (fun z => c758 h z u84 u106 u128 u150 u172)
  let u80 : (¬ A s 80) := fun z => c107 h z u82
  let u61 : (¬ A s 61) := fun z => c81 h z u62
  let u39 : (A s 39) := Classical.byContradiction (fun z => c741 h z u61 u83)
  let u38 : (¬ A s 38) := fun z => c51 h z u39
  let u60 : (A s 60) := Classical.byContradiction (fun z => c724 h u38 z)
  let u58 : (¬ A s 58) := fun z => c78 h z u60
  let u102 : (A s 102) := Classical.byContradiction (fun z => c703 h u58 u80 z u124)
  let u89 : (¬ A s 89) := fun z => c118 h z u102
  let u93 : (¬ A s 93) := fun z => c119 h z u102
  let u111 : (A s 111) := Classical.byContradiction (fun z => c527 h u89 z u133)
  let u115 : (¬ A s 115) := fun z => c146 h u111 z
  let u112 : (¬ A s 112) := fun z => c149 h u111 z
  let u159 : (A s 159) := Classical.byContradiction (fun z => c582 h u93 u115 u137 z)
  let u71 : (A s 71) := Classical.byContradiction (fun z => c581 h z u93 u115 u137)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c543 h z u112)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c544 h u112 z)
  let u155 : (¬ A s 155) := fun z => c204 h z u159
  let u161 : (¬ A s 161) := fun z => c212 h u159 z
  let u67 : (¬ A s 67) := fun z => c88 h z u71
  let u73 : (¬ A s 73) := fun z => c96 h u71 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u177 : (A s 177) := Classical.byContradiction (fun z => c529 h u133 u155 z)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c606 h z u161)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c607 h u161 z)
  let u45 : (A s 45) := Classical.byContradiction (fun z => c525 h z u67 u89)
  let u51 : (A s 51) := Classical.byContradiction (fun z => c602 h z u73)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c603 h u73 z)
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u178 : (¬ A s 178) := fun z => c236 h u177 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u46 : (¬ A s 46) := fun z => c62 h u45 z
  let u52 : (¬ A s 52) := fun z => c69 h u51 z
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u24 : (A s 24) := Classical.byContradiction (fun z => c540 h z u46)
  let u68 : (A s 68) := Classical.byContradiction (fun z => c541 h u46 z)
  let u74 : (A s 74) := Classical.byContradiction (fun z => c619 h u52 z u96)
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u25 : (¬ A s 25) := fun z => c34 h u24 z
  let u26 : (¬ A s 26) := fun z => c35 h u24 z
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u75 : (¬ A s 75) := fun z => c99 h u74 z
  let u76 : (¬ A s 76) := fun z => c100 h u74 z
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u113 : (A s 113) := Classical.byContradiction (fun z => c560 h u91 z u135 u157)
  let u179 : (A s 179) := Classical.byContradiction (fun z => c562 h u135 u157 z u201)
  let u47 : (A s 47) := Classical.byContradiction (fun z => c557 h u25 z u69 u91)
  let u98 : (A s 98) := Classical.byContradiction (fun z => c649 h u76 z u120)
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u114 : (¬ A s 114) := fun z => c152 h u113 z
  let u180 : (¬ A s 180) := fun z => c239 h u179 z
  let u48 : (¬ A s 48) := fun z => c65 h u47 z
  let u97 : (¬ A s 97) := fun z => c130 h z u98
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u185 : (A s 185) := Classical.byContradiction (fun z => c636 h u75 u97 u119 u141 u163 z)
  let u186 : (¬ A s 186) := fun z => c246 h u185 z
  let u208 : (A s 208) := Classical.byContradiction (fun z => c653 h u164 u186 z)
  let u206 : (¬ A s 206) := fun z => c274 h z u208
  let u228 : (A s 228) := Classical.byContradiction (fun z => c625 h u184 u206 z)
  let u227 : (¬ A s 227) := fun z => c301 h z u228
  let u249 : (A s 249) := Classical.byContradiction (fun z => c610 h u227 z)
  let u247 : (¬ A s 247) := fun z => c328 h z u249
  let u225 : (A s 225) := Classical.byContradiction (fun z => c586 h u181 u203 z u247)
  let u221 : (¬ A s 221) := fun z => c291 h z u225
  let u243 : (A s 243) := Classical.byContradiction (fun z => c532 h u199 u221 z)
  let u244 : (¬ A s 244) := fun z => c323 h u243 z
  let u222 : (A s 222) := Classical.byContradiction (fun z => c549 h z u244)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c550 h u244 z)
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u246 : (A s 246) := Classical.byContradiction (fun z => c572 h u26 u48 u70 u92 u114 u136 u158 u180 u202 u224 z u268)
  let u245 : (A s 245) := Classical.byContradiction (fun z => c565 h u201 u223 z u267)
  c326 h u245 u246
theorem c924 : (A s 212) → (A s 256) → (¬ A s 278) → (¬ A s 322) → (¬ A s 133) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u247 : (¬ A s 247) := fun z => c322 h z x1
  let u243 : (¬ A s 243) := fun z => c321 h z x1
  let u199 : (¬ A s 199) := fun z => c263 h z x0
  let u203 : (¬ A s 203) := fun z => c264 h z x0
  let u354 : (A s 354) := Classical.byContradiction (fun z => c876 h x1 u203 u199 x4 z)
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u353 : (¬ A s 353) := fun z => c468 h z u354
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u269 : (A s 269) := Classical.byContradiction (fun z => c587 h u203 u225 u247 z)
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u300 : (¬ A s 300) := fun z => c379 h u287 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u344 : (A s 344) := Classical.byContradiction (fun z => c713 h x2 u300 x3 z)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u331 : (¬ A s 331) := fun z => c437 h z u344
  let u309 : (¬ A s 309) := fun z => c410 h z u310
  c537 h u309 u331 u353
theorem c925 : (¬ A s 322) → (A s 146) → (A s 236) → (A s 170) → False :=
  fun x0 x1 x2 x3 =>
  let u137 : (¬ A s 137) := fun z => c177 h z x1
  let u133 : (¬ A s 133) := fun z => c176 h z x1
  let u234 : (¬ A s 234) := fun z => c310 h z x2
  let u171 : (¬ A s 171) := fun z => c225 h x3 z
  let u168 : (¬ A s 168) := fun z => c223 h z x3
  let u278 : (¬ A s 278) := fun z => c922 h z x0 x1 x2 x3
  let u256 : (A s 256) := Classical.byContradiction (fun z => c923 h z u278 x1 x2 u171)
  let u243 : (¬ A s 243) := fun z => c321 h z u256
  let u247 : (¬ A s 247) := fun z => c322 h z u256
  let u212 : (¬ A s 212) := fun z => c924 h z u256 u278 x0 u133
  let u190 : (A s 190) := Classical.byContradiction (fun z => c708 h u168 z u212 u234)
  let u177 : (¬ A s 177) := fun z => c234 h z u190
  let u181 : (¬ A s 181) := fun z => c235 h z u190
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h u133 z u177)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u203 : (A s 203) := Classical.byContradiction (fun z => c584 h u137 u159 u181 z)
  let u115 : (A s 115) := Classical.byContradiction (fun z => c583 h z u137 u159 u181)
  let u199 : (¬ A s 199) := fun z => c262 h z u203
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u117 : (¬ A s 117) := fun z => c154 h u115 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c605 h u117 z)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u186 : (A s 186) := Classical.byContradiction (fun z => c653 h u164 z u208)
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u185 : (¬ A s 185) := fun z => c246 h z u186
  let u229 : (A s 229) := Classical.byContradiction (fun z => c638 h u119 u141 u163 u185 u207 z)
  let u230 : (¬ A s 230) := fun z => c304 h u229 z
  let u252 : (A s 252) := Classical.byContradiction (fun z => c655 h u208 u230 z)
  let u250 : (¬ A s 250) := fun z => c332 h z u252
  let u272 : (A s 272) := Classical.byContradiction (fun z => c627 h u228 u250 z)
  let u271 : (¬ A s 271) := fun z => c359 h z u272
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u269 : (A s 269) := Classical.byContradiction (fun z => c588 h u225 u247 z u291)
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u354 : (A s 354) := Classical.byContradiction (fun z => c878 h u243 u265 u199 u133 z)
  let u300 : (¬ A s 300) := fun z => c379 h u287 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u353 : (¬ A s 353) := fun z => c468 h z u354
  let u344 : (A s 344) := Classical.byContradiction (fun z => c713 h u278 u300 x0 z)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u331 : (¬ A s 331) := fun z => c437 h z u344
  let u309 : (¬ A s 309) := fun z => c410 h z u310
  c537 h u309 u331 u353
theorem c926 : (A s 190) → (A s 256) → (A s 146) → (A s 236) → (A s 170) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u258 : (¬ A s 258) := fun z => c339 h x1 z
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h u258 z)
  let u279 : (¬ A s 279) := fun z => c369 h z u280
  let u257 : (¬ A s 257) := fun z => c338 h x1 z
  let u322 : (A s 322) := Classical.byContradiction (fun z => c925 h z x2 x3 x4)
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h u324 z)
  let u345 : (¬ A s 345) := fun z => c456 h z u346
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u301 : (¬ A s 301) := fun z => c398 h z u302
  let u323 : (¬ A s 323) := fun z => c425 h u322 z
  let u171 : (¬ A s 171) := fun z => c225 h x4 z
  let u148 : (¬ A s 148) := fun z => c194 h x2 z
  let u126 : (A s 126) := Classical.byContradiction (fun z => c728 h z u148)
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z u171)
  let u151 : (¬ A s 151) := fun z => c198 h u149 z
  let u150 : (¬ A s 150) := fun z => c197 h u149 z
  let u125 : (¬ A s 125) := fun z => c166 h z u126
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u147 : (¬ A s 147) := fun z => c193 h x2 z
  let u235 : (¬ A s 235) := fun z => c311 h z x3
  let u234 : (¬ A s 234) := fun z => c310 h z x3
  let u169 : (¬ A s 169) := fun z => c224 h z x4
  let u191 : (¬ A s 191) := fun z => c251 h x0 z
  let u192 : (¬ A s 192) := fun z => c252 h x0 z
  let u214 : (A s 214) := Classical.byContradiction (fun z => c731 h u192 z)
  let u213 : (¬ A s 213) := fun z => c282 h z u214
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u104 : (¬ A s 104) := fun z => c875 h z u302 u213 u147 u169 u127 u125 u124 u235 u234 u191
  let u103 : (A s 103) := Classical.byContradiction (fun z => c720 h z u125 u147 u169 u191 u213 u235 u257 u279 u301 u323 u345)
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u82 : (A s 82) := Classical.byContradiction (fun z => c726 h z u104)
  let u102 : (¬ A s 102) := fun z => c135 h z u103
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u80 : (¬ A s 80) := fun z => c107 h z u82
  let u83 : (¬ A s 83) := fun z => c109 h u82 z
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z u195)
  let u58 : (A s 58) := Classical.byContradiction (fun z => c703 h z u80 u102 u124)
  let u105 : (A s 105) := Classical.byContradiction (fun z => c743 h u83 z u127)
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u60 : (¬ A s 60) := fun z => c78 h u58 z
  let u106 : (¬ A s 106) := fun z => c139 h u105 z
  let u107 : (¬ A s 107) := fun z => c140 h u105 z
  let u38 : (A s 38) := Classical.byContradiction (fun z => c724 h z u60)
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u39 : (¬ A s 39) := fun z => c51 h u38 z
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u61 : (A s 61) := Classical.byContradiction (fun z => c741 h u39 z u83)
  let u84 : (A s 84) := Classical.byContradiction (fun z => c759 h z u106 u128 u150 u172 u194)
  let u63 : (¬ A s 63) := fun z => c82 h u61 z
  let u85 : (¬ A s 85) := fun z => c112 h u84 z
  c771 h u63 u85 u107
theorem c927 : (A s 256) → (A s 146) → (A s 236) → (A s 170) → False :=
  fun x0 x1 x2 x3 =>
  let u322 : (A s 322) := Classical.byContradiction (fun z => c925 h z x1 x2 x3)
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u133 : (¬ A s 133) := fun z => c176 h z x1
  let u234 : (¬ A s 234) := fun z => c310 h z x2
  let u168 : (¬ A s 168) := fun z => c223 h z x3
  let u243 : (¬ A s 243) := fun z => c321 h z x0
  let u247 : (¬ A s 247) := fun z => c322 h z x0
  let u190 : (¬ A s 190) := fun z => c926 h z x0 x1 x2 x3
  let u212 : (A s 212) := Classical.byContradiction (fun z => c708 h u168 u190 z u234)
  let u199 : (¬ A s 199) := fun z => c263 h z u212
  let u203 : (¬ A s 203) := fun z => c264 h z u212
  let u354 : (A s 354) := Classical.byContradiction (fun z => c876 h x0 u203 u199 u133 z)
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u353 : (¬ A s 353) := fun z => c468 h z u354
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c586 h z u203 u225 u247)
  let u269 : (A s 269) := Classical.byContradiction (fun z => c587 h u203 u225 u247 z)
  let u183 : (¬ A s 183) := fun z => c241 h u181 z
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u271 : (¬ A s 271) := fun z => c357 h u269 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c611 h z u271)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u357 : (A s 357) := Classical.byContradiction (fun z => c893 h u287 u353 u313 z)
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u359 : (¬ A s 359) := fun z => c473 h u357 z
  let u337 : (A s 337) := Classical.byContradiction (fun z => c615 h z u359)
  let u338 : (¬ A s 338) := fun z => c446 h u337 z
  let u316 : (A s 316) := Classical.byContradiction (fun z => c630 h u294 z u338)
  let u317 : (¬ A s 317) := fun z => c418 h u316 z
  let u318 : (¬ A s 318) := fun z => c419 h u316 z
  c912 h u250 u317 u294 u318 u183
theorem c928 : (A s 146) → (A s 236) → (A s 170) → False :=
  fun x0 x1 x2 =>
  let u171 : (¬ A s 171) := fun z => c225 h x2 z
  let u133 : (¬ A s 133) := fun z => c176 h z x0
  let u322 : (A s 322) := Classical.byContradiction (fun z => c925 h z x0 x1 x2)
  let u309 : (¬ A s 309) := fun z => c408 h z u322
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u256 : (¬ A s 256) := fun z => c927 h z x0 x1 x2
  let u278 : (A s 278) := Classical.byContradiction (fun z => c923 h u256 z x0 x1 u171)
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u269 : (¬ A s 269) := fun z => c351 h z u278
  let u287 : (A s 287) := Classical.byContradiction (fun z => c535 h u265 z u309)
  let u291 : (¬ A s 291) := fun z => c378 h u287 z
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h u269 u291 u313 z)
  let u247 : (A s 247) := Classical.byContradiction (fun z => c589 h z u269 u291 u313)
  let u331 : (¬ A s 331) := fun z => c436 h z u335
  let u243 : (¬ A s 243) := fun z => c320 h z u247
  let u353 : (A s 353) := Classical.byContradiction (fun z => c537 h u309 u331 z)
  let u221 : (A s 221) := Classical.byContradiction (fun z => c533 h z u243 u265)
  let u354 : (¬ A s 354) := fun z => c468 h u353 z
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c878 h u243 u265 z u133 u354)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  c265 h u199 u200
theorem c929 : (A s 192) → (¬ A s 146) → (A s 170) → False :=
  fun x0 x1 x2 =>
  let u171 : (¬ A s 171) := fun z => c225 h x2 z
  let u168 : (¬ A s 168) := fun z => c223 h z x2
  let u190 : (¬ A s 190) := fun z => c252 h z x0
  let u193 : (¬ A s 193) := fun z => c254 h x0 z
  let u124 : (A s 124) := Classical.byContradiction (fun z => c706 h z x1 u168 u190)
  let u149 : (A s 149) := Classical.byContradiction (fun z => c746 h z u171 u193)
  let u126 : (¬ A s 126) := fun z => c165 h u124 z
  let u148 : (¬ A s 148) := fun z => c196 h z u149
  c728 h u126 u148
theorem c930 : (¬ A s 354) → (¬ A s 133) → (A s 203) → (¬ A s 225) → (¬ A s 199) → (¬ A s 247) → (¬ A s 243) → (¬ A s 278) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let u205 : (¬ A s 205) := fun z => c270 h x2 z
  let u332 : (A s 332) := Classical.byContradiction (fun z => c554 h z x0)
  let u376 : (A s 376) := Classical.byContradiction (fun z => c555 h x0 z)
  let u265 : (A s 265) := Classical.byContradiction (fun z => c878 h x6 z x4 x1 x0)
  let u331 : (¬ A s 331) := fun z => c439 h z u332
  let u375 : (¬ A s 375) := fun z => c497 h z u376
  let u269 : (¬ A s 269) := fun z => c349 h u265 z
  let u353 : (A s 353) := Classical.byContradiction (fun z => c538 h u331 z u375)
  let u291 : (A s 291) := Classical.byContradiction (fun z => c588 h x3 x5 u269 z)
  let u357 : (¬ A s 357) := fun z => c465 h u353 z
  let u287 : (¬ A s 287) := fun z => c378 h z u291
  let u300 : (¬ A s 300) := fun z => c380 h u291 z
  let u293 : (¬ A s 293) := fun z => c386 h u291 z
  let u313 : (¬ A s 313) := fun z => c839 h z u269 u287 x2
  let u309 : (A s 309) := Classical.byContradiction (fun z => c536 h u287 z u331)
  let u271 : (A s 271) := Classical.byContradiction (fun z => c612 h z u293)
  let u315 : (A s 315) := Classical.byContradiction (fun z => c613 h u293 z)
  let u322 : (¬ A s 322) := fun z => c408 h u309 z
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u344 : (A s 344) := Classical.byContradiction (fun z => c713 h x7 u300 u322 z)
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u335 : (¬ A s 335) := fun z => c438 h z u344
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u379 : (A s 379) := Classical.byContradiction (fun z => c592 h u313 u335 u357 z)
  let u317 : (A s 317) := Classical.byContradiction (fun z => c832 h u205 u272 u295 z u296)
  let u381 : (¬ A s 381) := fun z => c502 h u379 z
  let u318 : (¬ A s 318) := fun z => c420 h u317 z
  let u359 : (A s 359) := Classical.byContradiction (fun z => c616 h z u381)
  let u340 : (A s 340) := Classical.byContradiction (fun z => c659 h u296 u318 z)
  let u360 : (¬ A s 360) := fun z => c475 h u359 z
  let u338 : (¬ A s 338) := fun z => c448 h z u340
  c631 h u316 u338 u360
theorem c931 : (¬ A s 293) → (¬ A s 208) → (¬ A s 207) → (¬ A s 142) → (¬ A s 205) → (¬ A s 261) → (¬ A s 260) → (¬ A s 237) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h x4 z)
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u271 : (A s 271) := Classical.byContradiction (fun z => c612 h z x0)
  let u315 : (A s 315) := Classical.byContradiction (fun z => c613 h x0 z)
  let u387 : (¬ A s 387) := fun z => c846 h x0 x7 x5 x6 x4 z
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u250 : (A s 250) := Classical.byContradiction (fun z => c627 h u228 z u272)
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u251 : (¬ A s 251) := fun z => c331 h u250 z
  let u252 : (¬ A s 252) := fun z => c332 h u250 z
  let u317 : (A s 317) := Classical.byContradiction (fun z => c832 h x4 u272 u295 z u296)
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h u252 z u296)
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h x1 z u252)
  let u318 : (¬ A s 318) := fun z => c420 h u317 z
  let u273 : (¬ A s 273) := fun z => c362 h z u274
  let u275 : (¬ A s 275) := fun z => c363 h u274 z
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  let u231 : (¬ A s 231) := fun z => c305 h u230 z
  let u340 : (A s 340) := Classical.byContradiction (fun z => c659 h u296 u318 z)
  let u253 : (A s 253) := Classical.byContradiction (fun z => c673 h z u275)
  let u297 : (A s 297) := Classical.byContradiction (fun z => c674 h u275 z)
  let u185 : (A s 185) := Classical.byContradiction (fun z => c641 h z x2 u229 u251 u273 u295)
  let u209 : (A s 209) := Classical.byContradiction (fun z => c671 h z u231)
  let u341 : (¬ A s 341) := fun z => c450 h u340 z
  let u254 : (¬ A s 254) := fun z => c335 h u253 z
  let u255 : (¬ A s 255) := fun z => c336 h u253 z
  let u298 : (¬ A s 298) := fun z => c393 h u297 z
  let u299 : (¬ A s 299) := fun z => c394 h u297 z
  let u186 : (¬ A s 186) := fun z => c246 h u185 z
  let u210 : (¬ A s 210) := fun z => c277 h u209 z
  let u211 : (¬ A s 211) := fun z => c278 h u209 z
  let u319 : (A s 319) := Classical.byContradiction (fun z => c676 h z u341)
  let u363 : (A s 363) := Classical.byContradiction (fun z => c677 h u341 z)
  let u164 : (A s 164) := Classical.byContradiction (fun z => c652 h x3 z u186)
  let u320 : (¬ A s 320) := fun z => c422 h u319 z
  let u321 : (¬ A s 321) := fun z => c423 h u319 z
  let u364 : (¬ A s 364) := fun z => c480 h u363 z
  let u365 : (¬ A s 365) := fun z => c481 h u363 z
  let u165 : (¬ A s 165) := fun z => c218 h u164 z
  let u276 : (A s 276) := Classical.byContradiction (fun z => c690 h u254 z u298 u320)
  let u342 : (A s 342) := Classical.byContradiction (fun z => c692 h u298 u320 z u364)
  let u143 : (A s 143) := Classical.byContradiction (fun z => c668 h z u165)
  let u187 : (A s 187) := Classical.byContradiction (fun z => c669 h u165 z)
  let u277 : (¬ A s 277) := fun z => c366 h u276 z
  let u343 : (¬ A s 343) := fun z => c453 h u342 z
  let u144 : (¬ A s 144) := fun z => c190 h u143 z
  let u145 : (¬ A s 145) := fun z => c191 h u143 z
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u166 : (A s 166) := Classical.byContradiction (fun z => c685 h u144 z u188 u210)
  let u232 : (A s 232) := Classical.byContradiction (fun z => c687 h u188 u210 z u254)
  let u167 : (¬ A s 167) := fun z => c221 h u166 z
  let u233 : (¬ A s 233) := fun z => c308 h u232 z
  c700 h u145 u167 u189 u211 u233 u255 u277 u299 u321 u343 u365 u387
theorem c932 : (¬ A s 199) → (A s 124) → (¬ A s 247) → (¬ A s 243) → (¬ A s 261) → (¬ A s 260) → (¬ A s 181) → (¬ A s 177) → (¬ A s 237) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u115 : (¬ A s 115) := fun z => c148 h z x1
  let u111 : (¬ A s 111) := fun z => c147 h z x1
  let u155 : (A s 155) := Classical.byContradiction (fun z => c530 h z x7 x0)
  let u221 : (A s 221) := Classical.byContradiction (fun z => c531 h x7 x0 z)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u156 : (¬ A s 156) := fun z => c207 h u155 z
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u137 : (A s 137) := Classical.byContradiction (fun z => c583 h u115 z u159 x6)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z u156)
  let u178 : (A s 178) := Classical.byContradiction (fun z => c546 h u156 z)
  let u203 : (A s 203) := Classical.byContradiction (fun z => c586 h x6 z u225 x2)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u133 : (¬ A s 133) := fun z => c175 h z u137
  let u139 : (¬ A s 139) := fun z => c183 h u137 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u89 : (A s 89) := Classical.byContradiction (fun z => c527 h z u111 u133)
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c606 h u139 z)
  let u157 : (A s 157) := Classical.byContradiction (fun z => c562 h u135 z u179 u201)
  let u223 : (A s 223) := Classical.byContradiction (fun z => c564 h u179 u201 z u245)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u90 : (¬ A s 90) := fun z => c120 h u89 z
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u158 : (¬ A s 158) := fun z => c210 h u157 z
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u68 : (A s 68) := Classical.byContradiction (fun z => c542 h z u90)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c543 h u90 z)
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z u162)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c624 h u162 u184 z)
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u91 : (A s 91) := Classical.byContradiction (fun z => c559 h u69 z u113 u135)
  let u92 : (¬ A s 92) := fun z => c123 h u91 z
  let u293 : (A s 293) := Classical.byContradiction (fun z => c931 h z u208 u207 u142 u205 x4 x5 x8)
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u269 : (A s 269) := Classical.byContradiction (fun z => c588 h u225 x2 z u291)
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h x3 u265 z)
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u312 : (¬ A s 312) := fun z => c412 h u310 z
  let u289 : (A s 289) := Classical.byContradiction (fun z => c567 h u245 u267 z u311)
  let u290 : (A s 290) := Classical.byContradiction (fun z => c574 h u70 u92 u114 u136 u158 u180 u202 u224 u246 u268 z u312)
  c384 h u289 u290
theorem c933 : (A s 313) → (¬ A s 268) → (¬ A s 202) → (¬ A s 290) → (¬ A s 289) → (¬ A s 287) → (¬ A s 246) → (¬ A s 250) → (¬ A s 206) → (¬ A s 224) → (¬ A s 180) → (¬ A s 179) → (¬ A s 115) → (A s 190) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  let u181 : (¬ A s 181) := fun z => c235 h z x13
  let u177 : (¬ A s 177) := fun z => c234 h z x13
  let u309 : (¬ A s 309) := fun z => c407 h z x0
  let u315 : (¬ A s 315) := fun z => c415 h x0 z
  let u331 : (A s 331) := Classical.byContradiction (fun z => c536 h x5 u309 z)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c613 h z u315)
  let u337 : (A s 337) := Classical.byContradiction (fun z => c614 h u315 z)
  let u332 : (¬ A s 332) := fun z => c439 h u331 z
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u338 : (¬ A s 338) := fun z => c446 h u337 z
  let u310 : (A s 310) := Classical.byContradiction (fun z => c553 h z u332)
  let u354 : (A s 354) := Classical.byContradiction (fun z => c554 h u332 z)
  let u316 : (A s 316) := Classical.byContradiction (fun z => c630 h u294 z u338)
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u312 : (¬ A s 312) := fun z => c412 h u310 z
  let u355 : (¬ A s 355) := fun z => c469 h u354 z
  let u356 : (¬ A s 356) := fun z => c470 h u354 z
  let u317 : (¬ A s 317) := fun z => c418 h u316 z
  let u318 : (¬ A s 318) := fun z => c419 h u316 z
  let u333 : (A s 333) := Classical.byContradiction (fun z => c569 h x4 u311 z u355)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c912 h x7 u317 u294 u318 z)
  let u334 : (¬ A s 334) := fun z => c442 h u333 z
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u162 : (A s 162) := Classical.byContradiction (fun z => c624 h z u184 x8)
  let u161 : (¬ A s 161) := fun z => c214 h z u162
  let u139 : (A s 139) := Classical.byContradiction (fun z => c606 h z u161)
  let u137 : (¬ A s 137) := fun z => c183 h z u139
  let u159 : (A s 159) := Classical.byContradiction (fun z => c583 h x12 u137 z u181)
  let u155 : (¬ A s 155) := fun z => c204 h z u159
  let u133 : (A s 133) := Classical.byContradiction (fun z => c529 h z u155 u177)
  let u134 : (¬ A s 134) := fun z => c178 h u133 z
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u135 : (A s 135) := Classical.byContradiction (fun z => c561 h u113 z u157 x11)
  let u136 : (A s 136) := Classical.byContradiction (fun z => c576 h u114 z u158 x10 x2 x9 x6 x1 x3 u312 u334 u356)
  c181 h u135 u136
theorem c934 : (A s 310) → (¬ A s 136) → (¬ A s 158) → (¬ A s 114) → (¬ A s 268) → (¬ A s 202) → (¬ A s 290) → (¬ A s 289) → (¬ A s 287) → (¬ A s 246) → (¬ A s 224) → (¬ A s 180) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let u309 : (¬ A s 309) := fun z => c410 h z x0
  let u311 : (¬ A s 311) := fun z => c411 h x0 z
  let u312 : (¬ A s 312) := fun z => c412 h x0 z
  let u331 : (A s 331) := Classical.byContradiction (fun z => c536 h x8 u309 z)
  let u332 : (¬ A s 332) := fun z => c439 h u331 z
  let u354 : (A s 354) := Classical.byContradiction (fun z => c554 h u332 z)
  let u355 : (¬ A s 355) := fun z => c469 h u354 z
  let u356 : (¬ A s 356) := fun z => c470 h u354 z
  let u333 : (A s 333) := Classical.byContradiction (fun z => c569 h x7 u311 z u355)
  let u334 : (A s 334) := Classical.byContradiction (fun z => c576 h x3 x1 x2 x11 x5 x10 x9 x4 x6 u312 z u356)
  c442 h u333 u334
theorem c935 : (A s 152) → (¬ A s 330) → (¬ A s 220) → (¬ A s 286) → (¬ A s 374) → (¬ A s 242) → (¬ A s 198) → (¬ A s 197) → (¬ A s 352) → (¬ A s 308) → (¬ A s 264) → (¬ A s 131) → (¬ A s 132) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  let u153 : (¬ A s 153) := fun z => c201 h x0 z
  let u154 : (¬ A s 154) := fun z => c202 h x0 z
  let u175 : (A s 175) := Classical.byContradiction (fun z => c807 h x11 u153 z x7)
  let u176 : (A s 176) := Classical.byContradiction (fun z => c822 h x12 u154 z x6 x2 x5 x10 x3 x9 x1 x8 x4)
  c232 h u175 u176
theorem c936 : (¬ A s 330) → (¬ A s 220) → (¬ A s 132) → (¬ A s 286) → (¬ A s 374) → (¬ A s 242) → (¬ A s 198) → (¬ A s 197) → (¬ A s 352) → (¬ A s 308) → (¬ A s 264) → (¬ A s 131) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let u152 : (¬ A s 152) := fun z => c935 h z x0 x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x2
  let u174 : (A s 174) := Classical.byContradiction (fun z => c791 h u152 z)
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u153 : (A s 153) := Classical.byContradiction (fun z => c807 h x11 z u175 x7)
  let u154 : (A s 154) := Classical.byContradiction (fun z => c822 h x2 z u176 x6 x1 x5 x10 x3 x9 x0 x8 x4)
  c203 h u153 u154
theorem c937 : (¬ A s 346) → (¬ A s 131) → (¬ A s 281) → (¬ A s 261) → (¬ A s 260) → (¬ A s 195) → (¬ A s 132) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let u324 : (A s 324) := Classical.byContradiction (fun z => c737 h z x0)
  let u368 : (A s 368) := Classical.byContradiction (fun z => c738 h x0 z)
  let u325 : (¬ A s 325) := fun z => c428 h u324 z
  let u369 : (¬ A s 369) := fun z => c486 h u368 z
  let u303 : (A s 303) := Classical.byContradiction (fun z => c752 h x2 z u325)
  let u347 : (A s 347) := Classical.byContradiction (fun z => c754 h u325 z u369)
  let u304 : (¬ A s 304) := fun z => c400 h u303 z
  let u305 : (¬ A s 305) := fun z => c401 h u303 z
  let u348 : (¬ A s 348) := fun z => c458 h u347 z
  let u349 : (¬ A s 349) := fun z => c459 h u347 z
  let u283 : (A s 283) := Classical.byContradiction (fun z => c780 h x3 z u305)
  let u327 : (A s 327) := Classical.byContradiction (fun z => c782 h u305 z u349)
  let u282 : (¬ A s 282) := fun z => c373 h z u283
  let u284 : (¬ A s 284) := fun z => c374 h u283 z
  let u326 : (¬ A s 326) := fun z => c431 h z u327
  let u328 : (¬ A s 328) := fun z => c432 h u327 z
  let u262 : (A s 262) := Classical.byContradiction (fun z => c796 h z u284)
  let u306 : (A s 306) := Classical.byContradiction (fun z => c797 h u284 z)
  let u238 : (A s 238) := Classical.byContradiction (fun z => c766 h z x4 u282 u304 u326 u348)
  let u370 : (A s 370) := Classical.byContradiction (fun z => c767 h x4 u282 u304 u326 u348 z)
  let u350 : (A s 350) := Classical.byContradiction (fun z => c799 h u328 z)
  let u263 : (¬ A s 263) := fun z => c346 h u262 z
  let u264 : (¬ A s 264) := fun z => c347 h u262 z
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u308 : (¬ A s 308) := fun z => c405 h u306 z
  let u239 : (¬ A s 239) := fun z => c315 h u238 z
  let u371 : (¬ A s 371) := fun z => c489 h u370 z
  let u351 : (¬ A s 351) := fun z => c462 h u350 z
  let u352 : (¬ A s 352) := fun z => c463 h u350 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h x5 z u239)
  let u393 : (A s 393) := Classical.byContradiction (fun z => c784 h u349 u371 z)
  let u218 : (¬ A s 218) := fun z => c287 h u217 z
  let u394 : (¬ A s 394) := fun z => c519 h u393 z
  let u196 : (A s 196) := Classical.byContradiction (fun z => c793 h z u218)
  let u240 : (A s 240) := Classical.byContradiction (fun z => c794 h u218 z)
  let u372 : (A s 372) := Classical.byContradiction (fun z => c801 h z u394)
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u373 : (¬ A s 373) := fun z => c491 h u372 z
  let u374 : (¬ A s 374) := fun z => c492 h u372 z
  let u285 : (A s 285) := Classical.byContradiction (fun z => c812 h u241 u263 z u307)
  let u219 : (A s 219) := Classical.byContradiction (fun z => c810 h u197 z u241 u263)
  let u329 : (A s 329) := Classical.byContradiction (fun z => c815 h u307 z u351 u373)
  let u286 : (¬ A s 286) := fun z => c377 h u285 z
  let u220 : (¬ A s 220) := fun z => c290 h u219 z
  let u330 : (¬ A s 330) := fun z => c435 h u329 z
  c936 h u330 u220 x6 u286 u374 u242 u198 u197 u352 u308 u264 x1
theorem c938 : (A s 124) → (¬ A s 257) → (¬ A s 247) → (¬ A s 243) → (¬ A s 281) → (¬ A s 279) → (¬ A s 278) → (¬ A s 261) → (¬ A s 260) → (¬ A s 195) → (¬ A s 132) → (A s 190) → (¬ A s 213) → (¬ A s 237) → (¬ A s 235) → (¬ A s 169) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =>
  let u191 : (¬ A s 191) := fun z => c251 h x11 z
  let u181 : (¬ A s 181) := fun z => c235 h z x11
  let u177 : (¬ A s 177) := fun z => c234 h z x11
  let u115 : (¬ A s 115) := fun z => c148 h z x0
  let u125 : (¬ A s 125) := fun z => c164 h x0 z
  let u126 : (¬ A s 126) := fun z => c165 h x0 z
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u148 : (A s 148) := Classical.byContradiction (fun z => c728 h u126 z)
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u103 : (¬ A s 103) := fun z => c137 h z u104
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u147 : (¬ A s 147) := fun z => c195 h z u148
  let u149 : (¬ A s 149) := fun z => c196 h u148 z
  let u60 : (A s 60) := Classical.byContradiction (fun z => c867 h z x1 x5 x14 u125 u147 u103 u102 u191 x15 x12)
  let u127 : (A s 127) := Classical.byContradiction (fun z => c744 h u105 z u149)
  let u61 : (¬ A s 61) := fun z => c80 h u60 z
  let u129 : (¬ A s 129) := fun z => c169 h u127 z
  let u83 : (A s 83) := Classical.byContradiction (fun z => c742 h u61 z u105)
  let u85 : (¬ A s 85) := fun z => c111 h u83 z
  let u107 : (A s 107) := Classical.byContradiction (fun z => c772 h u85 z u129)
  let u108 : (¬ A s 108) := fun z => c142 h u107 z
  let u130 : (A s 130) := Classical.byContradiction (fun z => c789 h u108 z)
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c932 h z x0 x2 x3 x7 x8 u181 u177 x13)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u225 : (A s 225) := Classical.byContradiction (fun z => c586 h u181 u203 z x2)
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u222 : (A s 222) := Classical.byContradiction (fun z => c548 h u200 z)
  let u221 : (¬ A s 221) := fun z => c291 h z u225
  let u227 : (¬ A s 227) := fun z => c299 h u225 z
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u265 : (A s 265) := Classical.byContradiction (fun z => c533 h u221 x3 z)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c609 h z u227)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c610 h u227 z)
  let u269 : (¬ A s 269) := fun z => c349 h u265 z
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u288 : (A s 288) := Classical.byContradiction (fun z => c551 h u266 z)
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u287 : (¬ A s 287) := fun z => c381 h z u288
  let u289 : (¬ A s 289) := fun z => c382 h u288 z
  let u290 : (¬ A s 290) := fun z => c383 h u288 z
  let u201 : (A s 201) := Classical.byContradiction (fun z => c564 h u179 z u223 u245)
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u268 : (¬ A s 268) := fun z => c355 h u267 z
  let u313 : (¬ A s 313) := fun z => c933 h z u268 u202 u290 u289 u287 u246 u250 u206 u224 u180 u179 u115 x11
  let u291 : (A s 291) := Classical.byContradiction (fun z => c589 h x2 u269 z u313)
  let u300 : (¬ A s 300) := fun z => c380 h u291 z
  let u346 : (A s 346) := Classical.byContradiction (fun z => c937 h z u131 x4 x7 x8 x9 x10)
  let u344 : (¬ A s 344) := fun z => c455 h z u346
  let u345 : (¬ A s 345) := fun z => c456 h z u346
  let u322 : (A s 322) := Classical.byContradiction (fun z => c713 h x6 u300 z u344)
  let u323 : (¬ A s 323) := fun z => c425 h u322 z
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u301 : (A s 301) := Classical.byContradiction (fun z => c720 h u103 u125 u147 x15 u191 x12 x14 x1 x5 z u323 u345)
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  c398 h u301 u302
theorem c939 : (A s 236) → (A s 170) → False :=
  fun x0 x1 =>
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u169 : (¬ A s 169) := fun z => c224 h z x1
  let u168 : (¬ A s 168) := fun z => c223 h z x1
  let u234 : (¬ A s 234) := fun z => c310 h z x0
  let u235 : (¬ A s 235) := fun z => c311 h z x0
  let u237 : (¬ A s 237) := fun z => c312 h x0 z
  let u146 : (¬ A s 146) := fun z => c928 h z x0 x1
  let u192 : (¬ A s 192) := fun z => c929 h z u146 x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c731 h u192 z)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u213 : (¬ A s 213) := fun z => c282 h z u214
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u190 : (A s 190) := Classical.byContradiction (fun z => c708 h u168 z u212 u234)
  let u132 : (¬ A s 132) := fun z => c859 h z u215
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u259 : (A s 259) := Classical.byContradiction (fun z => c749 h u215 u237 z)
  let u177 : (¬ A s 177) := fun z => c234 h z u190
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u258 : (¬ A s 258) := fun z => c341 h z u259
  let u260 : (¬ A s 260) := fun z => c342 h u259 z
  let u261 : (¬ A s 261) := fun z => c343 h u259 z
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h u258 z)
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u279 : (¬ A s 279) := fun z => c369 h z u280
  let u281 : (¬ A s 281) := fun z => c370 h u280 z
  let u256 : (A s 256) := Classical.byContradiction (fun z => c710 h u212 u234 z u278)
  let u243 : (¬ A s 243) := fun z => c321 h z u256
  let u247 : (¬ A s 247) := fun z => c322 h z u256
  let u257 : (¬ A s 257) := fun z => c338 h u256 z
  let u124 : (¬ A s 124) := fun z => c938 h z u257 u247 u243 u281 u279 u278 u261 u260 u195 u132 u190 u213 u237 u235 u169
  let u102 : (A s 102) := Classical.byContradiction (fun z => c705 h z u124 u146 u168)
  let u89 : (¬ A s 89) := fun z => c118 h z u102
  let u104 : (¬ A s 104) := fun z => c136 h u102 z
  let u82 : (A s 82) := Classical.byContradiction (fun z => c726 h z u104)
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  let u83 : (¬ A s 83) := fun z => c109 h u82 z
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u105 : (A s 105) := Classical.byContradiction (fun z => c743 h u83 z u127)
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z u171)
  let u106 : (¬ A s 106) := fun z => c139 h u105 z
  let u107 : (¬ A s 107) := fun z => c140 h u105 z
  let u150 : (¬ A s 150) := fun z => c197 h u149 z
  let u151 : (¬ A s 151) := fun z => c198 h u149 z
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z u195)
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u174 : (¬ A s 174) := fun z => c229 h u173 z
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u130 : (¬ A s 130) := fun z => c171 h u129 z
  let u216 : (A s 216) := Classical.byContradiction (fun z => c760 h u106 u128 u150 u172 u194 z)
  let u84 : (A s 84) := Classical.byContradiction (fun z => c759 h z u106 u128 u150 u172 u194)
  let u152 : (A s 152) := Classical.byContradiction (fun z => c791 h z u174)
  let u196 : (A s 196) := Classical.byContradiction (fun z => c792 h u174 z)
  let u108 : (A s 108) := Classical.byContradiction (fun z => c789 h z u130)
  let u217 : (¬ A s 217) := fun z => c286 h u216 z
  let u85 : (¬ A s 85) := fun z => c112 h u84 z
  let u153 : (¬ A s 153) := fun z => c201 h u152 z
  let u154 : (¬ A s 154) := fun z => c202 h u152 z
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u109 : (¬ A s 109) := fun z => c143 h u108 z
  let u110 : (¬ A s 110) := fun z => c144 h u108 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c777 h u195 u217 z)
  let u63 : (A s 63) := Classical.byContradiction (fun z => c771 h z u85 u107)
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u240 : (¬ A s 240) := fun z => c316 h u239 z
  let u64 : (¬ A s 64) := fun z => c84 h u63 z
  let u218 : (A s 218) := Classical.byContradiction (fun z => c794 h z u240)
  let u262 : (A s 262) := Classical.byContradiction (fun z => c795 h u240 z)
  let u42 : (A s 42) := Classical.byContradiction (fun z => c786 h z u64)
  let u86 : (A s 86) := Classical.byContradiction (fun z => c787 h u64 z)
  let u219 : (¬ A s 219) := fun z => c288 h u218 z
  let u220 : (¬ A s 220) := fun z => c289 h u218 z
  let u263 : (¬ A s 263) := fun z => c346 h u262 z
  let u264 : (¬ A s 264) := fun z => c347 h u262 z
  let u43 : (¬ A s 43) := fun z => c56 h u42 z
  let u44 : (¬ A s 44) := fun z => c57 h u42 z
  let u87 : (¬ A s 87) := fun z => c114 h u86 z
  let u88 : (¬ A s 88) := fun z => c115 h u86 z
  let u175 : (A s 175) := Classical.byContradiction (fun z => c808 h u153 z u197 u219)
  let u241 : (A s 241) := Classical.byContradiction (fun z => c810 h u197 u219 z u263)
  let u65 : (A s 65) := Classical.byContradiction (fun z => c803 h u43 z u87 u109)
  let u176 : (¬ A s 176) := fun z => c232 h u175 z
  let u242 : (¬ A s 242) := fun z => c319 h u241 z
  let u66 : (¬ A s 66) := fun z => c87 h u65 z
  let u286 : (A s 286) := Classical.byContradiction (fun z => c818 h u44 u66 u88 u110 u132 u154 u176 u198 u220 u242 u264 z)
  let u284 : (¬ A s 284) := fun z => c376 h z u286
  let u285 : (¬ A s 285) := fun z => c377 h z u286
  let u306 : (A s 306) := Classical.byContradiction (fun z => c797 h u284 z)
  let u305 : (¬ A s 305) := fun z => c403 h z u306
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u283 : (A s 283) := Classical.byContradiction (fun z => c780 h u261 z u305)
  let u329 : (A s 329) := Classical.byContradiction (fun z => c813 h u263 u285 u307 z)
  let u282 : (¬ A s 282) := fun z => c373 h z u283
  let u328 : (¬ A s 328) := fun z => c433 h z u329
  let u350 : (A s 350) := Classical.byContradiction (fun z => c799 h u328 z)
  let u349 : (¬ A s 349) := fun z => c461 h z u350
  let u327 : (A s 327) := Classical.byContradiction (fun z => c782 h u305 z u349)
  let u325 : (¬ A s 325) := fun z => c430 h z u327
  let u326 : (¬ A s 326) := fun z => c431 h z u327
  let u303 : (A s 303) := Classical.byContradiction (fun z => c752 h u281 z u325)
  let u302 : (¬ A s 302) := fun z => c399 h z u303
  let u304 : (¬ A s 304) := fun z => c400 h u303 z
  let u324 : (A s 324) := Classical.byContradiction (fun z => c736 h u302 z)
  let u348 : (A s 348) := Classical.byContradiction (fun z => c766 h u238 u260 u282 u304 u326 z)
  let u322 : (¬ A s 322) := fun z => c426 h z u324
  let u347 : (¬ A s 347) := fun z => c458 h z u348
  let u369 : (A s 369) := Classical.byContradiction (fun z => c754 h u325 u347 z)
  let u368 : (¬ A s 368) := fun z => c486 h z u369
  let u346 : (A s 346) := Classical.byContradiction (fun z => c738 h z u368)
  let u344 : (¬ A s 344) := fun z => c455 h z u346
  let u300 : (A s 300) := Classical.byContradiction (fun z => c713 h u278 z u322 u344)
  let u287 : (¬ A s 287) := fun z => c379 h z u300
  let u291 : (¬ A s 291) := fun z => c380 h z u300
  let u265 : (A s 265) := Classical.byContradiction (fun z => c534 h u243 z u287)
  let u269 : (¬ A s 269) := fun z => c349 h u265 z
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u225 : (A s 225) := Classical.byContradiction (fun z => c588 h z u247 u269 u291)
  let u313 : (A s 313) := Classical.byContradiction (fun z => c589 h u247 u269 u291 z)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u288 : (A s 288) := Classical.byContradiction (fun z => c551 h u266 z)
  let u221 : (¬ A s 221) := fun z => c291 h z u225
  let u227 : (¬ A s 227) := fun z => c299 h u225 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u289 : (¬ A s 289) := fun z => c382 h u288 z
  let u290 : (¬ A s 290) := fun z => c383 h u288 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c531 h u177 z u221)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c609 h z u227)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c610 h u227 z)
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u222 : (A s 222) := Classical.byContradiction (fun z => c548 h u200 z)
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u201 : (A s 201) := Classical.byContradiction (fun z => c564 h u179 z u223 u245)
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u268 : (¬ A s 268) := fun z => c355 h u267 z
  let u115 : (A s 115) := Classical.byContradiction (fun z => c933 h u313 u268 u202 u290 u289 u287 u246 u250 u206 u224 u180 u179 z u190)
  let u133 : (¬ A s 133) := fun z => c904 h z u124 u268 u202 u224 u180 u179 u290 u246 u168
  let u111 : (¬ A s 111) := fun z => c146 h z u115
  c527 h u89 u111 u133
theorem c940 : (¬ A s 130) → (A s 170) → False :=
  fun x0 x1 =>
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u236 : (¬ A s 236) := fun z => c939 h z x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u237 : (A s 237) := Classical.byContradiction (fun z => c749 h u215 z u259)
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h u195 z u239)
  let u216 : (¬ A s 216) := fun z => c286 h z u217
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u108 : (A s 108) := Classical.byContradiction (fun z => c789 h z x0)
  let u152 : (A s 152) := Classical.byContradiction (fun z => c790 h x0 z)
  let u107 : (¬ A s 107) := fun z => c142 h z u108
  let u151 : (¬ A s 151) := fun z => c200 h z u152
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z u195)
  let u129 : (A s 129) := Classical.byContradiction (fun z => c773 h u107 z u151)
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u127 : (¬ A s 127) := fun z => c169 h z u129
  let u128 : (¬ A s 128) := fun z => c170 h z u129
  let u150 : (A s 150) := Classical.byContradiction (fun z => c761 h u128 z u172 u194 u216 u238)
  let u149 : (A s 149) := Classical.byContradiction (fun z => c745 h u127 z u171)
  c197 h u149 u150
theorem c941 : (A s 115) → (¬ A s 252) → (¬ A s 251) → (¬ A s 136) → (¬ A s 135) → (¬ A s 272) → (¬ A s 202) → (¬ A s 180) → (¬ A s 179) → (¬ A s 268) → (¬ A s 269) → (¬ A s 246) → (A s 288) → (¬ A s 224) → (¬ A s 291) → (¬ A s 287) → (¬ A s 133) → (¬ A s 71) → (¬ A s 67) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 =>
  let u290 : (¬ A s 290) := fun z => c383 h x12 z
  let u289 : (¬ A s 289) := fun z => c382 h x12 z
  let u111 : (¬ A s 111) := fun z => c146 h z x0
  let u117 : (¬ A s 117) := fun z => c154 h x0 z
  let u89 : (A s 89) := Classical.byContradiction (fun z => c527 h z u111 x16)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c605 h u117 z)
  let u93 : (¬ A s 93) := fun z => c117 h u89 z
  let u90 : (¬ A s 90) := fun z => c120 h u89 z
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u68 : (A s 68) := Classical.byContradiction (fun z => c542 h z u90)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c543 h u90 z)
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u91 : (A s 91) := Classical.byContradiction (fun z => c559 h u69 z u113 x4)
  let u157 : (A s 157) := Classical.byContradiction (fun z => c561 h u113 x4 z x8)
  let u92 : (¬ A s 92) := fun z => c123 h u91 z
  let u158 : (¬ A s 158) := fun z => c210 h u157 z
  let u48 : (A s 48) := Classical.byContradiction (fun z => c573 h z u70 u92 u114 x3 u158 x7 x6 x13 x11 x9 u290)
  let u310 : (¬ A s 310) := fun z => c934 h z x3 u158 u114 x9 x6 u290 u289 x15 x11 x13 x7
  let u46 : (¬ A s 46) := fun z => c64 h z u48
  let u332 : (A s 332) := Classical.byContradiction (fun z => c553 h u310 z)
  let u24 : (A s 24) := Classical.byContradiction (fun z => c540 h z u46)
  let u331 : (¬ A s 331) := fun z => c439 h z u332
  let u23 : (¬ A s 23) := fun z => c33 h z u24
  let u309 : (A s 309) := Classical.byContradiction (fun z => c536 h x15 z u331)
  let u45 : (A s 45) := Classical.byContradiction (fun z => c524 h u23 z x18)
  let u313 : (¬ A s 313) := fun z => c407 h u309 z
  let u49 : (¬ A s 49) := fun z => c59 h u45 z
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h x10 x14 u313 z)
  let u27 : (A s 27) := Classical.byContradiction (fun z => c579 h z u49 x17 u93)
  let u337 : (¬ A s 337) := fun z => c444 h u335 z
  let u29 : (¬ A s 29) := fun z => c38 h u27 z
  let u315 : (A s 315) := Classical.byContradiction (fun z => c614 h z u337)
  let u359 : (A s 359) := Classical.byContradiction (fun z => c615 h u337 z)
  let u7 : (A s 7) := Classical.byContradiction (fun z => c600 h z u29)
  let u51 : (A s 51) := Classical.byContradiction (fun z => c601 h u29 z)
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u360 : (¬ A s 360) := fun z => c475 h u359 z
  let u8 : (¬ A s 8) := fun z => c11 h u7 z
  let u52 : (¬ A s 52) := fun z => c69 h u51 z
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h x5 z u316)
  let u338 : (A s 338) := Classical.byContradiction (fun z => c631 h u316 z u360)
  let u30 : (A s 30) := Classical.byContradiction (fun z => c617 h u8 z u52)
  let u74 : (A s 74) := Classical.byContradiction (fun z => c619 h u52 z u96)
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u339 : (¬ A s 339) := fun z => c447 h u338 z
  let u340 : (¬ A s 340) := fun z => c448 h u338 z
  let u31 : (¬ A s 31) := fun z => c41 h u30 z
  let u32 : (¬ A s 32) := fun z => c42 h u30 z
  let u75 : (¬ A s 75) := fun z => c99 h u74 z
  let u76 : (¬ A s 76) := fun z => c100 h u74 z
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h x1 z u296)
  let u318 : (A s 318) := Classical.byContradiction (fun z => c659 h u296 z u340)
  let u54 : (A s 54) := Classical.byContradiction (fun z => c647 h u32 z u76)
  let u98 : (A s 98) := Classical.byContradiction (fun z => c649 h u76 z u120)
  let u273 : (¬ A s 273) := fun z => c362 h z u274
  let u275 : (¬ A s 275) := fun z => c363 h u274 z
  let u317 : (¬ A s 317) := fun z => c420 h z u318
  let u319 : (¬ A s 319) := fun z => c421 h u318 z
  let u53 : (¬ A s 53) := fun z => c72 h z u54
  let u97 : (¬ A s 97) := fun z => c130 h z u98
  let u99 : (¬ A s 99) := fun z => c131 h u98 z
  let u253 : (A s 253) := Classical.byContradiction (fun z => c673 h z u275)
  let u297 : (A s 297) := Classical.byContradiction (fun z => c674 h u275 z)
  let u229 : (A s 229) := Classical.byContradiction (fun z => c643 h z x2 u273 u295 u317 u339)
  let u361 : (A s 361) := Classical.byContradiction (fun z => c644 h x2 u273 u295 u317 u339 z)
  let u341 : (A s 341) := Classical.byContradiction (fun z => c676 h u319 z)
  let u141 : (A s 141) := Classical.byContradiction (fun z => c634 h u31 u53 u75 u97 u119 z)
  let u121 : (A s 121) := Classical.byContradiction (fun z => c666 h u99 z)
  let u254 : (¬ A s 254) := fun z => c335 h u253 z
  let u255 : (¬ A s 255) := fun z => c336 h u253 z
  let u298 : (¬ A s 298) := fun z => c393 h u297 z
  let u299 : (¬ A s 299) := fun z => c394 h u297 z
  let u230 : (¬ A s 230) := fun z => c304 h u229 z
  let u362 : (¬ A s 362) := fun z => c478 h u361 z
  let u342 : (¬ A s 342) := fun z => c451 h u341 z
  let u343 : (¬ A s 343) := fun z => c452 h u341 z
  let u142 : (¬ A s 142) := fun z => c188 h u141 z
  let u122 : (¬ A s 122) := fun z => c161 h u121 z
  let u123 : (¬ A s 123) := fun z => c162 h u121 z
  let u208 : (A s 208) := Classical.byContradiction (fun z => c655 h z u230 x1)
  let u384 : (A s 384) := Classical.byContradiction (fun z => c661 h u340 u362 z)
  let u164 : (A s 164) := Classical.byContradiction (fun z => c651 h u120 u142 z)
  let u209 : (¬ A s 209) := fun z => c276 h u208 z
  let u385 : (¬ A s 385) := fun z => c508 h u384 z
  let u165 : (¬ A s 165) := fun z => c218 h u164 z
  let u187 : (A s 187) := Classical.byContradiction (fun z => c670 h z u209)
  let u231 : (A s 231) := Classical.byContradiction (fun z => c671 h u209 z)
  let u363 : (A s 363) := Classical.byContradiction (fun z => c678 h z u385)
  let u143 : (A s 143) := Classical.byContradiction (fun z => c668 h z u165)
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u232 : (¬ A s 232) := fun z => c306 h u231 z
  let u233 : (¬ A s 233) := fun z => c307 h u231 z
  let u364 : (¬ A s 364) := fun z => c480 h u363 z
  let u365 : (¬ A s 365) := fun z => c481 h u363 z
  let u145 : (¬ A s 145) := fun z => c191 h u143 z
  let u210 : (A s 210) := Classical.byContradiction (fun z => c687 h u188 z u232 u254)
  let u167 : (¬ A s 167) := fun z => c855 h z u122 u188
  let u276 : (A s 276) := Classical.byContradiction (fun z => c689 h u232 u254 z u298)
  let u320 : (A s 320) := Classical.byContradiction (fun z => c692 h u298 z u342 u364)
  let u211 : (¬ A s 211) := fun z => c279 h u210 z
  let u277 : (¬ A s 277) := fun z => c366 h u276 z
  let u321 : (¬ A s 321) := fun z => c424 h u320 z
  c699 h u123 u145 u167 u189 u211 u233 u255 u277 u299 u321 u343 u365
theorem c942 : (A s 244) → (A s 288) → (A s 222) → (¬ A s 291) → (¬ A s 287) → (¬ A s 225) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → (¬ A s 71) → (¬ A s 67) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u289 : (¬ A s 289) := fun z => c382 h x1 z
  let u224 : (¬ A s 224) := fun z => c296 h x2 z
  let u223 : (¬ A s 223) := fun z => c295 h x2 z
  let u243 : (¬ A s 243) := fun z => c323 h z x0
  let u245 : (¬ A s 245) := fun z => c324 h x0 z
  let u246 : (¬ A s 246) := fun z => c325 h x0 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c532 h z x6 u243)
  let u265 : (A s 265) := Classical.byContradiction (fun z => c533 h x6 u243 z)
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u269 : (¬ A s 269) := fun z => c349 h u265 z
  let u268 : (¬ A s 268) := fun z => c355 h u267 z
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u247 : (A s 247) := Classical.byContradiction (fun z => c588 h x5 z u269 x3)
  let u177 : (¬ A s 177) := fun z => c236 h z u178
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u249 : (¬ A s 249) := fun z => c328 h u247 z
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h x8 z u177)
  let u201 : (A s 201) := Classical.byContradiction (fun z => c564 h u179 z u223 u245)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c610 h z u249)
  let u271 : (A s 271) := Classical.byContradiction (fun z => c611 h u249 z)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u156 : (¬ A s 156) := fun z => c207 h u155 z
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c584 h x7 u159 z u203)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z u156)
  let u250 : (A s 250) := Classical.byContradiction (fun z => c627 h u228 z u272)
  let u183 : (¬ A s 183) := fun z => c241 h u181 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u251 : (¬ A s 251) := fun z => c331 h u250 z
  let u252 : (¬ A s 252) := fun z => c332 h u250 z
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z u183)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c608 h u183 z)
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u185 : (¬ A s 185) := fun z => c244 h u184 z
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u115 : (¬ A s 115) := fun z => c941 h z u252 u251 u136 u135 u272 u202 u180 u179 u268 u269 u246 x1 u224 x3 x4 x8 x9 x10
  let u93 : (A s 93) := Classical.byContradiction (fun z => c581 h x9 z u115 x7)
  let u95 : (¬ A s 95) := fun z => c125 h u93 z
  let u73 : (A s 73) := Classical.byContradiction (fun z => c603 h z u95)
  let u117 : (A s 117) := Classical.byContradiction (fun z => c604 h u95 z)
  let u74 : (¬ A s 74) := fun z => c98 h u73 z
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u96 : (A s 96) := Classical.byContradiction (fun z => c620 h u74 z u118)
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z u162)
  let u97 : (¬ A s 97) := fun z => c128 h u96 z
  let u98 : (¬ A s 98) := fun z => c129 h u96 z
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u164 : (A s 164) := Classical.byContradiction (fun z => c652 h u142 z u186)
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u163 : (¬ A s 163) := fun z => c217 h z u164
  let u165 : (¬ A s 165) := fun z => c218 h u164 z
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u121 : (¬ A s 121) := fun z => c160 h u120 z
  let u143 : (A s 143) := Classical.byContradiction (fun z => c668 h z u165)
  let u187 : (A s 187) := Classical.byContradiction (fun z => c669 h u165 z)
  let u207 : (A s 207) := Classical.byContradiction (fun z => c637 h u97 u119 u141 u163 u185 z)
  let u75 : (A s 75) := Classical.byContradiction (fun z => c636 h z u97 u119 u141 u163 u185)
  let u99 : (A s 99) := Classical.byContradiction (fun z => c666 h z u121)
  let u144 : (¬ A s 144) := fun z => c190 h u143 z
  let u145 : (¬ A s 145) := fun z => c191 h u143 z
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u208 : (¬ A s 208) := fun z => c275 h u207 z
  let u76 : (¬ A s 76) := fun z => c101 h u75 z
  let u100 : (¬ A s 100) := fun z => c132 h u99 z
  let u101 : (¬ A s 101) := fun z => c133 h u99 z
  let u230 : (A s 230) := Classical.byContradiction (fun z => c654 h u186 u208 z)
  let u54 : (A s 54) := Classical.byContradiction (fun z => c648 h z u76 u98)
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  let u231 : (¬ A s 231) := fun z => c305 h u230 z
  let u55 : (¬ A s 55) := fun z => c73 h u54 z
  let u209 : (A s 209) := Classical.byContradiction (fun z => c671 h z u231)
  let u253 : (A s 253) := Classical.byContradiction (fun z => c672 h u231 z)
  let u33 : (A s 33) := Classical.byContradiction (fun z => c663 h z u55)
  let u77 : (A s 77) := Classical.byContradiction (fun z => c664 h u55 z)
  let u210 : (¬ A s 210) := fun z => c277 h u209 z
  let u211 : (¬ A s 211) := fun z => c278 h u209 z
  let u254 : (¬ A s 254) := fun z => c335 h u253 z
  let u255 : (¬ A s 255) := fun z => c336 h u253 z
  let u34 : (¬ A s 34) := fun z => c45 h u33 z
  let u35 : (¬ A s 35) := fun z => c46 h u33 z
  let u78 : (¬ A s 78) := fun z => c103 h u77 z
  let u79 : (¬ A s 79) := fun z => c104 h u77 z
  let u166 : (A s 166) := Classical.byContradiction (fun z => c685 h u144 z u188 u210)
  let u232 : (A s 232) := Classical.byContradiction (fun z => c687 h u188 u210 z u254)
  let u56 : (A s 56) := Classical.byContradiction (fun z => c680 h u34 z u78 u100)
  let u122 : (A s 122) := Classical.byContradiction (fun z => c682 h u78 u100 z u144)
  let u167 : (¬ A s 167) := fun z => c221 h u166 z
  let u233 : (¬ A s 233) := fun z => c308 h u232 z
  let u57 : (¬ A s 57) := fun z => c76 h u56 z
  let u123 : (¬ A s 123) := fun z => c163 h u122 z
  let u277 : (A s 277) := Classical.byContradiction (fun z => c695 h u35 u57 u79 u101 u123 u145 u167 u189 u211 u233 u255 z)
  let u275 : (¬ A s 275) := fun z => c365 h z u277
  let u276 : (¬ A s 276) := fun z => c366 h z u277
  let u297 : (A s 297) := Classical.byContradiction (fun z => c674 h u275 z)
  let u296 : (¬ A s 296) := fun z => c392 h z u297
  let u298 : (¬ A s 298) := fun z => c393 h u297 z
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h u252 z u296)
  let u320 : (A s 320) := Classical.byContradiction (fun z => c690 h u254 u276 u298 z)
  let u273 : (¬ A s 273) := fun z => c362 h z u274
  let u319 : (¬ A s 319) := fun z => c422 h z u320
  let u341 : (A s 341) := Classical.byContradiction (fun z => c676 h u319 z)
  let u340 : (¬ A s 340) := fun z => c450 h z u341
  let u318 : (A s 318) := Classical.byContradiction (fun z => c659 h u296 z u340)
  let u316 : (¬ A s 316) := fun z => c419 h z u318
  let u317 : (¬ A s 317) := fun z => c420 h z u318
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u293 : (¬ A s 293) := fun z => c388 h z u294
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u315 : (A s 315) := Classical.byContradiction (fun z => c613 h u293 z)
  let u339 : (A s 339) := Classical.byContradiction (fun z => c643 h u229 u251 u273 u295 u317 z)
  let u313 : (¬ A s 313) := fun z => c415 h z u315
  let u338 : (¬ A s 338) := fun z => c447 h z u339
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h u269 x3 u313 z)
  let u360 : (A s 360) := Classical.byContradiction (fun z => c631 h u316 u338 z)
  let u337 : (¬ A s 337) := fun z => c444 h u335 z
  let u359 : (¬ A s 359) := fun z => c475 h z u360
  c615 h u337 u359
theorem c943 : (A s 178) → (¬ A s 180) → (¬ A s 202) → (¬ A s 274) → (¬ A s 273) → (¬ A s 312) → (¬ A s 250) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 224) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → (¬ A s 71) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
  let u177 : (¬ A s 177) := fun z => c236 h z x0
  let u179 : (¬ A s 179) := fun z => c237 h x0 z
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h x13 z u177)
  let u199 : (A s 199) := Classical.byContradiction (fun z => c531 h u177 z x11)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u156 : (¬ A s 156) := fun z => c207 h u155 z
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c584 h x12 u159 z u203)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z u156)
  let u183 : (¬ A s 183) := fun z => c241 h u181 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z u183)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c608 h u183 z)
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u228 : (A s 228) := Classical.byContradiction (fun z => c626 h u206 z x6)
  let u185 : (¬ A s 185) := fun z => c244 h u184 z
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u229 : (¬ A s 229) := fun z => c302 h u228 z
  let u230 : (¬ A s 230) := fun z => c303 h u228 z
  let u252 : (A s 252) := Classical.byContradiction (fun z => c656 h u230 z x3)
  let u208 : (A s 208) := Classical.byContradiction (fun z => c654 h u186 z u230)
  let u251 : (¬ A s 251) := fun z => c333 h z u252
  let u207 : (¬ A s 207) := fun z => c275 h z u208
  let u163 : (A s 163) := Classical.byContradiction (fun z => c640 h z u185 u207 u229 u251 x4)
  let u164 : (¬ A s 164) := fun z => c217 h u163 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c652 h z u164 u186)
  let u140 : (¬ A s 140) := fun z => c187 h z u142
  let u118 : (A s 118) := Classical.byContradiction (fun z => c622 h z u140 u162)
  let u117 : (¬ A s 117) := fun z => c156 h z u118
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u93 : (¬ A s 93) := fun z => c125 h z u95
  let u115 : (A s 115) := Classical.byContradiction (fun z => c581 h x14 u93 z x12)
  let u111 : (¬ A s 111) := fun z => c146 h z u115
  let u89 : (A s 89) := Classical.byContradiction (fun z => c527 h z u111 x13)
  let u90 : (¬ A s 90) := fun z => c120 h u89 z
  let u68 : (A s 68) := Classical.byContradiction (fun z => c542 h z u90)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c543 h u90 z)
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u157 : (A s 157) := Classical.byContradiction (fun z => c561 h u113 u135 z u179)
  let u91 : (A s 91) := Classical.byContradiction (fun z => c559 h u69 z u113 u135)
  let u158 : (¬ A s 158) := fun z => c210 h u157 z
  let u92 : (¬ A s 92) := fun z => c123 h u91 z
  c574 h u70 u92 u114 u136 u158 x1 x2 x10 x7 x8 x9 x5
theorem c944 : (¬ A s 180) → (¬ A s 202) → (¬ A s 274) → (¬ A s 273) → (¬ A s 312) → (¬ A s 250) → (¬ A s 334) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 224) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → (¬ A s 71) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
  let u178 : (¬ A s 178) := fun z => c943 h z x0 x1 x2 x3 x4 x5 x7 x8 x9 x10 x11 x12 x13 x14
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u155 : (¬ A s 155) := fun z => c207 h z u156
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u111 : (A s 111) := Classical.byContradiction (fun z => c528 h z x13 u155)
  let u112 : (¬ A s 112) := fun z => c149 h u111 z
  let u90 : (A s 90) := Classical.byContradiction (fun z => c543 h z u112)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c544 h u112 z)
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u113 : (A s 113) := Classical.byContradiction (fun z => c560 h u91 z u135 u157)
  let u114 : (A s 114) := Classical.byContradiction (fun z => c575 h u92 z u136 u158 x0 x1 x10 x7 x8 x9 x4 x6)
  c152 h u113 u114
theorem c945 : (A s 180) → (¬ A s 223) → False :=
  fun x0 x1 =>
  let u178 : (¬ A s 178) := fun z => c238 h z x0
  let u179 : (¬ A s 179) := fun z => c239 h z x0
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  c563 h u157 u179 u201 x1
theorem c946 : (¬ A s 180) → (¬ A s 274) → (¬ A s 71) → (¬ A s 273) → (¬ A s 312) → (¬ A s 250) → (¬ A s 334) → (¬ A s 246) → (¬ A s 268) → (¬ A s 290) → (¬ A s 224) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  let u202 : (A s 202) := Classical.byContradiction (fun z => c944 h x0 z x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x2)
  let u200 : (¬ A s 200) := fun z => c267 h z u202
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u177 : (¬ A s 177) := fun z => c236 h z u178
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h x13 z u177)
  let u199 : (A s 199) := Classical.byContradiction (fun z => c531 h u177 z x11)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c584 h x12 u159 z u203)
  let u183 : (¬ A s 183) := fun z => c241 h u181 z
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z u183)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c608 h u183 z)
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u228 : (A s 228) := Classical.byContradiction (fun z => c626 h u206 z x5)
  let u185 : (¬ A s 185) := fun z => c244 h u184 z
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u229 : (¬ A s 229) := fun z => c302 h u228 z
  let u230 : (¬ A s 230) := fun z => c303 h u228 z
  let u252 : (A s 252) := Classical.byContradiction (fun z => c656 h u230 z x1)
  let u208 : (A s 208) := Classical.byContradiction (fun z => c654 h u186 z u230)
  let u251 : (¬ A s 251) := fun z => c333 h z u252
  let u253 : (¬ A s 253) := fun z => c334 h u252 z
  let u207 : (¬ A s 207) := fun z => c275 h z u208
  let u209 : (¬ A s 209) := fun z => c276 h u208 z
  let u231 : (A s 231) := Classical.byContradiction (fun z => c672 h z u253)
  let u275 : (A s 275) := Classical.byContradiction (fun z => c673 h u253 z)
  let u295 : (A s 295) := Classical.byContradiction (fun z => c641 h u185 u207 u229 u251 x3 z)
  let u163 : (A s 163) := Classical.byContradiction (fun z => c640 h z u185 u207 u229 u251 x3)
  let u121 : (A s 121) := Classical.byContradiction (fun z => c853 h z u207 u186 u185 u229 u162)
  let u187 : (A s 187) := Classical.byContradiction (fun z => c670 h z u209)
  let u232 : (¬ A s 232) := fun z => c306 h u231 z
  let u233 : (¬ A s 233) := fun z => c307 h u231 z
  let u276 : (¬ A s 276) := fun z => c364 h u275 z
  let u277 : (¬ A s 277) := fun z => c365 h u275 z
  let u296 : (¬ A s 296) := fun z => c391 h u295 z
  let u164 : (¬ A s 164) := fun z => c217 h u163 z
  let u120 : (¬ A s 120) := fun z => c160 h z u121
  let u122 : (¬ A s 122) := fun z => c161 h u121 z
  let u123 : (¬ A s 123) := fun z => c162 h u121 z
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u318 : (A s 318) := Classical.byContradiction (fun z => c658 h x1 u296 z)
  let u142 : (A s 142) := Classical.byContradiction (fun z => c652 h z u164 u186)
  let u167 : (¬ A s 167) := fun z => c855 h z u122 u188
  let u145 : (¬ A s 145) := fun z => c854 h z u122 u188
  let u319 : (¬ A s 319) := fun z => c421 h u318 z
  let u140 : (¬ A s 140) := fun z => c187 h z u142
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u143 : (¬ A s 143) := fun z => c189 h u142 z
  let u297 : (A s 297) := Classical.byContradiction (fun z => c675 h z u319)
  let u341 : (A s 341) := Classical.byContradiction (fun z => c676 h u319 z)
  let u118 : (A s 118) := Classical.byContradiction (fun z => c622 h z u140 u162)
  let u165 : (A s 165) := Classical.byContradiction (fun z => c668 h u143 z)
  let u298 : (¬ A s 298) := fun z => c393 h u297 z
  let u299 : (¬ A s 299) := fun z => c394 h u297 z
  let u342 : (¬ A s 342) := fun z => c451 h u341 z
  let u343 : (¬ A s 343) := fun z => c452 h u341 z
  let u117 : (¬ A s 117) := fun z => c156 h z u118
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u166 : (¬ A s 166) := fun z => c219 h u165 z
  let u254 : (A s 254) := Classical.byContradiction (fun z => c689 h u232 z u276 u298)
  let u320 : (A s 320) := Classical.byContradiction (fun z => c691 h u276 u298 z u342)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u210 : (A s 210) := Classical.byContradiction (fun z => c686 h u166 u188 z u232)
  let u255 : (¬ A s 255) := fun z => c337 h u254 z
  let u321 : (¬ A s 321) := fun z => c424 h u320 z
  let u93 : (¬ A s 93) := fun z => c125 h z u95
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u211 : (¬ A s 211) := fun z => c279 h u210 z
  let u101 : (A s 101) := Classical.byContradiction (fun z => c698 h z u123 u145 u167 u189 u211 u233 u255 u277 u299 u321 u343)
  let u99 : (¬ A s 99) := fun z => c133 h z u101
  let u100 : (¬ A s 100) := fun z => c134 h z u101
  let u77 : (A s 77) := Classical.byContradiction (fun z => c665 h z u99)
  let u76 : (¬ A s 76) := fun z => c102 h z u77
  let u78 : (¬ A s 78) := fun z => c103 h u77 z
  let u98 : (A s 98) := Classical.byContradiction (fun z => c649 h u76 z u120)
  let u56 : (A s 56) := Classical.byContradiction (fun z => c681 h z u78 u100 u122)
  let u97 : (¬ A s 97) := fun z => c130 h z u98
  let u55 : (¬ A s 55) := fun z => c74 h z u56
  let u33 : (A s 33) := Classical.byContradiction (fun z => c663 h z u55)
  let u32 : (¬ A s 32) := fun z => c44 h z u33
  let u54 : (A s 54) := Classical.byContradiction (fun z => c647 h u32 z u76)
  let u52 : (¬ A s 52) := fun z => c71 h z u54
  let u53 : (¬ A s 53) := fun z => c72 h z u54
  let u74 : (A s 74) := Classical.byContradiction (fun z => c619 h u52 z u96)
  let u73 : (¬ A s 73) := fun z => c98 h z u74
  let u75 : (¬ A s 75) := fun z => c99 h u74 z
  let u51 : (A s 51) := Classical.byContradiction (fun z => c602 h z u73)
  let u31 : (A s 31) := Classical.byContradiction (fun z => c634 h z u53 u75 u97 u119 u141)
  let u49 : (¬ A s 49) := fun z => c67 h z u51
  let u30 : (¬ A s 30) := fun z => c41 h z u31
  let u27 : (A s 27) := Classical.byContradiction (fun z => c579 h z u49 x2 u93)
  let u8 : (A s 8) := Classical.byContradiction (fun z => c617 h z u30 u52)
  let u29 : (¬ A s 29) := fun z => c38 h u27 z
  let u7 : (¬ A s 7) := fun z => c11 h z u8
  c600 h u7 u29
theorem c947 : (A s 288) → (A s 222) → (¬ A s 291) → (¬ A s 287) → (¬ A s 225) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → (¬ A s 71) → (¬ A s 67) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let u223 : (¬ A s 223) := fun z => c295 h x1 z
  let u180 : (¬ A s 180) := fun z => c945 h z u223
  let u224 : (¬ A s 224) := fun z => c296 h x1 z
  let u289 : (¬ A s 289) := fun z => c382 h x0 z
  let u290 : (¬ A s 290) := fun z => c383 h x0 z
  let u244 : (¬ A s 244) := fun z => c942 h z x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  let u266 : (A s 266) := Classical.byContradiction (fun z => c550 h u244 z)
  let u265 : (¬ A s 265) := fun z => c352 h z u266
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u243 : (A s 243) := Classical.byContradiction (fun z => c534 h z u265 x3)
  let u309 : (A s 309) := Classical.byContradiction (fun z => c535 h u265 x3 z)
  let u245 : (A s 245) := Classical.byContradiction (fun z => c566 h u223 z u267 u289)
  let u247 : (¬ A s 247) := fun z => c320 h u243 z
  let u310 : (¬ A s 310) := fun z => c410 h u309 z
  let u246 : (¬ A s 246) := fun z => c326 h u245 z
  let u269 : (A s 269) := Classical.byContradiction (fun z => c588 h x4 u247 z x2)
  let u332 : (A s 332) := Classical.byContradiction (fun z => c553 h u310 z)
  let u271 : (¬ A s 271) := fun z => c357 h u269 z
  let u333 : (¬ A s 333) := fun z => c440 h u332 z
  let u334 : (¬ A s 334) := fun z => c441 h u332 z
  let u249 : (A s 249) := Classical.byContradiction (fun z => c611 h z u271)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u311 : (A s 311) := Classical.byContradiction (fun z => c568 h u267 u289 z u333)
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u312 : (¬ A s 312) := fun z => c413 h u311 z
  let u272 : (A s 272) := Classical.byContradiction (fun z => c628 h u250 z u294)
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u274 : (¬ A s 274) := fun z => c361 h u272 z
  c946 h u180 u274 x8 u273 u312 u250 u334 u246 u268 u290 u224 x5 x6 x7
theorem c948 : (¬ A s 288) → (¬ A s 287) → False :=
  fun x0 x1 =>
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z x0)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h x0 z)
  let u265 : (¬ A s 265) := fun z => c352 h z u266
  let u309 : (¬ A s 309) := fun z => c410 h z u310
  c535 h u265 x1 u309
theorem c949 : (A s 288) → (¬ A s 67) → (¬ A s 291) → (¬ A s 287) → (¬ A s 225) → (¬ A s 221) → (¬ A s 137) → (¬ A s 133) → (¬ A s 71) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u222 : (¬ A s 222) := fun z => c947 h x0 z x2 x3 x4 x5 x6 x7 x8 x1
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u199 : (¬ A s 199) := fun z => c265 h z u200
  let u243 : (¬ A s 243) := fun z => c323 h z u244
  c532 h u199 x5 u243
theorem c950 : (A s 149) → (A s 170) → False :=
  fun x0 x1 =>
  let u130 : (A s 130) := Classical.byContradiction (fun z => c940 h z x1)
  let u129 : (¬ A s 129) := fun z => c171 h z u130
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u236 : (¬ A s 236) := fun z => c939 h z x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u237 : (A s 237) := Classical.byContradiction (fun z => c749 h u215 z u259)
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h u195 z u239)
  let u216 : (¬ A s 216) := fun z => c286 h z u217
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u132 : (¬ A s 132) := fun z => c859 h z u215
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u168 : (¬ A s 168) := fun z => c223 h z x1
  let u148 : (¬ A s 148) := fun z => c196 h z x0
  let u150 : (¬ A s 150) := fun z => c197 h x0 z
  let u151 : (¬ A s 151) := fun z => c198 h x0 z
  let u330 : (A s 330) := Classical.byContradiction (fun z => c864 h u237 x0 u195 u194 u132 z)
  let u126 : (A s 126) := Classical.byContradiction (fun z => c728 h z u148)
  let u173 : (A s 173) := Classical.byContradiction (fun z => c775 h u151 z u195)
  let u107 : (A s 107) := Classical.byContradiction (fun z => c773 h z u129 u151)
  let u328 : (¬ A s 328) := fun z => c434 h z u330
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u172 : (¬ A s 172) := fun z => c228 h z u173
  let u105 : (¬ A s 105) := fun z => c140 h z u107
  let u306 : (A s 306) := Classical.byContradiction (fun z => c798 h z u328)
  let u260 : (A s 260) := Classical.byContradiction (fun z => c762 h u150 u172 u194 u216 u238 z)
  let u83 : (A s 83) := Classical.byContradiction (fun z => c743 h z u105 u127)
  let u305 : (¬ A s 305) := fun z => c403 h z u306
  let u261 : (¬ A s 261) := fun z => c344 h u260 z
  let u82 : (¬ A s 82) := fun z => c109 h z u83
  let u283 : (A s 283) := Classical.byContradiction (fun z => c780 h u261 z u305)
  let u60 : (A s 60) := Classical.byContradiction (fun z => c725 h z u82)
  let u104 : (A s 104) := Classical.byContradiction (fun z => c726 h u82 z)
  let u281 : (¬ A s 281) := fun z => c372 h z u283
  let u58 : (¬ A s 58) := fun z => c78 h z u60
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u303 : (A s 303) := Classical.byContradiction (fun z => c751 h u259 u281 z)
  let u80 : (A s 80) := Classical.byContradiction (fun z => c703 h u58 z u102 u124)
  let u146 : (A s 146) := Classical.byContradiction (fun z => c705 h u102 u124 z u168)
  let u302 : (¬ A s 302) := fun z => c399 h z u303
  let u67 : (¬ A s 67) := fun z => c89 h z u80
  let u71 : (¬ A s 71) := fun z => c90 h z u80
  let u133 : (¬ A s 133) := fun z => c176 h z u146
  let u137 : (¬ A s 137) := fun z => c177 h z u146
  let u280 : (A s 280) := Classical.byContradiction (fun z => c735 h z u302)
  let u324 : (A s 324) := Classical.byContradiction (fun z => c736 h u302 z)
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u322 : (¬ A s 322) := fun z => c426 h z u324
  let u234 : (A s 234) := Classical.byContradiction (fun z => c710 h u212 z u256 u278)
  let u300 : (A s 300) := Classical.byContradiction (fun z => c712 h u256 u278 z u322)
  let u221 : (¬ A s 221) := fun z => c292 h z u234
  let u225 : (¬ A s 225) := fun z => c293 h z u234
  let u287 : (¬ A s 287) := fun z => c379 h z u300
  let u291 : (¬ A s 291) := fun z => c380 h z u300
  let u288 : (A s 288) := Classical.byContradiction (fun z => c948 h z u287)
  c949 h u288 u67 u291 u287 u225 u221 u137 u133 u71
theorem c951 : (A s 49) → (¬ A s 92) → (¬ A s 158) → (¬ A s 162) → (¬ A s 118) → (¬ A s 114) → (¬ A s 70) → (¬ A s 69) → (¬ A s 67) → (¬ A s 180) → (¬ A s 179) → (¬ A s 136) → (¬ A s 159) → (A s 190) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h x4 z x3)
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u181 : (¬ A s 181) := fun z => c235 h z x13
  let u177 : (¬ A s 177) := fun z => c234 h z x13
  let u45 : (¬ A s 45) := fun z => c59 h z x0
  let u51 : (¬ A s 51) := fun z => c67 h x0 z
  let u23 : (A s 23) := Classical.byContradiction (fun z => c524 h z u45 x8)
  let u29 : (A s 29) := Classical.byContradiction (fun z => c601 h z u51)
  let u73 : (A s 73) := Classical.byContradiction (fun z => c602 h u51 z)
  let u24 : (¬ A s 24) := fun z => c33 h u23 z
  let u30 : (¬ A s 30) := fun z => c40 h u29 z
  let u74 : (¬ A s 74) := fun z => c98 h u73 z
  let u2 : (A s 2) := Classical.byContradiction (fun z => c539 h z u24)
  let u46 : (A s 46) := Classical.byContradiction (fun z => c540 h u24 z)
  let u52 : (A s 52) := Classical.byContradiction (fun z => c618 h u30 z u74)
  let u96 : (A s 96) := Classical.byContradiction (fun z => c620 h u74 z x4)
  let u3 : (¬ A s 3) := fun z => c5 h u2 z
  let u4 : (¬ A s 4) := fun z => c6 h u2 z
  let u47 : (¬ A s 47) := fun z => c63 h u46 z
  let u48 : (¬ A s 48) := fun z => c64 h u46 z
  let u53 : (¬ A s 53) := fun z => c70 h u52 z
  let u54 : (¬ A s 54) := fun z => c71 h u52 z
  let u97 : (¬ A s 97) := fun z => c128 h u96 z
  let u98 : (¬ A s 98) := fun z => c129 h u96 z
  let u25 : (A s 25) := Classical.byContradiction (fun z => c556 h u3 z u47 x7)
  let u76 : (A s 76) := Classical.byContradiction (fun z => c648 h u54 z u98)
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u26 : (¬ A s 26) := fun z => c36 h u25 z
  let u75 : (¬ A s 75) := fun z => c101 h z u76
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u163 : (A s 163) := Classical.byContradiction (fun z => c635 h u53 u75 u97 u119 u141 z)
  let u164 : (¬ A s 164) := fun z => c217 h u163 z
  let u186 : (A s 186) := Classical.byContradiction (fun z => c652 h u142 u164 z)
  let u184 : (¬ A s 184) := fun z => c245 h z u186
  let u206 : (A s 206) := Classical.byContradiction (fun z => c624 h x3 u184 z)
  let u205 : (¬ A s 205) := fun z => c272 h z u206
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u225 : (¬ A s 225) := fun z => c299 h z u227
  let u203 : (A s 203) := Classical.byContradiction (fun z => c585 h x12 u181 z u225)
  let u199 : (¬ A s 199) := fun z => c262 h z u203
  let u221 : (A s 221) := Classical.byContradiction (fun z => c531 h u177 u199 z)
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u223 : (A s 223) := Classical.byContradiction (fun z => c564 h x10 u201 z u245)
  let u224 : (A s 224) := Classical.byContradiction (fun z => c571 h u4 u26 u48 x6 x1 x5 x11 x2 x9 u202 z u246)
  c297 h u223 u224
theorem c952 : (A s 221) → (¬ A s 92) → (¬ A s 158) → (¬ A s 114) → (¬ A s 70) → (¬ A s 180) → (¬ A s 179) → (¬ A s 136) → (¬ A s 236) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h x8 z)
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z x8)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u234 : (¬ A s 234) := fun z => c292 h x0 z
  let u222 : (¬ A s 222) := fun z => c294 h x0 z
  let u278 : (A s 278) := Classical.byContradiction (fun z => c710 h u212 u234 u256 z)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u243 : (¬ A s 243) := fun z => c323 h z u244
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u223 : (A s 223) := Classical.byContradiction (fun z => c564 h x6 u201 z u245)
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u312 : (¬ A s 312) := fun z => c412 h u310 z
  let u290 : (A s 290) := Classical.byContradiction (fun z => c574 h x4 x1 x3 x7 x2 x5 u202 u224 u246 u268 z u312)
  let u289 : (A s 289) := Classical.byContradiction (fun z => c567 h u245 u267 z u311)
  c384 h u289 u290
theorem c953 : (¬ A s 133) → (A s 170) → False :=
  fun x0 x1 =>
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u149 : (¬ A s 149) := fun z => c950 h z x1
  let u127 : (A s 127) := Classical.byContradiction (fun z => c745 h z u149 u171)
  let u126 : (¬ A s 126) := fun z => c167 h z u127
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u168 : (¬ A s 168) := fun z => c223 h z x1
  let u148 : (A s 148) := Classical.byContradiction (fun z => c728 h u126 z)
  let u146 : (¬ A s 146) := fun z => c194 h z u148
  let u124 : (A s 124) := Classical.byContradiction (fun z => c705 h u102 z u146 u168)
  let u115 : (¬ A s 115) := fun z => c148 h z u124
  let u111 : (¬ A s 111) := fun z => c147 h z u124
  let u236 : (¬ A s 236) := fun z => c939 h z x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u190 : (A s 190) := Classical.byContradiction (fun z => c707 h u146 u168 z u212)
  let u181 : (¬ A s 181) := fun z => c235 h z u190
  let u177 : (¬ A s 177) := fun z => c234 h z u190
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u128 : (¬ A s 128) := fun z => c168 h u127 z
  let u130 : (A s 130) := Classical.byContradiction (fun z => c940 h z x1)
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u129 : (¬ A s 129) := fun z => c171 h z u130
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u237 : (A s 237) := Classical.byContradiction (fun z => c749 h u215 z u259)
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h u195 z u239)
  let u218 : (¬ A s 218) := fun z => c287 h u217 z
  let u240 : (A s 240) := Classical.byContradiction (fun z => c794 h u218 z)
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u196 : (A s 196) := Classical.byContradiction (fun z => c793 h z u218)
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u216 : (¬ A s 216) := fun z => c286 h z u217
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u132 : (¬ A s 132) := fun z => c859 h z u215
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u155 : (A s 155) := Classical.byContradiction (fun z => c529 h x0 z u177)
  let u89 : (A s 89) := Classical.byContradiction (fun z => c527 h z u111 x0)
  let u159 : (¬ A s 159) := fun z => c204 h u155 z
  let u156 : (¬ A s 156) := fun z => c207 h u155 z
  let u93 : (¬ A s 93) := fun z => c117 h u89 z
  let u90 : (¬ A s 90) := fun z => c120 h u89 z
  let u137 : (A s 137) := Classical.byContradiction (fun z => c583 h u115 z u159 u181)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c545 h z u156)
  let u178 : (A s 178) := Classical.byContradiction (fun z => c546 h u156 z)
  let u68 : (A s 68) := Classical.byContradiction (fun z => c542 h z u90)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c543 h u90 z)
  let u139 : (¬ A s 139) := fun z => c183 h u137 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u67 : (¬ A s 67) := fun z => c91 h z u68
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c606 h u139 z)
  let u157 : (A s 157) := Classical.byContradiction (fun z => c561 h u113 u135 z u179)
  let u91 : (A s 91) := Classical.byContradiction (fun z => c559 h u69 z u113 u135)
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u158 : (¬ A s 158) := fun z => c210 h u157 z
  let u92 : (¬ A s 92) := fun z => c123 h u91 z
  let u49 : (¬ A s 49) := fun z => c951 h z u92 u158 u162 u118 u114 u70 u69 u67 u180 u179 u136 u159 u190
  let u71 : (A s 71) := Classical.byContradiction (fun z => c580 h u49 z u93 u115)
  let u80 : (¬ A s 80) := fun z => c90 h u71 z
  let u221 : (¬ A s 221) := fun z => c952 h z u92 u158 u114 u70 u180 u179 u136 u236
  let u199 : (A s 199) := Classical.byContradiction (fun z => c531 h u177 z u221)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u225 : (A s 225) := Classical.byContradiction (fun z => c585 h u159 u181 u203 z)
  let u234 : (¬ A s 234) := fun z => c293 h u225 z
  let u278 : (A s 278) := Classical.byContradiction (fun z => c710 h u212 u234 u256 z)
  let u280 : (¬ A s 280) := fun z => c368 h u278 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c735 h u280 z)
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u281 : (A s 281) := Classical.byContradiction (fun z => c751 h u259 z u303)
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u261 : (A s 261) := Classical.byContradiction (fun z => c779 h u239 z u283)
  let u260 : (¬ A s 260) := fun z => c344 h z u261
  let u262 : (¬ A s 262) := fun z => c345 h u261 z
  let u172 : (A s 172) := Classical.byContradiction (fun z => c763 h z u194 u216 u238 u260 u282)
  let u304 : (A s 304) := Classical.byContradiction (fun z => c764 h u194 u216 u238 u260 u282 z)
  let u284 : (A s 284) := Classical.byContradiction (fun z => c796 h u262 z)
  let u173 : (¬ A s 173) := fun z => c228 h u172 z
  let u305 : (¬ A s 305) := fun z => c402 h u304 z
  let u285 : (¬ A s 285) := fun z => c375 h u284 z
  let u286 : (¬ A s 286) := fun z => c376 h u284 z
  let u151 : (A s 151) := Classical.byContradiction (fun z => c775 h z u173 u195)
  let u327 : (A s 327) := Classical.byContradiction (fun z => c781 h u283 u305 z)
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  let u152 : (¬ A s 152) := fun z => c200 h u151 z
  let u328 : (¬ A s 328) := fun z => c432 h u327 z
  let u174 : (A s 174) := Classical.byContradiction (fun z => c791 h u152 z)
  let u306 : (A s 306) := Classical.byContradiction (fun z => c798 h z u328)
  let u350 : (A s 350) := Classical.byContradiction (fun z => c799 h u328 z)
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u308 : (¬ A s 308) := fun z => c405 h u306 z
  let u351 : (¬ A s 351) := fun z => c462 h u350 z
  let u352 : (¬ A s 352) := fun z => c463 h u350 z
  let u219 : (A s 219) := Classical.byContradiction (fun z => c809 h u175 u197 z u241)
  let u153 : (A s 153) := Classical.byContradiction (fun z => c807 h u131 z u175 u197)
  let u263 : (A s 263) := Classical.byContradiction (fun z => c812 h u241 z u285 u307)
  let u329 : (A s 329) := Classical.byContradiction (fun z => c814 h u285 u307 z u351)
  let u220 : (¬ A s 220) := fun z => c290 h u219 z
  let u154 : (¬ A s 154) := fun z => c203 h u153 z
  let u264 : (¬ A s 264) := fun z => c348 h u263 z
  let u330 : (¬ A s 330) := fun z => c435 h u329 z
  let u110 : (A s 110) := Classical.byContradiction (fun z => c821 h z u132 u154 u176 u198 u220 u242 u264 u286 u308 u330 u352)
  let u108 : (¬ A s 108) := fun z => c144 h z u110
  let u109 : (¬ A s 109) := fun z => c145 h z u110
  let u86 : (A s 86) := Classical.byContradiction (fun z => c788 h z u108)
  let u85 : (¬ A s 85) := fun z => c113 h z u86
  let u87 : (¬ A s 87) := fun z => c114 h u86 z
  let u107 : (A s 107) := Classical.byContradiction (fun z => c772 h u85 z u129)
  let u65 : (A s 65) := Classical.byContradiction (fun z => c804 h z u87 u109 u131)
  let u106 : (¬ A s 106) := fun z => c141 h z u107
  let u64 : (¬ A s 64) := fun z => c85 h z u65
  let u42 : (A s 42) := Classical.byContradiction (fun z => c786 h z u64)
  let u41 : (¬ A s 41) := fun z => c55 h z u42
  let u63 : (A s 63) := Classical.byContradiction (fun z => c770 h u41 z u85)
  let u61 : (¬ A s 61) := fun z => c82 h z u63
  let u62 : (¬ A s 62) := fun z => c83 h z u63
  let u83 : (A s 83) := Classical.byContradiction (fun z => c742 h u61 z u105)
  let u82 : (¬ A s 82) := fun z => c109 h z u83
  let u84 : (¬ A s 84) := fun z => c110 h u83 z
  let u60 : (A s 60) := Classical.byContradiction (fun z => c725 h z u82)
  let u40 : (A s 40) := Classical.byContradiction (fun z => c757 h z u62 u84 u106 u128 u150)
  let u58 : (¬ A s 58) := fun z => c78 h z u60
  let u39 : (¬ A s 39) := fun z => c52 h z u40
  let u36 : (A s 36) := Classical.byContradiction (fun z => c702 h z u58 u80 u102)
  let u17 : (A s 17) := Classical.byContradiction (fun z => c740 h z u39 u61)
  let u38 : (¬ A s 38) := fun z => c49 h u36 z
  let u16 : (¬ A s 16) := fun z => c22 h z u17
  c723 h u16 u38
theorem c954 : (¬ A s 73) → (A s 170) → False :=
  fun x0 x1 =>
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u149 : (¬ A s 149) := fun z => c950 h z x1
  let u127 : (A s 127) := Classical.byContradiction (fun z => c745 h z u149 u171)
  let u126 : (¬ A s 126) := fun z => c167 h z u127
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u168 : (¬ A s 168) := fun z => c223 h z x1
  let u148 : (A s 148) := Classical.byContradiction (fun z => c728 h u126 z)
  let u146 : (¬ A s 146) := fun z => c194 h z u148
  let u124 : (A s 124) := Classical.byContradiction (fun z => c705 h u102 z u146 u168)
  let u115 : (¬ A s 115) := fun z => c148 h z u124
  let u236 : (¬ A s 236) := fun z => c939 h z x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u190 : (A s 190) := Classical.byContradiction (fun z => c707 h u146 u168 z u212)
  let u181 : (¬ A s 181) := fun z => c235 h z u190
  let u133 : (A s 133) := Classical.byContradiction (fun z => c953 h z x1)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u159 : (A s 159) := Classical.byContradiction (fun z => c583 h u115 u137 z u181)
  let u161 : (¬ A s 161) := fun z => c212 h u159 z
  let u139 : (A s 139) := Classical.byContradiction (fun z => c606 h z u161)
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u183 : (A s 183) := Classical.byContradiction (fun z => c607 h u161 z)
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u177 : (¬ A s 177) := fun z => c234 h z u190
  let u155 : (¬ A s 155) := fun z => c204 h z u159
  let u199 : (A s 199) := Classical.byContradiction (fun z => c530 h u155 u177 z)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u51 : (A s 51) := Classical.byContradiction (fun z => c602 h z x0)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c603 h x0 z)
  let u52 : (¬ A s 52) := fun z => c69 h u51 z
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u74 : (A s 74) := Classical.byContradiction (fun z => c619 h u52 z u96)
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u75 : (¬ A s 75) := fun z => c99 h u74 z
  let u76 : (¬ A s 76) := fun z => c100 h u74 z
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u98 : (A s 98) := Classical.byContradiction (fun z => c649 h u76 z u120)
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u143 : (¬ A s 143) := fun z => c189 h u142 z
  let u97 : (¬ A s 97) := fun z => c130 h z u98
  let u99 : (¬ A s 99) := fun z => c131 h u98 z
  let u121 : (A s 121) := Classical.byContradiction (fun z => c667 h z u143)
  let u165 : (A s 165) := Classical.byContradiction (fun z => c668 h u143 z)
  let u53 : (A s 53) := Classical.byContradiction (fun z => c635 h z u75 u97 u119 u141 u163)
  let u185 : (A s 185) := Classical.byContradiction (fun z => c636 h u75 u97 u119 u141 u163 z)
  let u77 : (A s 77) := Classical.byContradiction (fun z => c665 h z u99)
  let u122 : (¬ A s 122) := fun z => c161 h u121 z
  let u123 : (¬ A s 123) := fun z => c162 h u121 z
  let u166 : (¬ A s 166) := fun z => c219 h u165 z
  let u167 : (¬ A s 167) := fun z => c220 h u165 z
  let u54 : (¬ A s 54) := fun z => c72 h u53 z
  let u186 : (¬ A s 186) := fun z => c246 h u185 z
  let u78 : (¬ A s 78) := fun z => c103 h u77 z
  let u79 : (¬ A s 79) := fun z => c104 h u77 z
  let u32 : (A s 32) := Classical.byContradiction (fun z => c647 h z u54 u76)
  let u208 : (A s 208) := Classical.byContradiction (fun z => c653 h u164 u186 z)
  let u33 : (¬ A s 33) := fun z => c44 h u32 z
  let u206 : (¬ A s 206) := fun z => c274 h z u208
  let u207 : (¬ A s 207) := fun z => c275 h z u208
  let u209 : (¬ A s 209) := fun z => c276 h u208 z
  let u11 : (A s 11) := Classical.byContradiction (fun z => c662 h z u33)
  let u55 : (A s 55) := Classical.byContradiction (fun z => c663 h u33 z)
  let u228 : (A s 228) := Classical.byContradiction (fun z => c625 h u184 u206 z)
  let u187 : (A s 187) := Classical.byContradiction (fun z => c670 h z u209)
  let u231 : (A s 231) := Classical.byContradiction (fun z => c671 h u209 z)
  let u12 : (¬ A s 12) := fun z => c16 h u11 z
  let u13 : (¬ A s 13) := fun z => c17 h u11 z
  let u56 : (¬ A s 56) := fun z => c74 h u55 z
  let u57 : (¬ A s 57) := fun z => c75 h u55 z
  let u227 : (¬ A s 227) := fun z => c301 h z u228
  let u229 : (¬ A s 229) := fun z => c302 h u228 z
  let u230 : (¬ A s 230) := fun z => c303 h u228 z
  let u188 : (¬ A s 188) := fun z => c248 h u187 z
  let u189 : (¬ A s 189) := fun z => c249 h u187 z
  let u232 : (¬ A s 232) := fun z => c306 h u231 z
  let u233 : (¬ A s 233) := fun z => c307 h u231 z
  let u34 : (A s 34) := Classical.byContradiction (fun z => c679 h u12 z u56 u78)
  let u100 : (A s 100) := Classical.byContradiction (fun z => c681 h u56 u78 z u122)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c610 h u227 z)
  let u145 : (¬ A s 145) := fun z => c854 h z u122 u188
  let u210 : (A s 210) := Classical.byContradiction (fun z => c686 h u166 u188 z u232)
  let u35 : (¬ A s 35) := fun z => c47 h u34 z
  let u101 : (¬ A s 101) := fun z => c134 h u100 z
  let u247 : (¬ A s 247) := fun z => c328 h z u249
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u211 : (¬ A s 211) := fun z => c279 h u210 z
  let u225 : (A s 225) := Classical.byContradiction (fun z => c586 h u181 u203 z u247)
  let u255 : (A s 255) := Classical.byContradiction (fun z => c694 h u13 u35 u57 u79 u101 u123 u145 u167 u189 u211 u233 z)
  let u234 : (¬ A s 234) := fun z => c293 h u225 z
  let u253 : (¬ A s 253) := fun z => c336 h z u255
  let u254 : (¬ A s 254) := fun z => c337 h z u255
  let u278 : (A s 278) := Classical.byContradiction (fun z => c710 h u212 u234 u256 z)
  let u275 : (A s 275) := Classical.byContradiction (fun z => c673 h u253 z)
  let u269 : (¬ A s 269) := fun z => c351 h z u278
  let u274 : (¬ A s 274) := fun z => c363 h z u275
  let u276 : (¬ A s 276) := fun z => c364 h u275 z
  let u252 : (A s 252) := Classical.byContradiction (fun z => c656 h u230 z u274)
  let u298 : (A s 298) := Classical.byContradiction (fun z => c689 h u232 u254 u276 z)
  let u251 : (¬ A s 251) := fun z => c333 h z u252
  let u297 : (¬ A s 297) := fun z => c393 h z u298
  let u319 : (A s 319) := Classical.byContradiction (fun z => c675 h u297 z)
  let u318 : (¬ A s 318) := fun z => c421 h z u319
  let u296 : (A s 296) := Classical.byContradiction (fun z => c658 h u274 z u318)
  let u294 : (¬ A s 294) := fun z => c390 h z u296
  let u295 : (¬ A s 295) := fun z => c391 h z u296
  let u272 : (A s 272) := Classical.byContradiction (fun z => c628 h u250 z u294)
  let u271 : (¬ A s 271) := fun z => c359 h z u272
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u317 : (A s 317) := Classical.byContradiction (fun z => c642 h u207 u229 u251 u273 u295 z)
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u316 : (¬ A s 316) := fun z => c418 h z u317
  let u313 : (A s 313) := Classical.byContradiction (fun z => c589 h u247 u269 u291 z)
  let u338 : (A s 338) := Classical.byContradiction (fun z => c630 h u294 u316 z)
  let u315 : (¬ A s 315) := fun z => c415 h u313 z
  let u337 : (¬ A s 337) := fun z => c446 h z u338
  c614 h u315 u337
theorem c955 : (A s 281) → (A s 170) → False :=
  fun x0 x1 =>
  let u171 : (¬ A s 171) := fun z => c225 h x1 z
  let u149 : (¬ A s 149) := fun z => c950 h z x1
  let u127 : (A s 127) := Classical.byContradiction (fun z => c745 h z u149 u171)
  let u126 : (¬ A s 126) := fun z => c167 h z u127
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u168 : (¬ A s 168) := fun z => c223 h z x1
  let u148 : (A s 148) := Classical.byContradiction (fun z => c728 h u126 z)
  let u146 : (¬ A s 146) := fun z => c194 h z u148
  let u124 : (A s 124) := Classical.byContradiction (fun z => c705 h u102 z u146 u168)
  let u111 : (¬ A s 111) := fun z => c147 h z u124
  let u133 : (A s 133) := Classical.byContradiction (fun z => c953 h z x1)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u115 : (¬ A s 115) := fun z => c148 h z u124
  let u73 : (A s 73) := Classical.byContradiction (fun z => c954 h z x1)
  let u71 : (¬ A s 71) := fun z => c96 h z u73
  let u93 : (A s 93) := Classical.byContradiction (fun z => c581 h u71 z u115 u137)
  let u89 : (¬ A s 89) := fun z => c117 h z u93
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z u89 u111)
  let u80 : (¬ A s 80) := fun z => c89 h u67 z
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u128 : (¬ A s 128) := fun z => c168 h u127 z
  let u130 : (A s 130) := Classical.byContradiction (fun z => c940 h z x1)
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u129 : (¬ A s 129) := fun z => c171 h z u130
  let u236 : (¬ A s 236) := fun z => c939 h z x1
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u215 : (¬ A s 215) := fun z => c283 h u214 z
  let u193 : (A s 193) := Classical.byContradiction (fun z => c747 h u171 z u215)
  let u195 : (¬ A s 195) := fun z => c256 h u193 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u237 : (A s 237) := Classical.byContradiction (fun z => c749 h u215 z u259)
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u217 : (A s 217) := Classical.byContradiction (fun z => c777 h u195 z u239)
  let u218 : (¬ A s 218) := fun z => c287 h u217 z
  let u240 : (A s 240) := Classical.byContradiction (fun z => c794 h u218 z)
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u196 : (A s 196) := Classical.byContradiction (fun z => c793 h z u218)
  let u198 : (¬ A s 198) := fun z => c260 h u196 z
  let u197 : (¬ A s 197) := fun z => c259 h u196 z
  let u216 : (¬ A s 216) := fun z => c286 h z u217
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u194 : (¬ A s 194) := fun z => c255 h u193 z
  let u132 : (¬ A s 132) := fun z => c859 h z u215
  let u282 : (¬ A s 282) := fun z => c371 h x0 z
  let u283 : (¬ A s 283) := fun z => c372 h x0 z
  let u261 : (A s 261) := Classical.byContradiction (fun z => c779 h u239 z u283)
  let u260 : (¬ A s 260) := fun z => c344 h z u261
  let u262 : (¬ A s 262) := fun z => c345 h u261 z
  let u172 : (A s 172) := Classical.byContradiction (fun z => c763 h z u194 u216 u238 u260 u282)
  let u304 : (A s 304) := Classical.byContradiction (fun z => c764 h u194 u216 u238 u260 u282 z)
  let u284 : (A s 284) := Classical.byContradiction (fun z => c796 h u262 z)
  let u173 : (¬ A s 173) := fun z => c228 h u172 z
  let u305 : (¬ A s 305) := fun z => c402 h u304 z
  let u285 : (¬ A s 285) := fun z => c375 h u284 z
  let u286 : (¬ A s 286) := fun z => c376 h u284 z
  let u151 : (A s 151) := Classical.byContradiction (fun z => c775 h z u173 u195)
  let u327 : (A s 327) := Classical.byContradiction (fun z => c781 h u283 u305 z)
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  let u152 : (¬ A s 152) := fun z => c200 h u151 z
  let u328 : (¬ A s 328) := fun z => c432 h u327 z
  let u174 : (A s 174) := Classical.byContradiction (fun z => c791 h u152 z)
  let u306 : (A s 306) := Classical.byContradiction (fun z => c798 h z u328)
  let u350 : (A s 350) := Classical.byContradiction (fun z => c799 h u328 z)
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u307 : (¬ A s 307) := fun z => c404 h u306 z
  let u308 : (¬ A s 308) := fun z => c405 h u306 z
  let u351 : (¬ A s 351) := fun z => c462 h u350 z
  let u352 : (¬ A s 352) := fun z => c463 h u350 z
  let u219 : (A s 219) := Classical.byContradiction (fun z => c809 h u175 u197 z u241)
  let u153 : (A s 153) := Classical.byContradiction (fun z => c807 h u131 z u175 u197)
  let u263 : (A s 263) := Classical.byContradiction (fun z => c812 h u241 z u285 u307)
  let u329 : (A s 329) := Classical.byContradiction (fun z => c814 h u285 u307 z u351)
  let u220 : (¬ A s 220) := fun z => c290 h u219 z
  let u154 : (¬ A s 154) := fun z => c203 h u153 z
  let u264 : (¬ A s 264) := fun z => c348 h u263 z
  let u330 : (¬ A s 330) := fun z => c435 h u329 z
  let u110 : (A s 110) := Classical.byContradiction (fun z => c821 h z u132 u154 u176 u198 u220 u242 u264 u286 u308 u330 u352)
  let u108 : (¬ A s 108) := fun z => c144 h z u110
  let u109 : (¬ A s 109) := fun z => c145 h z u110
  let u86 : (A s 86) := Classical.byContradiction (fun z => c788 h z u108)
  let u85 : (¬ A s 85) := fun z => c113 h z u86
  let u87 : (¬ A s 87) := fun z => c114 h u86 z
  let u107 : (A s 107) := Classical.byContradiction (fun z => c772 h u85 z u129)
  let u65 : (A s 65) := Classical.byContradiction (fun z => c804 h z u87 u109 u131)
  let u106 : (¬ A s 106) := fun z => c141 h z u107
  let u64 : (¬ A s 64) := fun z => c85 h z u65
  let u42 : (A s 42) := Classical.byContradiction (fun z => c786 h z u64)
  let u41 : (¬ A s 41) := fun z => c55 h z u42
  let u63 : (A s 63) := Classical.byContradiction (fun z => c770 h u41 z u85)
  let u61 : (¬ A s 61) := fun z => c82 h z u63
  let u62 : (¬ A s 62) := fun z => c83 h z u63
  let u83 : (A s 83) := Classical.byContradiction (fun z => c742 h u61 z u105)
  let u82 : (¬ A s 82) := fun z => c109 h z u83
  let u84 : (¬ A s 84) := fun z => c110 h u83 z
  let u60 : (A s 60) := Classical.byContradiction (fun z => c725 h z u82)
  let u40 : (A s 40) := Classical.byContradiction (fun z => c757 h z u62 u84 u106 u128 u150)
  let u58 : (¬ A s 58) := fun z => c78 h z u60
  let u39 : (¬ A s 39) := fun z => c52 h z u40
  let u36 : (A s 36) := Classical.byContradiction (fun z => c702 h z u58 u80 u102)
  let u17 : (A s 17) := Classical.byContradiction (fun z => c740 h z u39 u61)
  let u38 : (¬ A s 38) := fun z => c49 h u36 z
  let u16 : (¬ A s 16) := fun z => c22 h z u17
  c723 h u16 u38
theorem c956 : (A s 170) → False :=
  fun x0 =>
  let u168 : (¬ A s 168) := fun z => c223 h z x0
  let u171 : (¬ A s 171) := fun z => c225 h x0 z
  let u236 : (¬ A s 236) := fun z => c939 h z x0
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u149 : (¬ A s 149) := fun z => c950 h z x0
  let u127 : (A s 127) := Classical.byContradiction (fun z => c745 h z u149 u171)
  let u126 : (¬ A s 126) := fun z => c167 h z u127
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u148 : (A s 148) := Classical.byContradiction (fun z => c728 h u126 z)
  let u102 : (¬ A s 102) := fun z => c136 h z u104
  let u146 : (¬ A s 146) := fun z => c194 h z u148
  let u190 : (A s 190) := Classical.byContradiction (fun z => c707 h u146 u168 z u212)
  let u124 : (A s 124) := Classical.byContradiction (fun z => c705 h u102 z u146 u168)
  let u177 : (¬ A s 177) := fun z => c234 h z u190
  let u181 : (¬ A s 181) := fun z => c235 h z u190
  let u111 : (¬ A s 111) := fun z => c147 h z u124
  let u115 : (¬ A s 115) := fun z => c148 h z u124
  let u133 : (A s 133) := Classical.byContradiction (fun z => c953 h z x0)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u134 : (¬ A s 134) := fun z => c178 h u133 z
  let u159 : (A s 159) := Classical.byContradiction (fun z => c583 h u115 u137 z u181)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u155 : (¬ A s 155) := fun z => c204 h z u159
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c530 h u155 u177 z)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u222 : (A s 222) := Classical.byContradiction (fun z => c548 h u200 z)
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u221 : (¬ A s 221) := fun z => c294 h z u222
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u201 : (A s 201) := Classical.byContradiction (fun z => c563 h u157 u179 z u223)
  let u135 : (A s 135) := Classical.byContradiction (fun z => c561 h u113 z u157 u179)
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u136 : (¬ A s 136) := fun z => c181 h u135 z
  let u73 : (A s 73) := Classical.byContradiction (fun z => c954 h z x0)
  let u71 : (¬ A s 71) := fun z => c96 h z u73
  let u93 : (A s 93) := Classical.byContradiction (fun z => c581 h u71 z u115 u137)
  let u89 : (¬ A s 89) := fun z => c117 h z u93
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z u89 u111)
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u46 : (A s 46) := Classical.byContradiction (fun z => c541 h z u68)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c542 h u68 z)
  let u47 : (¬ A s 47) := fun z => c63 h u46 z
  let u48 : (¬ A s 48) := fun z => c64 h u46 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u69 : (A s 69) := Classical.byContradiction (fun z => c558 h u47 z u91 u113)
  let u70 : (¬ A s 70) := fun z => c94 h u69 z
  let u281 : (¬ A s 281) := fun z => c955 h z x0
  let u303 : (A s 303) := Classical.byContradiction (fun z => c751 h u259 u281 z)
  let u302 : (¬ A s 302) := fun z => c399 h z u303
  let u280 : (A s 280) := Classical.byContradiction (fun z => c735 h z u302)
  let u324 : (A s 324) := Classical.byContradiction (fun z => c736 h u302 z)
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u322 : (¬ A s 322) := fun z => c426 h z u324
  let u234 : (A s 234) := Classical.byContradiction (fun z => c710 h u212 z u256 u278)
  let u300 : (A s 300) := Classical.byContradiction (fun z => c712 h u256 u278 z u322)
  let u225 : (¬ A s 225) := fun z => c293 h z u234
  let u287 : (¬ A s 287) := fun z => c379 h z u300
  let u247 : (A s 247) := Classical.byContradiction (fun z => c586 h u181 u203 u225 z)
  let u288 : (A s 288) := Classical.byContradiction (fun z => c948 h z u287)
  let u243 : (¬ A s 243) := fun z => c320 h z u247
  let u289 : (¬ A s 289) := fun z => c382 h u288 z
  let u290 : (¬ A s 290) := fun z => c383 h u288 z
  let u265 : (A s 265) := Classical.byContradiction (fun z => c533 h u221 u243 z)
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u268 : (A s 268) := Classical.byContradiction (fun z => c573 h u48 u70 u92 u114 u136 u158 u180 u202 u224 u246 z u290)
  c355 h u267 u268
theorem c957 : (¬ A s 148) → False :=
  fun x0 =>
  let u170 : (¬ A s 170) := fun z => c956 h z
  c729 h x0 u170
theorem c958 : (¬ A s 192) → False :=
  fun x0 =>
  let u170 : (¬ A s 170) := fun z => c956 h z
  c730 h u170 x0
theorem c959 : (A s 146) → False :=
  fun x0 =>
  let u148 : (A s 148) := Classical.byContradiction (fun z => c957 h z)
  c194 h x0 u148
theorem c960 : (A s 147) → False :=
  fun x0 =>
  let u148 : (A s 148) := Classical.byContradiction (fun z => c957 h z)
  c195 h x0 u148
theorem c961 : (A s 149) → False :=
  fun x0 =>
  let u148 : (A s 148) := Classical.byContradiction (fun z => c957 h z)
  c196 h u148 x0
theorem c962 : (A s 190) → False :=
  fun x0 =>
  let u192 : (A s 192) := Classical.byContradiction (fun z => c958 h z)
  c252 h x0 u192
theorem c963 : (A s 191) → False :=
  fun x0 =>
  let u192 : (A s 192) := Classical.byContradiction (fun z => c958 h z)
  c253 h x0 u192
theorem c964 : (A s 193) → False :=
  fun x0 =>
  let u192 : (A s 192) := Classical.byContradiction (fun z => c958 h z)
  c254 h u192 x0
theorem c965 : (¬ A s 171) → False :=
  fun x0 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  c746 h u149 x0 u193
theorem c966 : (A s 172) → False :=
  fun x0 =>
  let u171 : (A s 171) := Classical.byContradiction (fun z => c965 h z)
  c226 h u171 x0
theorem c967 : (A s 173) → False :=
  fun x0 =>
  let u171 : (A s 171) := Classical.byContradiction (fun z => c965 h z)
  c227 h u171 x0
theorem c968 : (A s 124) → (A s 214) → False :=
  fun x0 x1 =>
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u170 : (¬ A s 170) := fun z => c956 h z
  let u212 : (¬ A s 212) := fun z => c281 h z x1
  let u168 : (A s 168) := Classical.byContradiction (fun z => c861 h u170 z u212)
  let u159 : (¬ A s 159) := fun z => c206 h z u168
  let u155 : (¬ A s 155) := fun z => c205 h z u168
  let u234 : (A s 234) := Classical.byContradiction (fun z => c887 h x1 u193 u190 z)
  let u225 : (¬ A s 225) := fun z => c293 h z u234
  let u221 : (¬ A s 221) := fun z => c292 h z u234
  let u111 : (¬ A s 111) := fun z => c147 h z x0
  let u115 : (¬ A s 115) := fun z => c148 h z x0
  let u133 : (A s 133) := Classical.byContradiction (fun z => c528 h u111 z u155)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u134 : (¬ A s 134) := fun z => c178 h u133 z
  let u181 : (A s 181) := Classical.byContradiction (fun z => c583 h u115 u137 u159 z)
  let u93 : (A s 93) := Classical.byContradiction (fun z => c582 h z u115 u137 u159)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u177 : (¬ A s 177) := fun z => c233 h z u181
  let u183 : (¬ A s 183) := fun z => c241 h u181 z
  let u89 : (¬ A s 89) := fun z => c117 h z u93
  let u95 : (¬ A s 95) := fun z => c125 h u93 z
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c531 h u177 z u221)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z u183)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c608 h u183 z)
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z u89 u111)
  let u73 : (A s 73) := Classical.byContradiction (fun z => c603 h z u95)
  let u117 : (A s 117) := Classical.byContradiction (fun z => c604 h u95 z)
  let u203 : (¬ A s 203) := fun z => c262 h u199 z
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u74 : (¬ A s 74) := fun z => c98 h u73 z
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u222 : (A s 222) := Classical.byContradiction (fun z => c548 h u200 z)
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u46 : (A s 46) := Classical.byContradiction (fun z => c541 h z u68)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c542 h u68 z)
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z u162)
  let u96 : (A s 96) := Classical.byContradiction (fun z => c620 h u74 z u118)
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u180 : (¬ A s 180) := fun z => c238 h u178 z
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u185 : (¬ A s 185) := fun z => c244 h u184 z
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u47 : (¬ A s 47) := fun z => c63 h u46 z
  let u48 : (¬ A s 48) := fun z => c64 h u46 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u97 : (¬ A s 97) := fun z => c128 h u96 z
  let u98 : (¬ A s 98) := fun z => c129 h u96 z
  let u201 : (A s 201) := Classical.byContradiction (fun z => c563 h u157 u179 z u223)
  let u135 : (A s 135) := Classical.byContradiction (fun z => c561 h u113 z u157 u179)
  let u69 : (A s 69) := Classical.byContradiction (fun z => c558 h u47 z u91 u113)
  let u164 : (A s 164) := Classical.byContradiction (fun z => c652 h u142 z u186)
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u136 : (¬ A s 136) := fun z => c181 h u135 z
  let u70 : (¬ A s 70) := fun z => c94 h u69 z
  let u163 : (¬ A s 163) := fun z => c217 h z u164
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u207 : (A s 207) := Classical.byContradiction (fun z => c637 h u97 u119 u141 u163 u185 z)
  let u208 : (¬ A s 208) := fun z => c275 h u207 z
  let u230 : (A s 230) := Classical.byContradiction (fun z => c654 h u186 u208 z)
  let u228 : (¬ A s 228) := fun z => c303 h z u230
  let u250 : (A s 250) := Classical.byContradiction (fun z => c626 h u206 u228 z)
  let u249 : (¬ A s 249) := fun z => c330 h z u250
  let u271 : (A s 271) := Classical.byContradiction (fun z => c611 h u249 z)
  let u269 : (¬ A s 269) := fun z => c357 h z u271
  let u247 : (A s 247) := Classical.byContradiction (fun z => c587 h u203 u225 z u269)
  let u243 : (¬ A s 243) := fun z => c320 h z u247
  let u265 : (A s 265) := Classical.byContradiction (fun z => c533 h u221 u243 z)
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u288 : (A s 288) := Classical.byContradiction (fun z => c551 h u266 z)
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u289 : (¬ A s 289) := fun z => c382 h u288 z
  let u290 : (¬ A s 290) := fun z => c383 h u288 z
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u268 : (A s 268) := Classical.byContradiction (fun z => c573 h u48 u70 u92 u114 u136 u158 u180 u202 u224 u246 z u290)
  c355 h u267 u268
theorem c970 : (A s 96) → (A s 120) → (¬ A s 163) → (A s 140) → (¬ A s 93) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u121 : (¬ A s 121) := fun z => c160 h x1 z
  let u99 : (A s 99) := Classical.byContradiction (fun z => c666 h z u121)
  let u98 : (¬ A s 98) := fun z => c131 h z u99
  let u119 : (¬ A s 119) := fun z => c159 h z x1
  let u139 : (¬ A s 139) := fun z => c185 h z x3
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u115 : (¬ A s 115) := fun z => c154 h z u117
  let u141 : (¬ A s 141) := fun z => c186 h x3 z
  let u95 : (¬ A s 95) := fun z => c127 h z x0
  let u97 : (¬ A s 97) := fun z => c128 h x0 z
  let u73 : (A s 73) := Classical.byContradiction (fun z => c603 h z u95)
  let u71 : (¬ A s 71) := fun z => c96 h z u73
  let u74 : (¬ A s 74) := fun z => c98 h u73 z
  let u49 : (A s 49) := Classical.byContradiction (fun z => c580 h z u71 x4 u115)
  let u51 : (¬ A s 51) := fun z => c67 h u49 z
  let u29 : (A s 29) := Classical.byContradiction (fun z => c601 h z u51)
  let u30 : (¬ A s 30) := fun z => c40 h u29 z
  let u52 : (A s 52) := Classical.byContradiction (fun z => c618 h u30 z u74)
  let u53 : (¬ A s 53) := fun z => c70 h u52 z
  let u54 : (¬ A s 54) := fun z => c71 h u52 z
  let u75 : (A s 75) := Classical.byContradiction (fun z => c635 h u53 z u97 u119 u141 x2)
  let u76 : (A s 76) := Classical.byContradiction (fun z => c648 h u54 z u98)
  c101 h u75 u76
theorem c971 : (¬ A s 46) → (¬ A s 114) → (¬ A s 136) → (¬ A s 92) → (¬ A s 91) → (¬ A s 246) → (¬ A s 180) → (¬ A s 268) → (¬ A s 224) → (¬ A s 202) → (¬ A s 158) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u24 : (A s 24) := Classical.byContradiction (fun z => c540 h z x0)
  let u68 : (A s 68) := Classical.byContradiction (fun z => c541 h x0 z)
  let u25 : (¬ A s 25) := fun z => c34 h u24 z
  let u26 : (¬ A s 26) := fun z => c35 h u24 z
  let u69 : (¬ A s 69) := fun z => c92 h u68 z
  let u70 : (¬ A s 70) := fun z => c93 h u68 z
  let u47 : (A s 47) := Classical.byContradiction (fun z => c557 h u25 z u69 x4)
  let u48 : (A s 48) := Classical.byContradiction (fun z => c572 h u26 z u70 x3 x1 x2 x10 x6 x9 x8 x5 x7)
  c65 h u47 u48
theorem c972 : (¬ A s 324) → (A s 217) → False :=
  fun x0 x1 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u215 : (¬ A s 215) := fun z => c285 h z x1
  let u237 : (A s 237) := Classical.byContradiction (fun z => c748 h u193 u215 z)
  let u236 : (¬ A s 236) := fun z => c312 h z u237
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u216 : (¬ A s 216) := fun z => c286 h z x1
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z x0)
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h x0 z)
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u347 : (¬ A s 347) := fun z => c457 h u346 z
  let u281 : (A s 281) := Classical.byContradiction (fun z => c751 h u259 z u303)
  let u325 : (A s 325) := Classical.byContradiction (fun z => c753 h u303 z u347)
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u326 : (¬ A s 326) := fun z => c429 h u325 z
  let u327 : (¬ A s 327) := fun z => c430 h u325 z
  let u261 : (A s 261) := Classical.byContradiction (fun z => c779 h u239 z u283)
  let u305 : (A s 305) := Classical.byContradiction (fun z => c781 h u283 z u327)
  let u260 : (¬ A s 260) := fun z => c344 h z u261
  let u304 : (¬ A s 304) := fun z => c402 h z u305
  c765 h u216 u238 u260 u282 u304 u326
theorem c973 : (A s 302) → (¬ A s 323) → (¬ A s 322) → (¬ A s 125) → (¬ A s 81) → (¬ A s 103) → (¬ A s 169) → (¬ A s 235) → (¬ A s 257) → (¬ A s 256) → (¬ A s 213) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let u191 : (¬ A s 191) := fun z => c963 h z
  let u147 : (¬ A s 147) := fun z => c960 h z
  let u300 : (¬ A s 300) := fun z => c397 h z x0
  let u301 : (¬ A s 301) := fun z => c398 h z x0
  let u278 : (A s 278) := Classical.byContradiction (fun z => c712 h x9 z u300 x2)
  let u279 : (A s 279) := Classical.byContradiction (fun z => c719 h x4 x5 x3 u147 x6 u191 x10 x7 x8 z u301 x1)
  c367 h u278 u279
theorem c974 : (¬ A s 323) → (¬ A s 213) → (¬ A s 322) → (¬ A s 125) → (¬ A s 81) → (¬ A s 103) → (¬ A s 169) → (¬ A s 235) → (¬ A s 257) → (¬ A s 256) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let u147 : (¬ A s 147) := fun z => c960 h z
  let u191 : (¬ A s 191) := fun z => c963 h z
  let u302 : (¬ A s 302) := fun z => c973 h z x0 x2 x3 x4 x5 x6 x7 x8 x9 x1
  let u280 : (A s 280) := Classical.byContradiction (fun z => c735 h z u302)
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u279 : (¬ A s 279) := fun z => c369 h z u280
  let u300 : (A s 300) := Classical.byContradiction (fun z => c712 h x9 u278 z x2)
  let u301 : (A s 301) := Classical.byContradiction (fun z => c719 h x4 x5 x3 u147 x6 u191 x1 x7 x8 u279 z x0)
  c396 h u300 u301
theorem c975 : (A s 217) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u170 : (¬ A s 170) := fun z => c956 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u215 : (¬ A s 215) := fun z => c285 h z x0
  let u237 : (A s 237) := Classical.byContradiction (fun z => c748 h u193 u215 z)
  let u236 : (¬ A s 236) := fun z => c312 h z u237
  let u214 : (A s 214) := Classical.byContradiction (fun z => c732 h z u236)
  let u258 : (A s 258) := Classical.byContradiction (fun z => c733 h u236 z)
  let u212 : (¬ A s 212) := fun z => c281 h z u214
  let u213 : (¬ A s 213) := fun z => c282 h z u214
  let u234 : (A s 234) := Classical.byContradiction (fun z => c887 h u214 u193 u190 z)
  let u256 : (¬ A s 256) := fun z => c339 h z u258
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u168 : (A s 168) := Classical.byContradiction (fun z => c861 h u170 z u212)
  let u235 : (¬ A s 235) := fun z => c309 h u234 z
  let u169 : (¬ A s 169) := fun z => c222 h u168 z
  let u124 : (¬ A s 124) := fun z => c968 h z u214
  let u102 : (A s 102) := Classical.byContradiction (fun z => c704 h x1 z u124 u146)
  let u103 : (¬ A s 103) := fun z => c135 h u102 z
  let u104 : (¬ A s 104) := fun z => c136 h u102 z
  let u82 : (A s 82) := Classical.byContradiction (fun z => c726 h z u104)
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u125 : (¬ A s 125) := fun z => c166 h z u126
  let u324 : (A s 324) := Classical.byContradiction (fun z => c972 h z x0)
  let u322 : (¬ A s 322) := fun z => c426 h z u324
  let u323 : (¬ A s 323) := fun z => c427 h z u324
  c974 h u323 u213 u322 u125 u81 u103 u169 u235 u257 u256
theorem c976 : (¬ A s 82) → (¬ A s 194) → False :=
  fun x0 x1 =>
  let u149 : (¬ A s 149) := fun z => c961 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u60 : (A s 60) := Classical.byContradiction (fun z => c725 h z x0)
  let u104 : (A s 104) := Classical.byContradiction (fun z => c726 h x0 z)
  let u61 : (¬ A s 61) := fun z => c80 h u60 z
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u83 : (A s 83) := Classical.byContradiction (fun z => c742 h u61 z u105)
  let u127 : (A s 127) := Classical.byContradiction (fun z => c744 h u105 z u149)
  let u84 : (¬ A s 84) := fun z => c110 h u83 z
  let u85 : (¬ A s 85) := fun z => c111 h u83 z
  let u128 : (¬ A s 128) := fun z => c168 h u127 z
  let u129 : (¬ A s 129) := fun z => c169 h u127 z
  let u107 : (A s 107) := Classical.byContradiction (fun z => c772 h u85 z u129)
  let u151 : (A s 151) := Classical.byContradiction (fun z => c774 h u129 z u173)
  let u106 : (¬ A s 106) := fun z => c141 h z u107
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  c759 h u84 u106 u128 u150 u172 x1
theorem c977 : (A s 103) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u102 : (¬ A s 102) := fun z => c135 h z x0
  let u104 : (¬ A s 104) := fun z => c137 h x0 z
  let u124 : (A s 124) := Classical.byContradiction (fun z => c704 h x1 u102 z u146)
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  c165 h u124 u126
theorem c978 : (¬ A s 103) → (¬ A s 125) → (¬ A s 322) → (¬ A s 213) → (¬ A s 256) → (¬ A s 81) → (¬ A s 169) → (¬ A s 235) → (¬ A s 257) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u191 : (¬ A s 191) := fun z => c963 h z
  let u147 : (¬ A s 147) := fun z => c960 h z
  let u323 : (A s 323) := Classical.byContradiction (fun z => c974 h z x3 x2 x1 x5 x0 x6 x7 x8 x4)
  let u324 : (¬ A s 324) := fun z => c427 h u323 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h u324 z)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u301 : (¬ A s 301) := fun z => c398 h z u302
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u344 : (¬ A s 344) := fun z => c455 h z u346
  let u347 : (¬ A s 347) := fun z => c457 h u346 z
  let u278 : (A s 278) := Classical.byContradiction (fun z => c712 h x4 z u300 x2)
  let u366 : (A s 366) := Classical.byContradiction (fun z => c714 h u300 x2 u344 z)
  let u325 : (A s 325) := Classical.byContradiction (fun z => c753 h u303 z u347)
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u279 : (¬ A s 279) := fun z => c367 h u278 z
  let u280 : (¬ A s 280) := fun z => c368 h u278 z
  let u59 : (A s 59) := Classical.byContradiction (fun z => c874 h u278 x5 z x0 u301 x3 u147 x6 x1 x7 u191)
  let u368 : (¬ A s 368) := fun z => c484 h u366 z
  let u326 : (¬ A s 326) := fun z => c429 h u325 z
  let u327 : (¬ A s 327) := fun z => c430 h u325 z
  let u258 : (A s 258) := Classical.byContradiction (fun z => c734 h z u280)
  let u60 : (¬ A s 60) := fun z => c79 h u59 z
  let u390 : (A s 390) := Classical.byContradiction (fun z => c739 h u368 z)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u102 : (A s 102) := Classical.byContradiction (fun z => c867 h u60 x8 u279 x7 x1 u147 x0 z u191 x6 x3)
  let u391 : (¬ A s 391) := fun z => c515 h u390 z
  let u281 : (A s 281) := Classical.byContradiction (fun z => c751 h u259 z u303)
  let u89 : (¬ A s 89) := fun z => c118 h z u102
  let u93 : (¬ A s 93) := fun z => c119 h z u102
  let u104 : (¬ A s 104) := fun z => c136 h u102 z
  let u369 : (A s 369) := Classical.byContradiction (fun z => c755 h u347 z u391)
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  let u370 : (¬ A s 370) := fun z => c487 h u369 z
  let u371 : (¬ A s 371) := fun z => c488 h u369 z
  let u305 : (A s 305) := Classical.byContradiction (fun z => c781 h u283 z u327)
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u349 : (A s 349) := Classical.byContradiction (fun z => c783 h u327 z u371)
  let u304 : (¬ A s 304) := fun z => c402 h z u305
  let u168 : (A s 168) := Classical.byContradiction (fun z => c706 h u124 u146 z u190)
  let u348 : (¬ A s 348) := fun z => c460 h z u349
  let u155 : (¬ A s 155) := fun z => c205 h z u168
  let u159 : (¬ A s 159) := fun z => c206 h z u168
  let u260 : (A s 260) := Classical.byContradiction (fun z => c767 h z u282 u304 u326 u348 u370)
  let u261 : (¬ A s 261) := fun z => c344 h u260 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c779 h z u261 u283)
  let u237 : (¬ A s 237) := fun z => c314 h z u239
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u214 : (¬ A s 214) := fun z => c283 h z u215
  let u236 : (A s 236) := Classical.byContradiction (fun z => c732 h u214 z)
  let u234 : (¬ A s 234) := fun z => c310 h z u236
  let u212 : (A s 212) := Classical.byContradiction (fun z => c709 h u190 z u234 x4)
  let u199 : (¬ A s 199) := fun z => c263 h z u212
  let u203 : (¬ A s 203) := fun z => c264 h z u212
  let u177 : (A s 177) := Classical.byContradiction (fun z => c530 h u155 z u199)
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u178 : (¬ A s 178) := fun z => c236 h u177 z
  let u225 : (A s 225) := Classical.byContradiction (fun z => c585 h u159 u181 u203 z)
  let u137 : (A s 137) := Classical.byContradiction (fun z => c584 h z u159 u181 u203)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u221 : (¬ A s 221) := fun z => c291 h z u225
  let u227 : (¬ A s 227) := fun z => c299 h u225 z
  let u133 : (¬ A s 133) := fun z => c175 h z u137
  let u139 : (¬ A s 139) := fun z => c183 h u137 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u243 : (A s 243) := Classical.byContradiction (fun z => c533 h u221 z u265)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c609 h z u227)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c610 h u227 z)
  let u111 : (A s 111) := Classical.byContradiction (fun z => c527 h u89 z u133)
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c606 h u139 z)
  let u244 : (¬ A s 244) := fun z => c323 h u243 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u115 : (¬ A s 115) := fun z => c146 h u111 z
  let u112 : (¬ A s 112) := fun z => c149 h u111 z
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u222 : (A s 222) := Classical.byContradiction (fun z => c549 h z u244)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c550 h u244 z)
  let u228 : (A s 228) := Classical.byContradiction (fun z => c626 h u206 z u250)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c543 h z u112)
  let u134 : (A s 134) := Classical.byContradiction (fun z => c544 h u112 z)
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z u162)
  let u184 : (A s 184) := Classical.byContradiction (fun z => c624 h u162 z u206)
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u229 : (¬ A s 229) := fun z => c302 h u228 z
  let u230 : (¬ A s 230) := fun z => c303 h u228 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u136 : (¬ A s 136) := fun z => c180 h u134 z
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u185 : (¬ A s 185) := fun z => c244 h u184 z
  let u186 : (¬ A s 186) := fun z => c245 h u184 z
  let u180 : (¬ A s 180) := fun z => c945 h z u223
  let u245 : (A s 245) := Classical.byContradiction (fun z => c565 h u201 u223 z u267)
  let u113 : (A s 113) := Classical.byContradiction (fun z => c560 h u91 z u135 u157)
  let u208 : (A s 208) := Classical.byContradiction (fun z => c654 h u186 z u230)
  let u164 : (A s 164) := Classical.byContradiction (fun z => c652 h u142 z u186)
  let u246 : (¬ A s 246) := fun z => c326 h u245 z
  let u114 : (¬ A s 114) := fun z => c152 h u113 z
  let u207 : (¬ A s 207) := fun z => c275 h z u208
  let u163 : (¬ A s 163) := fun z => c217 h z u164
  let u46 : (A s 46) := Classical.byContradiction (fun z => c971 h z u114 u136 u92 u91 u246 u180 u268 u224 u202 u158)
  let u119 : (A s 119) := Classical.byContradiction (fun z => c638 h z u141 u163 u185 u207 u229)
  let u45 : (¬ A s 45) := fun z => c62 h z u46
  let u120 : (¬ A s 120) := fun z => c159 h u119 z
  let u67 : (A s 67) := Classical.byContradiction (fun z => c525 h u45 z u89)
  let u98 : (A s 98) := Classical.byContradiction (fun z => c650 h z u120 u142)
  let u71 : (¬ A s 71) := fun z => c88 h u67 z
  let u96 : (¬ A s 96) := fun z => c129 h z u98
  let u49 : (A s 49) := Classical.byContradiction (fun z => c580 h z u71 u93 u115)
  let u74 : (A s 74) := Classical.byContradiction (fun z => c620 h z u96 u118)
  let u51 : (¬ A s 51) := fun z => c67 h u49 z
  let u73 : (¬ A s 73) := fun z => c98 h z u74
  c602 h u51 u73
theorem c979 : (A s 125) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u124 : (¬ A s 124) := fun z => c164 h z x0
  let u126 : (¬ A s 126) := fun z => c166 h x0 z
  let u102 : (A s 102) := Classical.byContradiction (fun z => c704 h x1 z u124 u146)
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  c136 h u102 u104
theorem c980 : (¬ A s 258) → (¬ A s 256) → (¬ A s 217) → False :=
  fun x0 x1 x2 =>
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z x2)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u236 : (A s 236) := Classical.byContradiction (fun z => c733 h z x0)
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h x0 z)
  let u234 : (¬ A s 234) := fun z => c310 h z u236
  let u237 : (¬ A s 237) := fun z => c312 h u236 z
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u281 : (¬ A s 281) := fun z => c370 h u280 z
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u300 : (A s 300) := Classical.byContradiction (fun z => c711 h u234 x1 u278 z)
  let u259 : (A s 259) := Classical.byContradiction (fun z => c750 h u237 z u281)
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u302 : (¬ A s 302) := fun z => c397 h u300 z
  let u260 : (¬ A s 260) := fun z => c342 h u259 z
  let u261 : (¬ A s 261) := fun z => c343 h u259 z
  let u324 : (A s 324) := Classical.byContradiction (fun z => c736 h u302 z)
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h x2 z u261)
  let u325 : (¬ A s 325) := fun z => c428 h u324 z
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u303 : (A s 303) := Classical.byContradiction (fun z => c752 h u281 z u325)
  let u282 : (A s 282) := Classical.byContradiction (fun z => c763 h u172 u194 u216 u238 u260 z)
  let u305 : (¬ A s 305) := fun z => c401 h u303 z
  let u283 : (¬ A s 283) := fun z => c373 h u282 z
  c780 h u261 u283 u305
theorem c981 : (A s 235) → False :=
  fun x0 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u234 : (¬ A s 234) := fun z => c309 h z x0
  let u236 : (¬ A s 236) := fun z => c311 h x0 z
  let u214 : (¬ A s 214) := fun z => c887 h z u193 u190 u234
  c732 h u214 u236
theorem c982 : (¬ A s 234) → (¬ A s 325) → (¬ A s 256) → (¬ A s 322) → (¬ A s 80) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u235 : (¬ A s 235) := fun z => c981 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u217 : (¬ A s 217) := fun z => c975 h z x4
  let u258 : (A s 258) := Classical.byContradiction (fun z => c980 h z x2 u217)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u125 : (¬ A s 125) := fun z => c979 h z x4
  let u103 : (¬ A s 103) := fun z => c977 h z x4
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u82 : (A s 82) := Classical.byContradiction (fun z => c976 h z u194)
  let u83 : (¬ A s 83) := fun z => c109 h u82 z
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u196 : (¬ A s 196) := fun z => c258 h u195 z
  let u218 : (A s 218) := Classical.byContradiction (fun z => c793 h u196 z)
  let u220 : (¬ A s 220) := fun z => c289 h u218 z
  let u219 : (¬ A s 219) := fun z => c288 h u218 z
  let u174 : (A s 174) := Classical.byContradiction (fun z => c792 h z u196)
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u212 : (A s 212) := Classical.byContradiction (fun z => c709 h u190 z x0 x2)
  let u214 : (¬ A s 214) := fun z => c887 h z u193 u190 x0
  let u213 : (¬ A s 213) := fun z => c280 h u212 z
  let u236 : (A s 236) := Classical.byContradiction (fun z => c732 h u214 z)
  let u169 : (A s 169) := Classical.byContradiction (fun z => c978 h u103 u125 x3 u213 x2 u81 z u235 u257)
  let u237 : (¬ A s 237) := fun z => c312 h u236 z
  let u168 : (¬ A s 168) := fun z => c222 h z u169
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u281 : (A s 281) := Classical.byContradiction (fun z => c750 h u237 u259 z)
  let u124 : (A s 124) := Classical.byContradiction (fun z => c706 h z u146 u168 u190)
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u280 : (¬ A s 280) := fun z => c370 h z u281
  let u126 : (¬ A s 126) := fun z => c165 h u124 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c735 h u280 z)
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u347 : (A s 347) := Classical.byContradiction (fun z => c753 h u303 x1 z)
  let u127 : (A s 127) := Classical.byContradiction (fun z => c744 h u105 z u149)
  let u61 : (A s 61) := Classical.byContradiction (fun z => c742 h z u83 u105)
  let u349 : (¬ A s 349) := fun z => c459 h u347 z
  let u128 : (¬ A s 128) := fun z => c168 h u127 z
  let u129 : (¬ A s 129) := fun z => c169 h u127 z
  let u63 : (¬ A s 63) := fun z => c82 h u61 z
  let u151 : (A s 151) := Classical.byContradiction (fun z => c774 h u129 z u173)
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  let u152 : (¬ A s 152) := fun z => c200 h u151 z
  let u238 : (A s 238) := Classical.byContradiction (fun z => c761 h u128 u150 u172 u194 u216 z)
  let u106 : (A s 106) := Classical.byContradiction (fun z => c760 h z u128 u150 u172 u194 u216)
  let u130 : (A s 130) := Classical.byContradiction (fun z => c790 h z u152)
  let u239 : (¬ A s 239) := fun z => c315 h u238 z
  let u107 : (¬ A s 107) := fun z => c141 h u106 z
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u132 : (¬ A s 132) := fun z => c173 h u130 z
  let u261 : (A s 261) := Classical.byContradiction (fun z => c778 h u217 u239 z)
  let u85 : (A s 85) := Classical.byContradiction (fun z => c771 h u63 z u107)
  let u262 : (¬ A s 262) := fun z => c345 h u261 z
  let u86 : (¬ A s 86) := fun z => c113 h u85 z
  let u240 : (A s 240) := Classical.byContradiction (fun z => c795 h z u262)
  let u284 : (A s 284) := Classical.byContradiction (fun z => c796 h u262 z)
  let u64 : (A s 64) := Classical.byContradiction (fun z => c787 h z u86)
  let u108 : (A s 108) := Classical.byContradiction (fun z => c788 h u86 z)
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u285 : (¬ A s 285) := fun z => c375 h u284 z
  let u286 : (¬ A s 286) := fun z => c376 h u284 z
  let u65 : (¬ A s 65) := fun z => c85 h u64 z
  let u66 : (¬ A s 66) := fun z => c86 h u64 z
  let u109 : (¬ A s 109) := fun z => c143 h u108 z
  let u110 : (¬ A s 110) := fun z => c144 h u108 z
  let u197 : (A s 197) := Classical.byContradiction (fun z => c809 h u175 z u219 u241)
  let u263 : (A s 263) := Classical.byContradiction (fun z => c811 h u219 u241 z u285)
  let u153 : (A s 153) := Classical.byContradiction (fun z => c806 h u109 u131 z u175)
  let u87 : (A s 87) := Classical.byContradiction (fun z => c804 h u65 z u109 u131)
  let u198 : (¬ A s 198) := fun z => c261 h u197 z
  let u264 : (¬ A s 264) := fun z => c348 h u263 z
  let u154 : (¬ A s 154) := fun z => c203 h u153 z
  let u88 : (¬ A s 88) := fun z => c116 h u87 z
  let u308 : (A s 308) := Classical.byContradiction (fun z => c819 h u66 u88 u110 u132 u154 u176 u198 u220 u242 u264 u286 z)
  let u306 : (¬ A s 306) := fun z => c405 h z u308
  let u307 : (¬ A s 307) := fun z => c406 h z u308
  let u328 : (A s 328) := Classical.byContradiction (fun z => c798 h u306 z)
  let u327 : (¬ A s 327) := fun z => c432 h z u328
  let u329 : (¬ A s 329) := fun z => c433 h u328 z
  let u371 : (A s 371) := Classical.byContradiction (fun z => c783 h u327 u349 z)
  let u351 : (A s 351) := Classical.byContradiction (fun z => c814 h u285 u307 u329 z)
  let u372 : (¬ A s 372) := fun z => c490 h u371 z
  let u350 : (¬ A s 350) := fun z => c462 h z u351
  c800 h u350 u372
theorem c983 : (A s 214) → (¬ A s 256) → (¬ A s 322) → (¬ A s 80) → False :=
  fun x0 x1 x2 x3 =>
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u170 : (¬ A s 170) := fun z => c956 h z
  let u235 : (¬ A s 235) := fun z => c981 h z
  let u217 : (¬ A s 217) := fun z => c975 h z x3
  let u258 : (A s 258) := Classical.byContradiction (fun z => c980 h z x1 u217)
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u125 : (¬ A s 125) := fun z => c979 h z x3
  let u103 : (¬ A s 103) := fun z => c977 h z x3
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u82 : (A s 82) := Classical.byContradiction (fun z => c976 h z u194)
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u212 : (¬ A s 212) := fun z => c281 h z x0
  let u213 : (¬ A s 213) := fun z => c282 h z x0
  let u168 : (A s 168) := Classical.byContradiction (fun z => c861 h u170 z u212)
  let u169 : (A s 169) := Classical.byContradiction (fun z => c978 h u103 u125 x2 u213 x1 u81 z u235 u257)
  c222 h u168 u169
theorem c984 : (¬ A s 256) → (¬ A s 322) → (¬ A s 80) → False :=
  fun x0 x1 x2 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u235 : (¬ A s 235) := fun z => c981 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u125 : (¬ A s 125) := fun z => c979 h z x2
  let u103 : (¬ A s 103) := fun z => c977 h z x2
  let u217 : (¬ A s 217) := fun z => c975 h z x2
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u82 : (A s 82) := Classical.byContradiction (fun z => c976 h z u194)
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u258 : (A s 258) := Classical.byContradiction (fun z => c980 h z x0 u217)
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u214 : (¬ A s 214) := fun z => c983 h z x0 x1 x2
  let u236 : (A s 236) := Classical.byContradiction (fun z => c732 h u214 z)
  let u234 : (¬ A s 234) := fun z => c310 h z u236
  let u237 : (¬ A s 237) := fun z => c312 h u236 z
  let u212 : (A s 212) := Classical.byContradiction (fun z => c709 h u190 z u234 x0)
  let u325 : (A s 325) := Classical.byContradiction (fun z => c982 h u234 z x0 x1 x2)
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u281 : (A s 281) := Classical.byContradiction (fun z => c750 h u237 u259 z)
  let u213 : (¬ A s 213) := fun z => c280 h u212 z
  let u324 : (¬ A s 324) := fun z => c428 h z u325
  let u326 : (¬ A s 326) := fun z => c429 h u325 z
  let u327 : (¬ A s 327) := fun z => c430 h u325 z
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u169 : (A s 169) := Classical.byContradiction (fun z => c978 h u103 u125 x1 u213 x0 u81 z u235 u257)
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h u324 z)
  let u305 : (A s 305) := Classical.byContradiction (fun z => c781 h u283 z u327)
  let u168 : (¬ A s 168) := fun z => c222 h z u169
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u344 : (¬ A s 344) := fun z => c455 h z u346
  let u347 : (¬ A s 347) := fun z => c457 h u346 z
  let u304 : (¬ A s 304) := fun z => c402 h z u305
  let u124 : (A s 124) := Classical.byContradiction (fun z => c706 h z u146 u168 u190)
  let u366 : (A s 366) := Classical.byContradiction (fun z => c714 h u300 x1 u344 z)
  let u126 : (¬ A s 126) := fun z => c165 h u124 z
  let u368 : (¬ A s 368) := fun z => c484 h u366 z
  let u104 : (A s 104) := Classical.byContradiction (fun z => c727 h z u126)
  let u390 : (A s 390) := Classical.byContradiction (fun z => c739 h u368 z)
  let u105 : (¬ A s 105) := fun z => c138 h u104 z
  let u391 : (¬ A s 391) := fun z => c515 h u390 z
  let u127 : (A s 127) := Classical.byContradiction (fun z => c744 h u105 z u149)
  let u369 : (A s 369) := Classical.byContradiction (fun z => c755 h u347 z u391)
  let u128 : (¬ A s 128) := fun z => c168 h u127 z
  let u129 : (¬ A s 129) := fun z => c169 h u127 z
  let u370 : (¬ A s 370) := fun z => c487 h u369 z
  let u371 : (¬ A s 371) := fun z => c488 h u369 z
  let u151 : (A s 151) := Classical.byContradiction (fun z => c774 h u129 z u173)
  let u349 : (A s 349) := Classical.byContradiction (fun z => c783 h u327 z u371)
  let u150 : (¬ A s 150) := fun z => c199 h z u151
  let u348 : (¬ A s 348) := fun z => c460 h z u349
  let u238 : (A s 238) := Classical.byContradiction (fun z => c761 h u128 u150 u172 u194 u216 z)
  let u260 : (A s 260) := Classical.byContradiction (fun z => c767 h z u282 u304 u326 u348 u370)
  let u239 : (¬ A s 239) := fun z => c315 h u238 z
  let u261 : (¬ A s 261) := fun z => c344 h u260 z
  c778 h u217 u239 u261
theorem c985 : (¬ A s 322) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u217 : (¬ A s 217) := fun z => c975 h z x1
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u256 : (A s 256) := Classical.byContradiction (fun z => c984 h z x0 x1)
  let u258 : (¬ A s 258) := fun z => c339 h u256 z
  let u236 : (A s 236) := Classical.byContradiction (fun z => c733 h z u258)
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h u258 z)
  let u237 : (¬ A s 237) := fun z => c312 h u236 z
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u281 : (¬ A s 281) := fun z => c370 h u280 z
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u259 : (A s 259) := Classical.byContradiction (fun z => c750 h u237 z u281)
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u260 : (¬ A s 260) := fun z => c342 h u259 z
  let u261 : (¬ A s 261) := fun z => c343 h u259 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h u217 z u261)
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u282 : (A s 282) := Classical.byContradiction (fun z => c763 h u172 u194 u216 u238 u260 z)
  let u283 : (¬ A s 283) := fun z => c373 h u282 z
  let u305 : (A s 305) := Classical.byContradiction (fun z => c780 h u261 u283 z)
  let u303 : (¬ A s 303) := fun z => c401 h z u305
  let u325 : (A s 325) := Classical.byContradiction (fun z => c752 h u281 u303 z)
  let u324 : (¬ A s 324) := fun z => c428 h z u325
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h u324 z)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u344 : (¬ A s 344) := fun z => c455 h z u346
  c713 h u278 u300 x0 u344
theorem c987 : (A s 136) → (¬ A s 89) → False :=
  fun x0 x1 =>
  let u134 : (¬ A s 134) := fun z => c180 h z x0
  let u135 : (¬ A s 135) := fun z => c181 h z x0
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u111 : (¬ A s 111) := fun z => c149 h z u112
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z x1 u111)
  let u91 : (A s 91) := Classical.byContradiction (fun z => c560 h z u113 u135 u157)
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u90 : (¬ A s 90) := fun z => c121 h z u91
  c542 h u68 u90
theorem c988 : (A s 222) → (¬ A s 70) → (¬ A s 92) → (¬ A s 48) → (¬ A s 158) → (¬ A s 114) → (¬ A s 180) → (¬ A s 136) → (¬ A s 243) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u221 : (¬ A s 221) := fun z => c294 h z x0
  let u223 : (¬ A s 223) := fun z => c295 h x0 z
  let u224 : (¬ A s 224) := fun z => c296 h x0 z
  let u199 : (A s 199) := Classical.byContradiction (fun z => c532 h z u221 x8)
  let u265 : (A s 265) := Classical.byContradiction (fun z => c533 h u221 x8 z)
  let u200 : (¬ A s 200) := fun z => c265 h u199 z
  let u266 : (¬ A s 266) := fun z => c352 h u265 z
  let u178 : (A s 178) := Classical.byContradiction (fun z => c547 h z u200)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c550 h z u266)
  let u288 : (A s 288) := Classical.byContradiction (fun z => c551 h u266 z)
  let u179 : (¬ A s 179) := fun z => c237 h u178 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u289 : (¬ A s 289) := fun z => c382 h u288 z
  let u290 : (¬ A s 290) := fun z => c383 h u288 z
  let u201 : (A s 201) := Classical.byContradiction (fun z => c564 h u179 z u223 u245)
  let u267 : (A s 267) := Classical.byContradiction (fun z => c566 h u223 u245 z u289)
  let u202 : (¬ A s 202) := fun z => c268 h u201 z
  let u268 : (¬ A s 268) := fun z => c355 h u267 z
  c573 h x3 x1 x2 x5 x7 x4 x6 u202 u224 u246 u268 u290
theorem c989 : (¬ A s 134) → (¬ A s 180) → (¬ A s 159) → (¬ A s 155) → (¬ A s 93) → (¬ A s 89) → (¬ A s 247) → (¬ A s 243) → (¬ A s 313) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let u136 : (¬ A s 136) := fun z => c987 h z x5
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z x0)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h x0 z)
  let u111 : (¬ A s 111) := fun z => c149 h z u112
  let u113 : (¬ A s 113) := fun z => c150 h u112 z
  let u114 : (¬ A s 114) := fun z => c151 h u112 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z x5 u111)
  let u133 : (A s 133) := Classical.byContradiction (fun z => c527 h x5 u111 z)
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u46 : (A s 46) := Classical.byContradiction (fun z => c541 h z u68)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c542 h u68 z)
  let u115 : (A s 115) := Classical.byContradiction (fun z => c582 h x4 z u137 x2)
  let u47 : (¬ A s 47) := fun z => c63 h u46 z
  let u48 : (¬ A s 48) := fun z => c64 h u46 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u117 : (¬ A s 117) := fun z => c154 h u115 z
  let u69 : (A s 69) := Classical.byContradiction (fun z => c558 h u47 z u91 u113)
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c605 h u117 z)
  let u70 : (¬ A s 70) := fun z => c94 h u69 z
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u222 : (¬ A s 222) := fun z => c988 h z u70 u92 u48 u158 u114 x1 u136 x7
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u199 : (¬ A s 199) := fun z => c265 h z u200
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z x7)
  let u177 : (A s 177) := Classical.byContradiction (fun z => c530 h x3 z u199)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u203 : (A s 203) := Classical.byContradiction (fun z => c585 h x2 u181 z u225)
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u186 : (A s 186) := Classical.byContradiction (fun z => c653 h u164 z u208)
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u185 : (¬ A s 185) := fun z => c246 h z u186
  let u229 : (A s 229) := Classical.byContradiction (fun z => c638 h u119 u141 u163 u185 u207 z)
  let u230 : (¬ A s 230) := fun z => c304 h u229 z
  let u252 : (A s 252) := Classical.byContradiction (fun z => c655 h u208 u230 z)
  let u250 : (¬ A s 250) := fun z => c332 h z u252
  let u272 : (A s 272) := Classical.byContradiction (fun z => c627 h u228 u250 z)
  let u271 : (¬ A s 271) := fun z => c359 h z u272
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u269 : (A s 269) := Classical.byContradiction (fun z => c589 h x6 z u291 x8)
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h x7 u265 z)
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u311 : (¬ A s 311) := fun z => c411 h u310 z
  let u223 : (A s 223) := Classical.byContradiction (fun z => c565 h u201 z u245 u267)
  let u289 : (A s 289) := Classical.byContradiction (fun z => c567 h u245 u267 z u311)
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u290 : (¬ A s 290) := fun z => c384 h u289 z
  c573 h u48 u70 u92 u114 u136 u158 x1 u202 u224 u246 u268 u290
theorem c990 : (¬ A s 180) → (¬ A s 159) → (¬ A s 155) → (¬ A s 93) → (¬ A s 89) → (¬ A s 261) → (¬ A s 260) → (¬ A s 278) → (¬ A s 237) → (¬ A s 247) → (¬ A s 243) → (A s 322) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let u136 : (¬ A s 136) := fun z => c987 h z x4
  let u313 : (¬ A s 313) := fun z => c409 h z x11
  let u309 : (¬ A s 309) := fun z => c408 h z x11
  let u134 : (A s 134) := Classical.byContradiction (fun z => c989 h z x0 x1 x2 x3 x4 x9 x10 u313)
  let u133 : (¬ A s 133) := fun z => c178 h z u134
  let u135 : (¬ A s 135) := fun z => c179 h u134 z
  let u177 : (A s 177) := Classical.byContradiction (fun z => c529 h u133 x2 z)
  let u111 : (A s 111) := Classical.byContradiction (fun z => c527 h x4 z u133)
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u178 : (¬ A s 178) := fun z => c236 h u177 z
  let u115 : (¬ A s 115) := fun z => c146 h u111 z
  let u112 : (¬ A s 112) := fun z => c149 h u111 z
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u137 : (A s 137) := Classical.byContradiction (fun z => c582 h x3 u115 z x1)
  let u90 : (A s 90) := Classical.byContradiction (fun z => c543 h z u112)
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u158 : (¬ A s 158) := fun z => c209 h u156 z
  let u199 : (¬ A s 199) := fun z => c265 h z u200
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u202 : (¬ A s 202) := fun z => c267 h u200 z
  let u139 : (¬ A s 139) := fun z => c183 h u137 z
  let u91 : (¬ A s 91) := fun z => c121 h u90 z
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z x10)
  let u117 : (A s 117) := Classical.byContradiction (fun z => c605 h z u139)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c606 h u139 z)
  let u113 : (A s 113) := Classical.byContradiction (fun z => c560 h u91 z u135 u157)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u118 : (¬ A s 118) := fun z => c156 h u117 z
  let u162 : (¬ A s 162) := fun z => c214 h u161 z
  let u114 : (¬ A s 114) := fun z => c152 h u113 z
  let u203 : (A s 203) := Classical.byContradiction (fun z => c585 h x1 u181 z u225)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u140 : (A s 140) := Classical.byContradiction (fun z => c622 h u118 z u162)
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u354 : (A s 354) := Classical.byContradiction (fun z => c930 h z u133 u203 u225 u199 x9 x10 x7)
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u141 : (¬ A s 141) := fun z => c186 h u140 z
  let u142 : (¬ A s 142) := fun z => c187 h u140 z
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u353 : (¬ A s 353) := fun z => c468 h z u354
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u331 : (A s 331) := Classical.byContradiction (fun z => c537 h u309 z u353)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c624 h u162 u184 z)
  let u335 : (¬ A s 335) := fun z => c436 h u331 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u293 : (A s 293) := Classical.byContradiction (fun z => c931 h z u208 u207 u142 u205 x5 x6 x8)
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u269 : (A s 269) := Classical.byContradiction (fun z => c589 h x9 z u291 u313)
  let u357 : (A s 357) := Classical.byContradiction (fun z => c591 h u291 u313 u335 z)
  let u265 : (¬ A s 265) := fun z => c349 h z u269
  let u271 : (¬ A s 271) := fun z => c357 h u269 z
  let u359 : (¬ A s 359) := fun z => c473 h u357 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h x10 u265 z)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c611 h z u271)
  let u337 : (A s 337) := Classical.byContradiction (fun z => c615 h z u359)
  let u381 : (A s 381) := Classical.byContradiction (fun z => c616 h u359 z)
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u338 : (¬ A s 338) := fun z => c446 h u337 z
  let u382 : (¬ A s 382) := fun z => c504 h u381 z
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u272 : (A s 272) := Classical.byContradiction (fun z => c627 h u228 u250 z)
  let u316 : (A s 316) := Classical.byContradiction (fun z => c630 h u294 z u338)
  let u360 : (A s 360) := Classical.byContradiction (fun z => c632 h u338 z u382)
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u274 : (¬ A s 274) := fun z => c361 h u272 z
  let u317 : (¬ A s 317) := fun z => c418 h u316 z
  let u318 : (¬ A s 318) := fun z => c419 h u316 z
  let u361 : (¬ A s 361) := fun z => c476 h u360 z
  let u362 : (¬ A s 362) := fun z => c477 h u360 z
  let u223 : (A s 223) := Classical.byContradiction (fun z => c565 h u201 z u245 u267)
  let u296 : (A s 296) := Classical.byContradiction (fun z => c658 h u274 z u318)
  let u340 : (A s 340) := Classical.byContradiction (fun z => c660 h u318 z u362)
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u295 : (¬ A s 295) := fun z => c391 h z u296
  let u297 : (¬ A s 297) := fun z => c392 h u296 z
  let u339 : (¬ A s 339) := fun z => c449 h z u340
  let u46 : (A s 46) := Classical.byContradiction (fun z => c971 h z u114 u136 u92 u91 u246 x0 u268 u224 u202 u158)
  let u275 : (A s 275) := Classical.byContradiction (fun z => c674 h z u297)
  let u319 : (A s 319) := Classical.byContradiction (fun z => c675 h u297 z)
  let u251 : (A s 251) := Classical.byContradiction (fun z => c644 h z u273 u295 u317 u339 u361)
  let u45 : (¬ A s 45) := fun z => c62 h z u46
  let u276 : (¬ A s 276) := fun z => c364 h u275 z
  let u277 : (¬ A s 277) := fun z => c365 h u275 z
  let u320 : (¬ A s 320) := fun z => c422 h u319 z
  let u252 : (¬ A s 252) := fun z => c333 h u251 z
  let u67 : (A s 67) := Classical.byContradiction (fun z => c525 h u45 z x4)
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h u208 z u252)
  let u71 : (¬ A s 71) := fun z => c88 h u67 z
  let u231 : (¬ A s 231) := fun z => c305 h u230 z
  let u49 : (A s 49) := Classical.byContradiction (fun z => c580 h z u71 x3 u115)
  let u209 : (A s 209) := Classical.byContradiction (fun z => c671 h z u231)
  let u253 : (A s 253) := Classical.byContradiction (fun z => c672 h u231 z)
  let u51 : (¬ A s 51) := fun z => c67 h u49 z
  let u210 : (¬ A s 210) := fun z => c277 h u209 z
  let u211 : (¬ A s 211) := fun z => c278 h u209 z
  let u254 : (¬ A s 254) := fun z => c335 h u253 z
  let u255 : (¬ A s 255) := fun z => c336 h u253 z
  let u29 : (A s 29) := Classical.byContradiction (fun z => c601 h z u51)
  let u73 : (A s 73) := Classical.byContradiction (fun z => c602 h u51 z)
  let u232 : (A s 232) := Classical.byContradiction (fun z => c688 h u210 z u254 u276)
  let u298 : (A s 298) := Classical.byContradiction (fun z => c690 h u254 u276 z u320)
  let u30 : (¬ A s 30) := fun z => c40 h u29 z
  let u74 : (¬ A s 74) := fun z => c98 h u73 z
  let u233 : (¬ A s 233) := fun z => c308 h u232 z
  let u299 : (¬ A s 299) := fun z => c395 h u298 z
  let u52 : (A s 52) := Classical.byContradiction (fun z => c618 h u30 z u74)
  let u96 : (A s 96) := Classical.byContradiction (fun z => c620 h u74 z u118)
  let u53 : (¬ A s 53) := fun z => c70 h u52 z
  let u54 : (¬ A s 54) := fun z => c71 h u52 z
  let u97 : (¬ A s 97) := fun z => c128 h u96 z
  let u98 : (¬ A s 98) := fun z => c129 h u96 z
  let u76 : (A s 76) := Classical.byContradiction (fun z => c648 h u54 z u98)
  let u120 : (A s 120) := Classical.byContradiction (fun z => c650 h u98 z u142)
  let u75 : (¬ A s 75) := fun z => c101 h z u76
  let u77 : (¬ A s 77) := fun z => c102 h u76 z
  let u119 : (¬ A s 119) := fun z => c159 h z u120
  let u121 : (¬ A s 121) := fun z => c160 h u120 z
  let u163 : (A s 163) := Classical.byContradiction (fun z => c970 h u96 u120 z u140 x3)
  let u31 : (A s 31) := Classical.byContradiction (fun z => c634 h z u53 u75 u97 u119 u141)
  let u55 : (A s 55) := Classical.byContradiction (fun z => c664 h z u77)
  let u99 : (A s 99) := Classical.byContradiction (fun z => c665 h u77 z)
  let u143 : (A s 143) := Classical.byContradiction (fun z => c667 h u121 z)
  let u164 : (¬ A s 164) := fun z => c217 h u163 z
  let u32 : (¬ A s 32) := fun z => c43 h u31 z
  let u56 : (¬ A s 56) := fun z => c74 h u55 z
  let u57 : (¬ A s 57) := fun z => c75 h u55 z
  let u100 : (¬ A s 100) := fun z => c132 h u99 z
  let u101 : (¬ A s 101) := fun z => c133 h u99 z
  let u144 : (¬ A s 144) := fun z => c190 h u143 z
  let u145 : (¬ A s 145) := fun z => c191 h u143 z
  let u186 : (A s 186) := Classical.byContradiction (fun z => c652 h u142 u164 z)
  let u10 : (A s 10) := Classical.byContradiction (fun z => c646 h z u32 u54)
  let u187 : (¬ A s 187) := fun z => c247 h u186 z
  let u11 : (¬ A s 11) := fun z => c15 h u10 z
  let u165 : (A s 165) := Classical.byContradiction (fun z => c669 h z u187)
  let u33 : (A s 33) := Classical.byContradiction (fun z => c662 h u11 z)
  let u166 : (¬ A s 166) := fun z => c219 h u165 z
  let u167 : (¬ A s 167) := fun z => c220 h u165 z
  let u34 : (¬ A s 34) := fun z => c45 h u33 z
  let u122 : (A s 122) := Classical.byContradiction (fun z => c683 h u100 z u144 u166)
  let u188 : (A s 188) := Classical.byContradiction (fun z => c685 h u144 u166 z u210)
  let u78 : (A s 78) := Classical.byContradiction (fun z => c680 h u34 u56 z u100)
  let u123 : (¬ A s 123) := fun z => c163 h u122 z
  let u189 : (¬ A s 189) := fun z => c250 h u188 z
  let u79 : (¬ A s 79) := fun z => c105 h u78 z
  c696 h u57 u79 u101 u123 u145 u167 u189 u211 u233 u255 u277 u299
theorem c991 : (A s 256) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x1)
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u217 : (¬ A s 217) := fun z => c975 h z x1
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u243 : (¬ A s 243) := fun z => c321 h z x0
  let u247 : (¬ A s 247) := fun z => c322 h z x0
  let u258 : (¬ A s 258) := fun z => c339 h x0 z
  let u236 : (A s 236) := Classical.byContradiction (fun z => c733 h z u258)
  let u280 : (A s 280) := Classical.byContradiction (fun z => c734 h u258 z)
  let u237 : (¬ A s 237) := fun z => c312 h u236 z
  let u278 : (¬ A s 278) := fun z => c368 h z u280
  let u281 : (¬ A s 281) := fun z => c370 h u280 z
  let u215 : (A s 215) := Classical.byContradiction (fun z => c748 h u193 z u237)
  let u259 : (A s 259) := Classical.byContradiction (fun z => c750 h u237 z u281)
  let u216 : (¬ A s 216) := fun z => c284 h u215 z
  let u260 : (¬ A s 260) := fun z => c342 h u259 z
  let u261 : (¬ A s 261) := fun z => c343 h u259 z
  let u239 : (A s 239) := Classical.byContradiction (fun z => c778 h u217 z u261)
  let u238 : (¬ A s 238) := fun z => c315 h z u239
  let u150 : (A s 150) := Classical.byContradiction (fun z => c762 h z u172 u194 u216 u238 u260)
  let u151 : (¬ A s 151) := fun z => c199 h u150 z
  let u129 : (A s 129) := Classical.byContradiction (fun z => c774 h z u151 u173)
  let u127 : (¬ A s 127) := fun z => c169 h z u129
  let u105 : (A s 105) := Classical.byContradiction (fun z => c744 h z u127 u149)
  let u104 : (¬ A s 104) := fun z => c138 h z u105
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  let u124 : (¬ A s 124) := fun z => c165 h z u126
  let u102 : (A s 102) := Classical.byContradiction (fun z => c704 h x1 z u124 u146)
  let u168 : (A s 168) := Classical.byContradiction (fun z => c706 h u124 u146 z u190)
  let u89 : (¬ A s 89) := fun z => c118 h z u102
  let u93 : (¬ A s 93) := fun z => c119 h z u102
  let u155 : (¬ A s 155) := fun z => c205 h z u168
  let u159 : (¬ A s 159) := fun z => c206 h z u168
  let u180 : (A s 180) := Classical.byContradiction (fun z => c990 h z u159 u155 u93 u89 u261 u260 u278 u237 u247 u243 u322)
  let u178 : (¬ A s 178) := fun z => c238 h z u180
  let u179 : (¬ A s 179) := fun z => c239 h z u180
  let u156 : (A s 156) := Classical.byContradiction (fun z => c546 h z u178)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u157 : (¬ A s 157) := fun z => c208 h u156 z
  let u199 : (¬ A s 199) := fun z => c265 h z u200
  let u201 : (¬ A s 201) := fun z => c266 h u200 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u177 : (A s 177) := Classical.byContradiction (fun z => c530 h u155 z u199)
  let u135 : (A s 135) := Classical.byContradiction (fun z => c562 h z u157 u179 u201)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u134 : (¬ A s 134) := fun z => c179 h z u135
  let u203 : (A s 203) := Classical.byContradiction (fun z => c585 h u159 u181 z u225)
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u111 : (¬ A s 111) := fun z => c149 h z u112
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u133 : (A s 133) := Classical.byContradiction (fun z => c527 h u89 u111 z)
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u115 : (A s 115) := Classical.byContradiction (fun z => c582 h u93 z u137 u159)
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u117 : (¬ A s 117) := fun z => c154 h u115 z
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c605 h u117 z)
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u186 : (A s 186) := Classical.byContradiction (fun z => c653 h u164 z u208)
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u143 : (¬ A s 143) := fun z => c189 h u142 z
  let u185 : (¬ A s 185) := fun z => c246 h z u186
  let u187 : (¬ A s 187) := fun z => c247 h u186 z
  let u121 : (A s 121) := Classical.byContradiction (fun z => c667 h z u143)
  let u165 : (A s 165) := Classical.byContradiction (fun z => c668 h u143 z)
  let u97 : (A s 97) := Classical.byContradiction (fun z => c637 h z u119 u141 u163 u185 u207)
  let u229 : (A s 229) := Classical.byContradiction (fun z => c638 h u119 u141 u163 u185 u207 z)
  let u209 : (A s 209) := Classical.byContradiction (fun z => c670 h u187 z)
  let u122 : (¬ A s 122) := fun z => c161 h u121 z
  let u123 : (¬ A s 123) := fun z => c162 h u121 z
  let u166 : (¬ A s 166) := fun z => c219 h u165 z
  let u167 : (¬ A s 167) := fun z => c220 h u165 z
  let u98 : (¬ A s 98) := fun z => c130 h u97 z
  let u230 : (¬ A s 230) := fun z => c304 h u229 z
  let u210 : (¬ A s 210) := fun z => c277 h u209 z
  let u211 : (¬ A s 211) := fun z => c278 h u209 z
  let u76 : (A s 76) := Classical.byContradiction (fun z => c649 h z u98 u120)
  let u252 : (A s 252) := Classical.byContradiction (fun z => c655 h u208 u230 z)
  let u77 : (¬ A s 77) := fun z => c102 h u76 z
  let u250 : (¬ A s 250) := fun z => c332 h z u252
  let u251 : (¬ A s 251) := fun z => c333 h z u252
  let u253 : (¬ A s 253) := fun z => c334 h u252 z
  let u55 : (A s 55) := Classical.byContradiction (fun z => c664 h z u77)
  let u99 : (A s 99) := Classical.byContradiction (fun z => c665 h u77 z)
  let u272 : (A s 272) := Classical.byContradiction (fun z => c627 h u228 u250 z)
  let u231 : (A s 231) := Classical.byContradiction (fun z => c672 h z u253)
  let u275 : (A s 275) := Classical.byContradiction (fun z => c673 h u253 z)
  let u56 : (¬ A s 56) := fun z => c74 h u55 z
  let u57 : (¬ A s 57) := fun z => c75 h u55 z
  let u100 : (¬ A s 100) := fun z => c132 h u99 z
  let u101 : (¬ A s 101) := fun z => c133 h u99 z
  let u271 : (¬ A s 271) := fun z => c359 h z u272
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u274 : (¬ A s 274) := fun z => c361 h u272 z
  let u232 : (¬ A s 232) := fun z => c306 h u231 z
  let u233 : (¬ A s 233) := fun z => c307 h u231 z
  let u276 : (¬ A s 276) := fun z => c364 h u275 z
  let u277 : (¬ A s 277) := fun z => c365 h u275 z
  let u78 : (A s 78) := Classical.byContradiction (fun z => c681 h u56 z u100 u122)
  let u144 : (A s 144) := Classical.byContradiction (fun z => c683 h u100 u122 z u166)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u188 : (A s 188) := Classical.byContradiction (fun z => c686 h u166 z u210 u232)
  let u254 : (A s 254) := Classical.byContradiction (fun z => c688 h u210 u232 z u276)
  let u79 : (¬ A s 79) := fun z => c105 h u78 z
  let u145 : (¬ A s 145) := fun z => c192 h u144 z
  let u291 : (¬ A s 291) := fun z => c386 h z u293
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u189 : (¬ A s 189) := fun z => c250 h u188 z
  let u255 : (¬ A s 255) := fun z => c337 h u254 z
  let u299 : (A s 299) := Classical.byContradiction (fun z => c696 h u57 u79 u101 u123 u145 u167 u189 u211 u233 u255 u277 z)
  let u297 : (¬ A s 297) := fun z => c394 h z u299
  let u298 : (¬ A s 298) := fun z => c395 h z u299
  let u319 : (A s 319) := Classical.byContradiction (fun z => c675 h u297 z)
  let u318 : (¬ A s 318) := fun z => c421 h z u319
  let u320 : (¬ A s 320) := fun z => c422 h u319 z
  let u296 : (A s 296) := Classical.byContradiction (fun z => c658 h u274 z u318)
  let u342 : (A s 342) := Classical.byContradiction (fun z => c691 h u276 u298 u320 z)
  let u295 : (¬ A s 295) := fun z => c391 h z u296
  let u341 : (¬ A s 341) := fun z => c451 h z u342
  let u363 : (A s 363) := Classical.byContradiction (fun z => c677 h u341 z)
  let u362 : (¬ A s 362) := fun z => c479 h z u363
  let u340 : (A s 340) := Classical.byContradiction (fun z => c660 h u318 z u362)
  let u338 : (¬ A s 338) := fun z => c448 h z u340
  let u339 : (¬ A s 339) := fun z => c449 h z u340
  let u316 : (A s 316) := Classical.byContradiction (fun z => c630 h u294 z u338)
  let u315 : (¬ A s 315) := fun z => c417 h z u316
  let u317 : (¬ A s 317) := fun z => c418 h u316 z
  let u337 : (A s 337) := Classical.byContradiction (fun z => c614 h u315 z)
  let u361 : (A s 361) := Classical.byContradiction (fun z => c644 h u251 u273 u295 u317 u339 z)
  let u335 : (¬ A s 335) := fun z => c444 h z u337
  let u360 : (¬ A s 360) := fun z => c476 h z u361
  let u357 : (A s 357) := Classical.byContradiction (fun z => c591 h u291 u313 u335 z)
  let u382 : (A s 382) := Classical.byContradiction (fun z => c632 h u338 u360 z)
  let u359 : (¬ A s 359) := fun z => c473 h u357 z
  let u381 : (¬ A s 381) := fun z => c504 h z u382
  c616 h u359 u381
theorem c992 : (A s 180) → (¬ A s 137) → (¬ A s 155) → (¬ A s 80) → False :=
  fun x0 x1 x2 x3 =>
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u256 : (¬ A s 256) := fun z => c991 h z x3
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x3)
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u178 : (¬ A s 178) := fun z => c238 h z x0
  let u223 : (A s 223) := Classical.byContradiction (fun z => c945 h x0 z)
  let u200 : (A s 200) := Classical.byContradiction (fun z => c547 h u178 z)
  let u222 : (¬ A s 222) := fun z => c295 h z u223
  let u199 : (¬ A s 199) := fun z => c265 h z u200
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u177 : (A s 177) := Classical.byContradiction (fun z => c530 h x2 z u199)
  let u243 : (¬ A s 243) := fun z => c323 h z u244
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u225 : (¬ A s 225) := fun z => c291 h u221 z
  let u234 : (¬ A s 234) := fun z => c292 h u221 z
  let u212 : (A s 212) := Classical.byContradiction (fun z => c709 h u190 z u234 u256)
  let u278 : (A s 278) := Classical.byContradiction (fun z => c711 h u234 u256 z u300)
  let u203 : (¬ A s 203) := fun z => c264 h z u212
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u269 : (¬ A s 269) := fun z => c351 h z u278
  let u159 : (A s 159) := Classical.byContradiction (fun z => c584 h x1 z u181 u203)
  let u247 : (A s 247) := Classical.byContradiction (fun z => c586 h u181 u203 u225 z)
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u161 : (¬ A s 161) := fun z => c212 h u159 z
  let u249 : (¬ A s 249) := fun z => c328 h u247 z
  let u291 : (¬ A s 291) := fun z => c378 h u287 z
  let u139 : (A s 139) := Classical.byContradiction (fun z => c606 h z u161)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c607 h u161 z)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c610 h z u249)
  let u271 : (A s 271) := Classical.byContradiction (fun z => c611 h u249 z)
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h u269 u291 u313 z)
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u337 : (¬ A s 337) := fun z => c444 h u335 z
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u250 : (A s 250) := Classical.byContradiction (fun z => c627 h u228 z u272)
  let u315 : (A s 315) := Classical.byContradiction (fun z => c614 h z u337)
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u251 : (¬ A s 251) := fun z => c331 h u250 z
  let u252 : (¬ A s 252) := fun z => c332 h u250 z
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u186 : (A s 186) := Classical.byContradiction (fun z => c653 h u164 z u208)
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h u208 z u252)
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u185 : (¬ A s 185) := fun z => c246 h z u186
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u273 : (A s 273) := Classical.byContradiction (fun z => c640 h u163 u185 u207 u229 u251 z)
  let u274 : (A s 274) := Classical.byContradiction (fun z => c657 h u252 z u296)
  c362 h u273 u274
theorem c993 : (A s 221) → (A s 200) → (¬ A s 92) → (¬ A s 136) → (¬ A s 180) → (¬ A s 114) → (¬ A s 158) → (¬ A s 80) → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let u202 : (¬ A s 202) := fun z => c267 h x1 z
  let u201 : (¬ A s 201) := fun z => c266 h x1 z
  let u256 : (¬ A s 256) := fun z => c991 h z x7
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x7)
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u309 : (¬ A s 309) := fun z => c408 h z u322
  let u234 : (¬ A s 234) := fun z => c292 h x0 z
  let u222 : (¬ A s 222) := fun z => c294 h x0 z
  let u278 : (A s 278) := Classical.byContradiction (fun z => c711 h u234 u256 z u300)
  let u244 : (A s 244) := Classical.byContradiction (fun z => c549 h u222 z)
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u269 : (¬ A s 269) := fun z => c351 h z u278
  let u243 : (¬ A s 243) := fun z => c323 h z u244
  let u245 : (¬ A s 245) := fun z => c324 h u244 z
  let u246 : (¬ A s 246) := fun z => c325 h u244 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c534 h u243 u265 z)
  let u291 : (¬ A s 291) := fun z => c378 h u287 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h u269 u291 u313 z)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c551 h z u288)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u331 : (¬ A s 331) := fun z => c436 h z u335
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u353 : (A s 353) := Classical.byContradiction (fun z => c537 h u309 u331 z)
  let u223 : (A s 223) := Classical.byContradiction (fun z => c565 h u201 z u245 u267)
  let u354 : (¬ A s 354) := fun z => c468 h u353 z
  let u224 : (¬ A s 224) := fun z => c297 h u223 z
  let u332 : (A s 332) := Classical.byContradiction (fun z => c554 h z u354)
  c879 h u310 x5 x3 x2 x4 u246 u202 x6 u268 u267 u224 u332
theorem c994 : (A s 200) → (¬ A s 89) → (A s 112) → (A s 156) → (¬ A s 80) → False :=
  fun x0 x1 x2 x3 x4 =>
  let u170 : (¬ A s 170) := fun z => c956 h z
  let u111 : (¬ A s 111) := fun z => c149 h z x2
  let u67 : (A s 67) := Classical.byContradiction (fun z => c526 h z x1 u111)
  let u68 : (¬ A s 68) := fun z => c91 h u67 z
  let u90 : (A s 90) := Classical.byContradiction (fun z => c542 h u68 z)
  let u92 : (¬ A s 92) := fun z => c122 h u90 z
  let u136 : (¬ A s 136) := fun z => c987 h z x1
  let u155 : (¬ A s 155) := fun z => c207 h z x3
  let u133 : (A s 133) := Classical.byContradiction (fun z => c528 h u111 z u155)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u180 : (¬ A s 180) := fun z => c992 h z u137 u155 x4
  let u114 : (¬ A s 114) := fun z => c151 h x2 z
  let u158 : (¬ A s 158) := fun z => c209 h x3 z
  let u256 : (¬ A s 256) := fun z => c991 h z x4
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x4)
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u309 : (¬ A s 309) := fun z => c408 h z u322
  let u199 : (¬ A s 199) := fun z => c265 h z x0
  let u201 : (¬ A s 201) := fun z => c266 h x0 z
  let u202 : (¬ A s 202) := fun z => c267 h x0 z
  let u177 : (A s 177) := Classical.byContradiction (fun z => c530 h u155 z u199)
  let u181 : (¬ A s 181) := fun z => c233 h u177 z
  let u221 : (¬ A s 221) := fun z => c993 h z x0 u92 u136 u180 u114 u158 x4
  let u243 : (A s 243) := Classical.byContradiction (fun z => c532 h u199 u221 z)
  let u247 : (¬ A s 247) := fun z => c320 h u243 z
  let u244 : (¬ A s 244) := fun z => c323 h u243 z
  let u222 : (A s 222) := Classical.byContradiction (fun z => c549 h z u244)
  let u266 : (A s 266) := Classical.byContradiction (fun z => c550 h u244 z)
  let u223 : (¬ A s 223) := fun z => c295 h u222 z
  let u224 : (¬ A s 224) := fun z => c296 h u222 z
  let u265 : (¬ A s 265) := fun z => c352 h z u266
  let u267 : (¬ A s 267) := fun z => c353 h u266 z
  let u268 : (¬ A s 268) := fun z => c354 h u266 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c535 h u265 z u309)
  let u245 : (A s 245) := Classical.byContradiction (fun z => c565 h u201 u223 z u267)
  let u291 : (¬ A s 291) := fun z => c378 h u287 z
  let u288 : (¬ A s 288) := fun z => c381 h u287 z
  let u246 : (¬ A s 246) := fun z => c326 h u245 z
  let u269 : (A s 269) := Classical.byContradiction (fun z => c589 h u247 z u291 u313)
  let u310 : (A s 310) := Classical.byContradiction (fun z => c552 h u288 z)
  let u278 : (¬ A s 278) := fun z => c351 h u269 z
  let u271 : (¬ A s 271) := fun z => c357 h u269 z
  let u332 : (¬ A s 332) := fun z => c879 h u310 u114 u136 u92 u180 u246 u202 u158 u268 u267 u224 z
  let u234 : (A s 234) := Classical.byContradiction (fun z => c711 h z u256 u278 u300)
  let u249 : (A s 249) := Classical.byContradiction (fun z => c611 h z u271)
  let u293 : (A s 293) := Classical.byContradiction (fun z => c612 h u271 z)
  let u354 : (A s 354) := Classical.byContradiction (fun z => c554 h u332 z)
  let u225 : (¬ A s 225) := fun z => c293 h z u234
  let u250 : (¬ A s 250) := fun z => c330 h u249 z
  let u294 : (¬ A s 294) := fun z => c388 h u293 z
  let u353 : (¬ A s 353) := fun z => c468 h z u354
  let u203 : (A s 203) := Classical.byContradiction (fun z => c586 h u181 z u225 u247)
  let u272 : (A s 272) := Classical.byContradiction (fun z => c628 h u250 z u294)
  let u357 : (A s 357) := Classical.byContradiction (fun z => c893 h u287 u353 u313 z)
  let u212 : (¬ A s 212) := fun z => c264 h u203 z
  let u205 : (¬ A s 205) := fun z => c270 h u203 z
  let u273 : (¬ A s 273) := fun z => c360 h u272 z
  let u274 : (¬ A s 274) := fun z => c361 h u272 z
  let u359 : (¬ A s 359) := fun z => c473 h u357 z
  let u168 : (A s 168) := Classical.byContradiction (fun z => c861 h u170 z u212)
  let u183 : (A s 183) := Classical.byContradiction (fun z => c608 h z u205)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c609 h u205 z)
  let u337 : (A s 337) := Classical.byContradiction (fun z => c615 h z u359)
  let u381 : (A s 381) := Classical.byContradiction (fun z => c616 h u359 z)
  let u159 : (¬ A s 159) := fun z => c206 h z u168
  let u184 : (¬ A s 184) := fun z => c243 h u183 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u338 : (¬ A s 338) := fun z => c446 h u337 z
  let u382 : (¬ A s 382) := fun z => c504 h u381 z
  let u115 : (A s 115) := Classical.byContradiction (fun z => c583 h z u137 u159 u181)
  let u206 : (A s 206) := Classical.byContradiction (fun z => c625 h u184 z u228)
  let u316 : (A s 316) := Classical.byContradiction (fun z => c630 h u294 z u338)
  let u360 : (A s 360) := Classical.byContradiction (fun z => c632 h u338 z u382)
  let u117 : (¬ A s 117) := fun z => c154 h u115 z
  let u207 : (¬ A s 207) := fun z => c273 h u206 z
  let u208 : (¬ A s 208) := fun z => c274 h u206 z
  let u317 : (¬ A s 317) := fun z => c418 h u316 z
  let u318 : (¬ A s 318) := fun z => c419 h u316 z
  let u361 : (¬ A s 361) := fun z => c476 h u360 z
  let u362 : (¬ A s 362) := fun z => c477 h u360 z
  let u95 : (A s 95) := Classical.byContradiction (fun z => c604 h z u117)
  let u139 : (A s 139) := Classical.byContradiction (fun z => c605 h u117 z)
  let u296 : (A s 296) := Classical.byContradiction (fun z => c658 h u274 z u318)
  let u340 : (A s 340) := Classical.byContradiction (fun z => c660 h u318 z u362)
  let u96 : (¬ A s 96) := fun z => c127 h u95 z
  let u140 : (¬ A s 140) := fun z => c185 h u139 z
  let u295 : (¬ A s 295) := fun z => c391 h z u296
  let u339 : (¬ A s 339) := fun z => c449 h z u340
  let u118 : (A s 118) := Classical.byContradiction (fun z => c621 h u96 z u140)
  let u162 : (A s 162) := Classical.byContradiction (fun z => c623 h u140 z u184)
  let u251 : (A s 251) := Classical.byContradiction (fun z => c644 h z u273 u295 u317 u339 u361)
  let u119 : (¬ A s 119) := fun z => c157 h u118 z
  let u120 : (¬ A s 120) := fun z => c158 h u118 z
  let u163 : (¬ A s 163) := fun z => c215 h u162 z
  let u164 : (¬ A s 164) := fun z => c216 h u162 z
  let u252 : (¬ A s 252) := fun z => c333 h u251 z
  let u142 : (A s 142) := Classical.byContradiction (fun z => c651 h u120 z u164)
  let u186 : (A s 186) := Classical.byContradiction (fun z => c653 h u164 z u208)
  let u230 : (A s 230) := Classical.byContradiction (fun z => c655 h u208 z u252)
  let u141 : (¬ A s 141) := fun z => c188 h z u142
  let u185 : (¬ A s 185) := fun z => c246 h z u186
  let u229 : (¬ A s 229) := fun z => c304 h z u230
  c638 h u119 u141 u163 u185 u207 u229
theorem c995 : (A s 214) → (¬ A s 80) → False :=
  fun x0 x1 =>
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x1)
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u303 : (¬ A s 303) := fun z => c399 h u302 z
  let u346 : (A s 346) := Classical.byContradiction (fun z => c737 h u324 z)
  let u347 : (¬ A s 347) := fun z => c457 h u346 z
  let u325 : (A s 325) := Classical.byContradiction (fun z => c753 h u303 z u347)
  let u327 : (¬ A s 327) := fun z => c430 h u325 z
  let u217 : (¬ A s 217) := fun z => c975 h z x1
  let u256 : (¬ A s 256) := fun z => c991 h z x1
  let u258 : (A s 258) := Classical.byContradiction (fun z => c980 h z u256 u217)
  let u259 : (¬ A s 259) := fun z => c341 h u258 z
  let u281 : (A s 281) := Classical.byContradiction (fun z => c751 h u259 z u303)
  let u283 : (¬ A s 283) := fun z => c372 h u281 z
  let u305 : (A s 305) := Classical.byContradiction (fun z => c781 h u283 z u327)
  let u306 : (¬ A s 306) := fun z => c403 h u305 z
  let u328 : (A s 328) := Classical.byContradiction (fun z => c798 h u306 z)
  let u330 : (¬ A s 330) := fun z => c434 h u328 z
  let u329 : (¬ A s 329) := fun z => c433 h u328 z
  let u284 : (A s 284) := Classical.byContradiction (fun z => c797 h z u306)
  let u286 : (¬ A s 286) := fun z => c376 h u284 z
  let u285 : (¬ A s 285) := fun z => c375 h u284 z
  let u304 : (¬ A s 304) := fun z => c402 h z u305
  let u282 : (¬ A s 282) := fun z => c371 h u281 z
  let u326 : (¬ A s 326) := fun z => c429 h u325 z
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u196 : (¬ A s 196) := fun z => c258 h u195 z
  let u218 : (A s 218) := Classical.byContradiction (fun z => c793 h u196 z)
  let u220 : (¬ A s 220) := fun z => c289 h u218 z
  let u219 : (¬ A s 219) := fun z => c288 h u218 z
  let u174 : (A s 174) := Classical.byContradiction (fun z => c792 h z u196)
  let u176 : (¬ A s 176) := fun z => c231 h u174 z
  let u175 : (¬ A s 175) := fun z => c230 h u174 z
  let u215 : (¬ A s 215) := fun z => c283 h x0 z
  let u124 : (¬ A s 124) := fun z => c968 h z x0
  let u132 : (¬ A s 132) := fun z => c859 h z u215
  let u237 : (A s 237) := Classical.byContradiction (fun z => c748 h u193 u215 z)
  let u102 : (A s 102) := Classical.byContradiction (fun z => c704 h x1 z u124 u146)
  let u238 : (¬ A s 238) := fun z => c313 h u237 z
  let u239 : (¬ A s 239) := fun z => c314 h u237 z
  let u104 : (¬ A s 104) := fun z => c136 h u102 z
  let u261 : (A s 261) := Classical.byContradiction (fun z => c778 h u217 u239 z)
  let u126 : (A s 126) := Classical.byContradiction (fun z => c727 h u104 z)
  let u260 : (¬ A s 260) := fun z => c344 h z u261
  let u262 : (¬ A s 262) := fun z => c345 h u261 z
  let u127 : (¬ A s 127) := fun z => c167 h u126 z
  let u348 : (A s 348) := Classical.byContradiction (fun z => c766 h u238 u260 u282 u304 u326 z)
  let u240 : (A s 240) := Classical.byContradiction (fun z => c795 h z u262)
  let u105 : (A s 105) := Classical.byContradiction (fun z => c744 h z u127 u149)
  let u349 : (¬ A s 349) := fun z => c460 h u348 z
  let u241 : (¬ A s 241) := fun z => c317 h u240 z
  let u242 : (¬ A s 242) := fun z => c318 h u240 z
  let u107 : (¬ A s 107) := fun z => c140 h u105 z
  let u371 : (A s 371) := Classical.byContradiction (fun z => c783 h u327 u349 z)
  let u197 : (A s 197) := Classical.byContradiction (fun z => c809 h u175 z u219 u241)
  let u263 : (A s 263) := Classical.byContradiction (fun z => c811 h u219 u241 z u285)
  let u372 : (¬ A s 372) := fun z => c490 h u371 z
  let u198 : (¬ A s 198) := fun z => c261 h u197 z
  let u264 : (¬ A s 264) := fun z => c348 h u263 z
  let u350 : (A s 350) := Classical.byContradiction (fun z => c800 h z u372)
  let u394 : (A s 394) := Classical.byContradiction (fun z => c801 h u372 z)
  let u351 : (¬ A s 351) := fun z => c462 h u350 z
  let u352 : (¬ A s 352) := fun z => c463 h u350 z
  let u395 : (¬ A s 395) := fun z => c520 h u394 z
  let u307 : (A s 307) := Classical.byContradiction (fun z => c814 h u285 z u329 u351)
  let u373 : (A s 373) := Classical.byContradiction (fun z => c816 h u329 u351 z u395)
  let u308 : (¬ A s 308) := fun z => c406 h u307 z
  let u374 : (¬ A s 374) := fun z => c493 h u373 z
  let u154 : (A s 154) := Classical.byContradiction (fun z => c822 h u132 z u176 u198 u220 u242 u264 u286 u308 u330 u352 u374)
  let u152 : (¬ A s 152) := fun z => c202 h z u154
  let u153 : (¬ A s 153) := fun z => c203 h z u154
  let u130 : (A s 130) := Classical.byContradiction (fun z => c790 h z u152)
  let u129 : (¬ A s 129) := fun z => c171 h z u130
  let u131 : (¬ A s 131) := fun z => c172 h u130 z
  let u85 : (A s 85) := Classical.byContradiction (fun z => c772 h z u107 u129)
  let u109 : (A s 109) := Classical.byContradiction (fun z => c806 h z u131 u153 u175)
  let u86 : (¬ A s 86) := fun z => c113 h u85 z
  let u108 : (¬ A s 108) := fun z => c143 h z u109
  c788 h u86 u108
theorem c996 : (¬ A s 80) → False :=
  fun x0 =>
  let u173 : (¬ A s 173) := fun z => c967 h z
  let u235 : (¬ A s 235) := fun z => c981 h z
  let u191 : (¬ A s 191) := fun z => c963 h z
  let u147 : (¬ A s 147) := fun z => c960 h z
  let u146 : (¬ A s 146) := fun z => c959 h z
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u217 : (¬ A s 217) := fun z => c975 h z x0
  let u195 : (A s 195) := Classical.byContradiction (fun z => c776 h u173 z u217)
  let u194 : (¬ A s 194) := fun z => c257 h z u195
  let u82 : (A s 82) := Classical.byContradiction (fun z => c976 h z u194)
  let u81 : (¬ A s 81) := fun z => c108 h z u82
  let u103 : (¬ A s 103) := fun z => c977 h z x0
  let u125 : (¬ A s 125) := fun z => c979 h z x0
  let u322 : (A s 322) := Classical.byContradiction (fun z => c985 h z x0)
  let u309 : (¬ A s 309) := fun z => c408 h z u322
  let u313 : (¬ A s 313) := fun z => c409 h z u322
  let u323 : (¬ A s 323) := fun z => c425 h u322 z
  let u324 : (¬ A s 324) := fun z => c426 h u322 z
  let u302 : (A s 302) := Classical.byContradiction (fun z => c736 h z u324)
  let u300 : (¬ A s 300) := fun z => c397 h z u302
  let u301 : (¬ A s 301) := fun z => c398 h z u302
  let u256 : (¬ A s 256) := fun z => c991 h z x0
  let u258 : (A s 258) := Classical.byContradiction (fun z => c980 h z u256 u217)
  let u257 : (¬ A s 257) := fun z => c340 h z u258
  let u214 : (¬ A s 214) := fun z => c995 h z x0
  let u236 : (A s 236) := Classical.byContradiction (fun z => c732 h u214 z)
  let u234 : (¬ A s 234) := fun z => c310 h z u236
  let u212 : (A s 212) := Classical.byContradiction (fun z => c709 h u190 z u234 u256)
  let u278 : (A s 278) := Classical.byContradiction (fun z => c711 h u234 u256 z u300)
  let u199 : (¬ A s 199) := fun z => c263 h z u212
  let u213 : (¬ A s 213) := fun z => c280 h u212 z
  let u265 : (¬ A s 265) := fun z => c350 h z u278
  let u269 : (¬ A s 269) := fun z => c351 h z u278
  let u279 : (¬ A s 279) := fun z => c367 h u278 z
  let u287 : (A s 287) := Classical.byContradiction (fun z => c535 h u265 z u309)
  let u169 : (A s 169) := Classical.byContradiction (fun z => c719 h u81 u103 u125 u147 z u191 u213 u235 u257 u279 u301 u323)
  let u291 : (¬ A s 291) := fun z => c378 h u287 z
  let u168 : (¬ A s 168) := fun z => c222 h z u169
  let u247 : (A s 247) := Classical.byContradiction (fun z => c589 h z u269 u291 u313)
  let u335 : (A s 335) := Classical.byContradiction (fun z => c590 h u269 u291 u313 z)
  let u124 : (A s 124) := Classical.byContradiction (fun z => c706 h z u146 u168 u190)
  let u243 : (¬ A s 243) := fun z => c320 h z u247
  let u249 : (¬ A s 249) := fun z => c328 h u247 z
  let u331 : (¬ A s 331) := fun z => c436 h z u335
  let u337 : (¬ A s 337) := fun z => c444 h u335 z
  let u115 : (¬ A s 115) := fun z => c148 h z u124
  let u221 : (A s 221) := Classical.byContradiction (fun z => c532 h u199 z u243)
  let u227 : (A s 227) := Classical.byContradiction (fun z => c610 h z u249)
  let u271 : (A s 271) := Classical.byContradiction (fun z => c611 h u249 z)
  let u353 : (A s 353) := Classical.byContradiction (fun z => c537 h u309 u331 z)
  let u315 : (A s 315) := Classical.byContradiction (fun z => c614 h z u337)
  let u359 : (A s 359) := Classical.byContradiction (fun z => c615 h u337 z)
  let u222 : (¬ A s 222) := fun z => c294 h u221 z
  let u228 : (¬ A s 228) := fun z => c301 h u227 z
  let u272 : (¬ A s 272) := fun z => c359 h u271 z
  let u354 : (¬ A s 354) := fun z => c468 h u353 z
  let u316 : (¬ A s 316) := fun z => c417 h u315 z
  let u360 : (¬ A s 360) := fun z => c475 h u359 z
  let u294 : (A s 294) := Classical.byContradiction (fun z => c629 h u272 z u316)
  let u338 : (A s 338) := Classical.byContradiction (fun z => c631 h u316 z u360)
  let u295 : (¬ A s 295) := fun z => c389 h u294 z
  let u296 : (¬ A s 296) := fun z => c390 h u294 z
  let u340 : (¬ A s 340) := fun z => c448 h u338 z
  let u318 : (A s 318) := Classical.byContradiction (fun z => c659 h u296 z u340)
  let u317 : (¬ A s 317) := fun z => c420 h z u318
  let u133 : (A s 133) := Classical.byContradiction (fun z => c878 h u243 u265 u199 z u354)
  let u205 : (A s 205) := Classical.byContradiction (fun z => c832 h z u272 u295 u317 u296)
  let u137 : (¬ A s 137) := fun z => c175 h u133 z
  let u134 : (¬ A s 134) := fun z => c178 h u133 z
  let u206 : (¬ A s 206) := fun z => c272 h u205 z
  let u112 : (A s 112) := Classical.byContradiction (fun z => c544 h z u134)
  let u184 : (A s 184) := Classical.byContradiction (fun z => c625 h z u206 u228)
  let u183 : (¬ A s 183) := fun z => c243 h z u184
  let u200 : (A s 200) := Classical.byContradiction (fun z => c548 h z u222)
  let u156 : (A s 156) := Classical.byContradiction (fun z => c545 h u134 z)
  let u89 : (A s 89) := Classical.byContradiction (fun z => c994 h u200 z u112 u156 x0)
  let u161 : (A s 161) := Classical.byContradiction (fun z => c607 h z u183)
  let u93 : (¬ A s 93) := fun z => c117 h u89 z
  let u159 : (¬ A s 159) := fun z => c212 h z u161
  c582 h u93 u115 u137 u159
theorem c1000 : (A s 82) → False :=
  fun x0 =>
  let u80 : (A s 80) := Classical.byContradiction (fun z => c996 h z)
  c107 h u80 x0
theorem c1001 : (¬ A s 60) → False :=
  fun x0 =>
  let u82 : (¬ A s 82) := fun z => c1000 h z
  c725 h x0 u82
theorem c1002 : (¬ A s 104) → False :=
  fun x0 =>
  let u82 : (¬ A s 82) := fun z => c1000 h z
  c726 h u82 x0
theorem c1003 : (¬ A s 194) → False :=
  fun x0 =>
  let u82 : (¬ A s 82) := fun z => c1000 h z
  c976 h u82 x0
theorem c1006 : (A s 61) → False :=
  fun x0 =>
  let u60 : (A s 60) := Classical.byContradiction (fun z => c1001 h z)
  c80 h u60 x0
theorem c1009 : (A s 105) → False :=
  fun x0 =>
  let u104 : (A s 104) := Classical.byContradiction (fun z => c1002 h z)
  c138 h u104 x0
theorem c1010 : (A s 195) → False :=
  fun x0 =>
  let u194 : (A s 194) := Classical.byContradiction (fun z => c1003 h z)
  c257 h u194 x0
theorem c1011 : (¬ A s 127) → False :=
  fun x0 =>
  let u105 : (¬ A s 105) := fun z => c1009 h z
  let u149 : (¬ A s 149) := fun z => c961 h z
  c744 h u105 x0 u149
theorem c1012 : (¬ A s 83) → False :=
  fun x0 =>
  let u105 : (¬ A s 105) := fun z => c1009 h z
  let u61 : (¬ A s 61) := fun z => c1006 h z
  c742 h u61 x0 u105
theorem c1013 : (¬ A s 217) → False :=
  fun x0 =>
  let u195 : (¬ A s 195) := fun z => c1010 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  c776 h u173 u195 x0
theorem c1014 : (¬ A s 151) → False :=
  fun x0 =>
  let u195 : (¬ A s 195) := fun z => c1010 h z
  let u173 : (¬ A s 173) := fun z => c967 h z
  c775 h x0 u173 u195
theorem c1016 : (A s 128) → False :=
  fun x0 =>
  let u127 : (A s 127) := Classical.byContradiction (fun z => c1011 h z)
  c168 h u127 x0
theorem c1017 : (A s 129) → False :=
  fun x0 =>
  let u127 : (A s 127) := Classical.byContradiction (fun z => c1011 h z)
  c169 h u127 x0
theorem c1018 : (A s 84) → False :=
  fun x0 =>
  let u83 : (A s 83) := Classical.byContradiction (fun z => c1012 h z)
  c110 h u83 x0
theorem c1019 : (A s 85) → False :=
  fun x0 =>
  let u83 : (A s 83) := Classical.byContradiction (fun z => c1012 h z)
  c111 h u83 x0
theorem c1020 : (A s 215) → False :=
  fun x0 =>
  let u217 : (A s 217) := Classical.byContradiction (fun z => c1013 h z)
  c285 h x0 u217
theorem c1022 : (A s 218) → False :=
  fun x0 =>
  let u217 : (A s 217) := Classical.byContradiction (fun z => c1013 h z)
  c287 h u217 x0
theorem c1023 : (¬ A s 324) → False :=
  fun x0 =>
  let u217 : (A s 217) := Classical.byContradiction (fun z => c1013 h z)
  c972 h x0 u217
theorem c1024 : (A s 150) → False :=
  fun x0 =>
  let u151 : (A s 151) := Classical.byContradiction (fun z => c1014 h z)
  c199 h x0 u151
theorem c1025 : (A s 152) → False :=
  fun x0 =>
  let u151 : (A s 151) := Classical.byContradiction (fun z => c1014 h z)
  c200 h u151 x0
theorem c1026 : (¬ A s 107) → False :=
  fun x0 =>
  let u85 : (¬ A s 85) := fun z => c1019 h z
  let u129 : (¬ A s 129) := fun z => c1017 h z
  c772 h u85 x0 u129
theorem c1027 : (A s 132) → False :=
  fun x0 =>
  let u215 : (¬ A s 215) := fun z => c1020 h z
  c859 h x0 u215
theorem c1028 : (¬ A s 237) → False :=
  fun x0 =>
  let u215 : (¬ A s 215) := fun z => c1020 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  c748 h u193 u215 x0
theorem c1029 : (¬ A s 196) → False :=
  fun x0 =>
  let u218 : (¬ A s 218) := fun z => c1022 h z
  c793 h x0 u218
theorem c1030 : (¬ A s 240) → False :=
  fun x0 =>
  let u218 : (¬ A s 218) := fun z => c1022 h z
  c794 h u218 x0
theorem c1031 : (A s 322) → False :=
  fun x0 =>
  let u324 : (A s 324) := Classical.byContradiction (fun z => c1023 h z)
  c426 h x0 u324
theorem c1033 : (A s 325) → False :=
  fun x0 =>
  let u324 : (A s 324) := Classical.byContradiction (fun z => c1023 h z)
  c428 h u324 x0
theorem c1034 : (¬ A s 130) → False :=
  fun x0 =>
  let u152 : (¬ A s 152) := fun z => c1025 h z
  c790 h x0 u152
theorem c1035 : (¬ A s 174) → False :=
  fun x0 =>
  let u152 : (¬ A s 152) := fun z => c1025 h z
  c791 h u152 x0
theorem c1036 : (A s 106) → False :=
  fun x0 =>
  let u107 : (A s 107) := Classical.byContradiction (fun z => c1026 h z)
  c141 h x0 u107
theorem c1037 : (A s 108) → False :=
  fun x0 =>
  let u107 : (A s 107) := Classical.byContradiction (fun z => c1026 h z)
  c142 h u107 x0
theorem c1038 : (A s 236) → False :=
  fun x0 =>
  let u237 : (A s 237) := Classical.byContradiction (fun z => c1028 h z)
  c312 h x0 u237
theorem c1041 : (A s 197) → False :=
  fun x0 =>
  let u196 : (A s 196) := Classical.byContradiction (fun z => c1029 h z)
  c259 h u196 x0
theorem c1042 : (A s 198) → False :=
  fun x0 =>
  let u196 : (A s 196) := Classical.byContradiction (fun z => c1029 h z)
  c260 h u196 x0
theorem c1043 : (A s 241) → False :=
  fun x0 =>
  let u240 : (A s 240) := Classical.byContradiction (fun z => c1030 h z)
  c317 h u240 x0
theorem c1044 : (A s 242) → False :=
  fun x0 =>
  let u240 : (A s 240) := Classical.byContradiction (fun z => c1030 h z)
  c318 h u240 x0
theorem c1045 : (A s 131) → False :=
  fun x0 =>
  let u130 : (A s 130) := Classical.byContradiction (fun z => c1034 h z)
  c172 h u130 x0
theorem c1046 : (A s 175) → False :=
  fun x0 =>
  let u174 : (A s 174) := Classical.byContradiction (fun z => c1035 h z)
  c230 h u174 x0
theorem c1047 : (A s 176) → False :=
  fun x0 =>
  let u174 : (A s 174) := Classical.byContradiction (fun z => c1035 h z)
  c231 h u174 x0
theorem c1048 : (¬ A s 62) → False :=
  fun x0 =>
  let u106 : (¬ A s 106) := fun z => c1036 h z
  let u150 : (¬ A s 150) := fun z => c1024 h z
  let u172 : (¬ A s 172) := fun z => c966 h z
  let u128 : (¬ A s 128) := fun z => c1016 h z
  let u84 : (¬ A s 84) := fun z => c1018 h z
  c758 h x0 u84 u106 u128 u150 u172
theorem c1049 : (¬ A s 86) → False :=
  fun x0 =>
  let u108 : (¬ A s 108) := fun z => c1037 h z
  c788 h x0 u108
theorem c1050 : (¬ A s 214) → False :=
  fun x0 =>
  let u236 : (¬ A s 236) := fun z => c1038 h z
  c732 h x0 u236
theorem c1051 : (¬ A s 258) → False :=
  fun x0 =>
  let u236 : (¬ A s 236) := fun z => c1038 h z
  c733 h u236 x0
theorem c1052 : (¬ A s 153) → False :=
  fun x0 =>
  let u197 : (¬ A s 197) := fun z => c1041 h z
  let u131 : (¬ A s 131) := fun z => c1045 h z
  let u175 : (¬ A s 175) := fun z => c1046 h z
  c807 h u131 x0 u175 u197
theorem c1053 : (¬ A s 219) → False :=
  fun x0 =>
  let u241 : (¬ A s 241) := fun z => c1043 h z
  let u175 : (¬ A s 175) := fun z => c1046 h z
  let u197 : (¬ A s 197) := fun z => c1041 h z
  c809 h u175 u197 x0 u241
theorem c1054 : (A s 63) → False :=
  fun x0 =>
  let u62 : (A s 62) := Classical.byContradiction (fun z => c1048 h z)
  c83 h u62 x0
theorem c1055 : (A s 87) → False :=
  fun x0 =>
  let u86 : (A s 86) := Classical.byContradiction (fun z => c1049 h z)
  c114 h u86 x0
theorem c1056 : (A s 88) → False :=
  fun x0 =>
  let u86 : (A s 86) := Classical.byContradiction (fun z => c1049 h z)
  c115 h u86 x0
theorem c1057 : (A s 212) → False :=
  fun x0 =>
  let u214 : (A s 214) := Classical.byContradiction (fun z => c1050 h z)
  c281 h x0 u214
theorem c1059 : (¬ A s 234) → False :=
  fun x0 =>
  let u214 : (A s 214) := Classical.byContradiction (fun z => c1050 h z)
  let u190 : (¬ A s 190) := fun z => c962 h z
  let u193 : (¬ A s 193) := fun z => c964 h z
  c887 h u214 u193 u190 x0
theorem c1061 : (A s 256) → False :=
  fun x0 =>
  let u258 : (A s 258) := Classical.byContradiction (fun z => c1051 h z)
  c339 h x0 u258
theorem c1064 : (A s 154) → False :=
  fun x0 =>
  let u153 : (A s 153) := Classical.byContradiction (fun z => c1052 h z)
  c203 h u153 x0
theorem c1065 : (A s 220) → False :=
  fun x0 =>
  let u219 : (A s 219) := Classical.byContradiction (fun z => c1053 h z)
  c290 h u219 x0
theorem c1066 : (¬ A s 41) → False :=
  fun x0 =>
  let u63 : (¬ A s 63) := fun z => c1054 h z
  let u85 : (¬ A s 85) := fun z => c1019 h z
  c770 h x0 u63 u85
theorem c1067 : (¬ A s 168) → False :=
  fun x0 =>
  let u212 : (¬ A s 212) := fun z => c1057 h z
  let u170 : (¬ A s 170) := fun z => c956 h z
  c861 h u170 x0 u212
theorem c1068 : (A s 221) → False :=
  fun x0 =>
  let u234 : (A s 234) := Classical.byContradiction (fun z => c1059 h z)
  c292 h x0 u234
theorem c1069 : (A s 225) → False :=
  fun x0 =>
  let u234 : (A s 234) := Classical.byContradiction (fun z => c1059 h z)
  c293 h x0 u234
theorem c1072 : (A s 42) → False :=
  fun x0 =>
  let u41 : (A s 41) := Classical.byContradiction (fun z => c1066 h z)
  c55 h u41 x0
theorem c1073 : (A s 155) → False :=
  fun x0 =>
  let u168 : (A s 168) := Classical.byContradiction (fun z => c1067 h z)
  c205 h x0 u168
theorem c1074 : (A s 159) → False :=
  fun x0 =>
  let u168 : (A s 168) := Classical.byContradiction (fun z => c1067 h z)
  c206 h x0 u168
theorem c1077 : (¬ A s 20) → False :=
  fun x0 =>
  let u42 : (¬ A s 42) := fun z => c1072 h z
  c785 h x0 u42
theorem c1078 : (¬ A s 64) → False :=
  fun x0 =>
  let u42 : (¬ A s 42) := fun z => c1072 h z
  c786 h u42 x0
theorem c1083 : (A s 21) → False :=
  fun x0 =>
  let u20 : (A s 20) := Classical.byContradiction (fun z => c1077 h z)
  c27 h u20 x0
theorem c1084 : (A s 22) → False :=
  fun x0 =>
  let u20 : (A s 20) := Classical.byContradiction (fun z => c1077 h z)
  c28 h u20 x0
theorem c1085 : (A s 65) → False :=
  fun x0 =>
  let u64 : (A s 64) := Classical.byContradiction (fun z => c1078 h z)
  c85 h u64 x0
theorem c1086 : (A s 66) → False :=
  fun x0 =>
  let u64 : (A s 64) := Classical.byContradiction (fun z => c1078 h z)
  c86 h u64 x0
theorem c1088 : (¬ A s 43) → False :=
  fun x0 =>
  let u21 : (¬ A s 21) := fun z => c1083 h z
  let u65 : (¬ A s 65) := fun z => c1085 h z
  let u87 : (¬ A s 87) := fun z => c1055 h z
  c802 h u21 x0 u65 u87
theorem c1089 : (¬ A s 109) → False :=
  fun x0 =>
  let u65 : (¬ A s 65) := fun z => c1085 h z
  let u87 : (¬ A s 87) := fun z => c1055 h z
  let u131 : (¬ A s 131) := fun z => c1045 h z
  c804 h u65 u87 x0 u131
theorem c1092 : (A s 44) → False :=
  fun x0 =>
  let u43 : (A s 43) := Classical.byContradiction (fun z => c1088 h z)
  c58 h u43 x0
theorem c1093 : (A s 110) → False :=
  fun x0 =>
  let u109 : (A s 109) := Classical.byContradiction (fun z => c1089 h z)
  c145 h u109 x0
theorem c1094 : (¬ A s 264) → False :=
  fun x0 =>
  let u44 : (¬ A s 44) := fun z => c1092 h z
  let u154 : (¬ A s 154) := fun z => c1064 h z
  let u242 : (¬ A s 242) := fun z => c1044 h z
  let u110 : (¬ A s 110) := fun z => c1093 h z
  let u132 : (¬ A s 132) := fun z => c1027 h z
  let u88 : (¬ A s 88) := fun z => c1056 h z
  let u176 : (¬ A s 176) := fun z => c1047 h z
  let u66 : (¬ A s 66) := fun z => c1086 h z
  let u220 : (¬ A s 220) := fun z => c1065 h z
  let u198 : (¬ A s 198) := fun z => c1042 h z
  let u22 : (¬ A s 22) := fun z => c1084 h z
  c817 h u22 u44 u66 u88 u110 u132 u154 u176 u198 u220 u242 x0
theorem c1095 : (A s 262) → False :=
  fun x0 =>
  let u264 : (A s 264) := Classical.byContradiction (fun z => c1094 h z)
  c347 h x0 u264
theorem c1096 : (A s 263) → False :=
  fun x0 =>
  let u264 : (A s 264) := Classical.byContradiction (fun z => c1094 h z)
  c348 h x0 u264
theorem c1097 : (¬ A s 284) → False :=
  fun x0 =>
  let u262 : (¬ A s 262) := fun z => c1095 h z
  c796 h u262 x0
theorem c1098 : (A s 283) → False :=
  fun x0 =>
  let u284 : (A s 284) := Classical.byContradiction (fun z => c1097 h z)
  c374 h x0 u284
theorem c1099 : (A s 285) → False :=
  fun x0 =>
  let u284 : (A s 284) := Classical.byContradiction (fun z => c1097 h z)
  c375 h u284 x0
theorem c1102 : (¬ A s 307) → False :=
  fun x0 =>
  let u285 : (¬ A s 285) := fun z => c1099 h z
  let u241 : (¬ A s 241) := fun z => c1043 h z
  let u263 : (¬ A s 263) := fun z => c1096 h z
  c812 h u241 u263 u285 x0
theorem c1104 : (A s 306) → False :=
  fun x0 =>
  let u307 : (A s 307) := Classical.byContradiction (fun z => c1102 h z)
  c404 h x0 u307
theorem c1106 : (¬ A s 328) → False :=
  fun x0 =>
  let u306 : (¬ A s 306) := fun z => c1104 h z
  c798 h u306 x0
theorem c1107 : (A s 327) → False :=
  fun x0 =>
  let u328 : (A s 328) := Classical.byContradiction (fun z => c1106 h z)
  c432 h x0 u328
theorem c1110 : (¬ A s 305) → False :=
  fun x0 =>
  let u327 : (¬ A s 327) := fun z => c1107 h z
  let u283 : (¬ A s 283) := fun z => c1098 h z
  c781 h u283 x0 u327
theorem c1111 : (A s 303) → False :=
  fun x0 =>
  let u305 : (A s 305) := Classical.byContradiction (fun z => c1110 h z)
  c401 h x0 u305
theorem c1113 : (¬ A s 281) → False :=
  fun x0 =>
  let u303 : (¬ A s 303) := fun z => c1111 h z
  let u325 : (¬ A s 325) := fun z => c1033 h z
  c752 h x0 u303 u325
theorem c1115 : (A s 280) → False :=
  fun x0 =>
  let u281 : (A s 281) := Classical.byContradiction (fun z => c1113 h z)
  c370 h x0 u281
theorem c1120 : (¬ A s 302) → False :=
  fun x0 =>
  let u280 : (¬ A s 280) := fun z => c1115 h z
  c735 h u280 x0
theorem c1124 : (A s 300) → False :=
  fun x0 =>
  let u302 : (A s 302) := Classical.byContradiction (fun z => c1120 h z)
  c397 h x0 u302
theorem c1131 : (¬ A s 278) → False :=
  fun x0 =>
  let u300 : (¬ A s 300) := fun z => c1124 h z
  let u256 : (¬ A s 256) := fun z => c1061 h z
  let u322 : (¬ A s 322) := fun z => c1031 h z
  c712 h u256 x0 u300 u322
theorem c1135 : (A s 265) → False :=
  fun x0 =>
  let u278 : (A s 278) := Classical.byContradiction (fun z => c1131 h z)
  c350 h x0 u278
theorem c1136 : (A s 269) → False :=
  fun x0 =>
  let u278 : (A s 278) := Classical.byContradiction (fun z => c1131 h z)
  c351 h x0 u278
theorem c1146 : (¬ A s 243) → False :=
  fun x0 =>
  let u265 : (¬ A s 265) := fun z => c1135 h z
  let u221 : (¬ A s 221) := fun z => c1068 h z
  c533 h u221 x0 u265
theorem c1149 : (A s 247) → False :=
  fun x0 =>
  let u243 : (A s 243) := Classical.byContradiction (fun z => c1146 h z)
  c320 h u243 x0
theorem c1150 : (A s 244) → False :=
  fun x0 =>
  let u243 : (A s 243) := Classical.byContradiction (fun z => c1146 h z)
  c323 h u243 x0
theorem c1154 : (¬ A s 203) → False :=
  fun x0 =>
  let u247 : (¬ A s 247) := fun z => c1149 h z
  let u269 : (¬ A s 269) := fun z => c1136 h z
  let u225 : (¬ A s 225) := fun z => c1069 h z
  c587 h x0 u225 u247 u269
theorem c1155 : (¬ A s 291) → False :=
  fun x0 =>
  let u247 : (¬ A s 247) := fun z => c1149 h z
  let u269 : (¬ A s 269) := fun z => c1136 h z
  let u225 : (¬ A s 225) := fun z => c1069 h z
  c588 h u225 u247 u269 x0
theorem c1156 : (¬ A s 222) → False :=
  fun x0 =>
  let u244 : (¬ A s 244) := fun z => c1150 h z
  c549 h x0 u244
theorem c1157 : (¬ A s 266) → False :=
  fun x0 =>
  let u244 : (¬ A s 244) := fun z => c1150 h z
  c550 h u244 x0
theorem c1158 : (A s 199) → False :=
  fun x0 =>
  let u203 : (A s 203) := Classical.byContradiction (fun z => c1154 h z)
  c262 h x0 u203
theorem c1160 : (A s 205) → False :=
  fun x0 =>
  let u203 : (A s 203) := Classical.byContradiction (fun z => c1154 h z)
  c270 h u203 x0
theorem c1161 : (A s 287) → False :=
  fun x0 =>
  let u291 : (A s 291) := Classical.byContradiction (fun z => c1155 h z)
  c378 h x0 u291
theorem c1163 : (A s 293) → False :=
  fun x0 =>
  let u291 : (A s 291) := Classical.byContradiction (fun z => c1155 h z)
  c386 h u291 x0
theorem c1164 : (A s 223) → False :=
  fun x0 =>
  let u222 : (A s 222) := Classical.byContradiction (fun z => c1156 h z)
  c295 h u222 x0
theorem c1165 : (A s 224) → False :=
  fun x0 =>
  let u222 : (A s 222) := Classical.byContradiction (fun z => c1156 h z)
  c296 h u222 x0
theorem c1166 : (A s 267) → False :=
  fun x0 =>
  let u266 : (A s 266) := Classical.byContradiction (fun z => c1157 h z)
  c353 h u266 x0
theorem c1167 : (A s 268) → False :=
  fun x0 =>
  let u266 : (A s 266) := Classical.byContradiction (fun z => c1157 h z)
  c354 h u266 x0
theorem c1168 : (¬ A s 177) → False :=
  fun x0 =>
  let u199 : (¬ A s 199) := fun z => c1158 h z
  let u221 : (¬ A s 221) := fun z => c1068 h z
  c531 h x0 u199 u221
theorem c1169 : (¬ A s 183) → False :=
  fun x0 =>
  let u205 : (¬ A s 205) := fun z => c1160 h z
  c608 h x0 u205
theorem c1170 : (¬ A s 227) → False :=
  fun x0 =>
  let u205 : (¬ A s 205) := fun z => c1160 h z
  c609 h u205 x0
theorem c1171 : (¬ A s 288) → False :=
  fun x0 =>
  let u287 : (¬ A s 287) := fun z => c1161 h z
  c948 h x0 u287
theorem c1173 : (¬ A s 309) → False :=
  fun x0 =>
  let u287 : (¬ A s 287) := fun z => c1161 h z
  let u265 : (¬ A s 265) := fun z => c1135 h z
  c535 h u265 u287 x0
theorem c1174 : (¬ A s 271) → False :=
  fun x0 =>
  let u293 : (¬ A s 293) := fun z => c1163 h z
  c612 h x0 u293
theorem c1175 : (¬ A s 315) → False :=
  fun x0 =>
  let u293 : (¬ A s 293) := fun z => c1163 h z
  c613 h u293 x0
theorem c1176 : (A s 180) → False :=
  fun x0 =>
  let u223 : (¬ A s 223) := fun z => c1164 h z
  c945 h x0 u223
theorem c1177 : (A s 181) → False :=
  fun x0 =>
  let u177 : (A s 177) := Classical.byContradiction (fun z => c1168 h z)
  c233 h u177 x0
theorem c1178 : (A s 178) → False :=
  fun x0 =>
  let u177 : (A s 177) := Classical.byContradiction (fun z => c1168 h z)
  c236 h u177 x0
theorem c1180 : (A s 184) → False :=
  fun x0 =>
  let u183 : (A s 183) := Classical.byContradiction (fun z => c1169 h z)
  c243 h u183 x0
theorem c1182 : (A s 228) → False :=
  fun x0 =>
  let u227 : (A s 227) := Classical.byContradiction (fun z => c1170 h z)
  c301 h u227 x0
theorem c1183 : (A s 289) → False :=
  fun x0 =>
  let u288 : (A s 288) := Classical.byContradiction (fun z => c1171 h z)
  c382 h u288 x0
theorem c1184 : (A s 290) → False :=
  fun x0 =>
  let u288 : (A s 288) := Classical.byContradiction (fun z => c1171 h z)
  c383 h u288 x0
theorem c1185 : (A s 310) → False :=
  fun x0 =>
  let u309 : (A s 309) := Classical.byContradiction (fun z => c1173 h z)
  c410 h u309 x0
theorem c1187 : (A s 272) → False :=
  fun x0 =>
  let u271 : (A s 271) := Classical.byContradiction (fun z => c1174 h z)
  c359 h u271 x0
theorem c1189 : (A s 316) → False :=
  fun x0 =>
  let u315 : (A s 315) := Classical.byContradiction (fun z => c1175 h z)
  c417 h u315 x0
theorem c1190 : (¬ A s 156) → False :=
  fun x0 =>
  let u178 : (¬ A s 178) := fun z => c1178 h z
  c546 h x0 u178
theorem c1191 : (¬ A s 200) → False :=
  fun x0 =>
  let u178 : (¬ A s 178) := fun z => c1178 h z
  c547 h u178 x0
theorem c1192 : (¬ A s 206) → False :=
  fun x0 =>
  let u184 : (¬ A s 184) := fun z => c1180 h z
  let u228 : (¬ A s 228) := fun z => c1182 h z
  c625 h u184 x0 u228
theorem c1193 : (¬ A s 245) → False :=
  fun x0 =>
  let u289 : (¬ A s 289) := fun z => c1183 h z
  let u267 : (¬ A s 267) := fun z => c1166 h z
  let u223 : (¬ A s 223) := fun z => c1164 h z
  c566 h u223 x0 u267 u289
theorem c1194 : (¬ A s 332) → False :=
  fun x0 =>
  let u310 : (¬ A s 310) := fun z => c1185 h z
  c553 h u310 x0
theorem c1195 : (¬ A s 250) → False :=
  fun x0 =>
  let u272 : (¬ A s 272) := fun z => c1187 h z
  let u228 : (¬ A s 228) := fun z => c1182 h z
  c627 h u228 x0 u272
theorem c1196 : (¬ A s 294) → False :=
  fun x0 =>
  let u316 : (¬ A s 316) := fun z => c1189 h z
  let u272 : (¬ A s 272) := fun z => c1187 h z
  c629 h u272 x0 u316
theorem c1197 : (A s 157) → False :=
  fun x0 =>
  let u156 : (A s 156) := Classical.byContradiction (fun z => c1190 h z)
  c208 h u156 x0
theorem c1198 : (A s 158) → False :=
  fun x0 =>
  let u156 : (A s 156) := Classical.byContradiction (fun z => c1190 h z)
  c209 h u156 x0
theorem c1200 : (A s 202) → False :=
  fun x0 =>
  let u200 : (A s 200) := Classical.byContradiction (fun z => c1191 h z)
  c267 h u200 x0
theorem c1201 : (A s 207) → False :=
  fun x0 =>
  let u206 : (A s 206) := Classical.byContradiction (fun z => c1192 h z)
  c273 h u206 x0
theorem c1202 : (A s 208) → False :=
  fun x0 =>
  let u206 : (A s 206) := Classical.byContradiction (fun z => c1192 h z)
  c274 h u206 x0
theorem c1203 : (A s 246) → False :=
  fun x0 =>
  let u245 : (A s 245) := Classical.byContradiction (fun z => c1193 h z)
  c326 h u245 x0
theorem c1204 : (A s 333) → False :=
  fun x0 =>
  let u332 : (A s 332) := Classical.byContradiction (fun z => c1194 h z)
  c440 h u332 x0
theorem c1205 : (A s 334) → False :=
  fun x0 =>
  let u332 : (A s 332) := Classical.byContradiction (fun z => c1194 h z)
  c441 h u332 x0
theorem c1207 : (A s 251) → False :=
  fun x0 =>
  let u250 : (A s 250) := Classical.byContradiction (fun z => c1195 h z)
  c331 h u250 x0
theorem c1208 : (A s 252) → False :=
  fun x0 =>
  let u250 : (A s 250) := Classical.byContradiction (fun z => c1195 h z)
  c332 h u250 x0
theorem c1209 : (A s 295) → False :=
  fun x0 =>
  let u294 : (A s 294) := Classical.byContradiction (fun z => c1196 h z)
  c389 h u294 x0
theorem c1210 : (A s 296) → False :=
  fun x0 =>
  let u294 : (A s 294) := Classical.byContradiction (fun z => c1196 h z)
  c390 h u294 x0
theorem c1212 : (¬ A s 230) → False :=
  fun x0 =>
  let u208 : (¬ A s 208) := fun z => c1202 h z
  let u252 : (¬ A s 252) := fun z => c1208 h z
  c655 h u208 x0 u252
theorem c1213 : (¬ A s 311) → False :=
  fun x0 =>
  let u333 : (¬ A s 333) := fun z => c1204 h z
  let u267 : (¬ A s 267) := fun z => c1166 h z
  let u289 : (¬ A s 289) := fun z => c1183 h z
  c568 h u267 u289 x0 u333
theorem c1214 : (¬ A s 274) → False :=
  fun x0 =>
  let u296 : (¬ A s 296) := fun z => c1210 h z
  let u252 : (¬ A s 252) := fun z => c1208 h z
  c657 h u252 x0 u296
theorem c1216 : (A s 229) → False :=
  fun x0 =>
  let u230 : (A s 230) := Classical.byContradiction (fun z => c1212 h z)
  c304 h x0 u230
theorem c1218 : (A s 312) → False :=
  fun x0 =>
  let u311 : (A s 311) := Classical.byContradiction (fun z => c1213 h z)
  c413 h u311 x0
theorem c1219 : (A s 273) → False :=
  fun x0 =>
  let u274 : (A s 274) := Classical.byContradiction (fun z => c1214 h z)
  c362 h x0 u274
theorem c1222 : (¬ A s 185) → False :=
  fun x0 =>
  let u229 : (¬ A s 229) := fun z => c1216 h z
  let u273 : (¬ A s 273) := fun z => c1219 h z
  let u207 : (¬ A s 207) := fun z => c1201 h z
  let u251 : (¬ A s 251) := fun z => c1207 h z
  let u295 : (¬ A s 295) := fun z => c1209 h z
  c641 h x0 u207 u229 u251 u273 u295
theorem c1227 : (A s 186) → False :=
  fun x0 =>
  let u185 : (A s 185) := Classical.byContradiction (fun z => c1222 h z)
  c246 h u185 x0
theorem c1237 : (¬ A s 164) → False :=
  fun x0 =>
  let u186 : (¬ A s 186) := fun z => c1227 h z
  let u208 : (¬ A s 208) := fun z => c1202 h z
  c653 h x0 u186 u208
theorem c1241 : (A s 162) → False :=
  fun x0 =>
  let u164 : (A s 164) := Classical.byContradiction (fun z => c1237 h z)
  c216 h x0 u164
theorem c1251 : (¬ A s 140) → False :=
  fun x0 =>
  let u162 : (¬ A s 162) := fun z => c1241 h z
  let u184 : (¬ A s 184) := fun z => c1180 h z
  c623 h x0 u162 u184
theorem c1258 : (A s 139) → False :=
  fun x0 =>
  let u140 : (A s 140) := Classical.byContradiction (fun z => c1251 h z)
  c185 h x0 u140
theorem c1271 : (¬ A s 117) → False :=
  fun x0 =>
  let u139 : (¬ A s 139) := fun z => c1258 h z
  c605 h x0 u139
theorem c1276 : (A s 115) → False :=
  fun x0 =>
  let u117 : (A s 117) := Classical.byContradiction (fun z => c1271 h z)
  c154 h x0 u117
theorem c1284 : (¬ A s 137) → False :=
  fun x0 =>
  let u115 : (¬ A s 115) := fun z => c1276 h z
  let u181 : (¬ A s 181) := fun z => c1177 h z
  let u159 : (¬ A s 159) := fun z => c1074 h z
  c583 h u115 x0 u159 u181
theorem c1288 : (A s 133) → False :=
  fun x0 =>
  let u137 : (A s 137) := Classical.byContradiction (fun z => c1284 h z)
  c175 h x0 u137
theorem c1296 : (¬ A s 111) → False :=
  fun x0 =>
  let u133 : (¬ A s 133) := fun z => c1288 h z
  let u155 : (¬ A s 155) := fun z => c1073 h z
  c528 h x0 u133 u155
theorem c1299 : (A s 112) → False :=
  fun x0 =>
  let u111 : (A s 111) := Classical.byContradiction (fun z => c1296 h z)
  c149 h u111 x0
theorem c1305 : (¬ A s 90) → False :=
  fun x0 =>
  let u112 : (¬ A s 112) := fun z => c1299 h z
  c543 h x0 u112
theorem c1306 : (¬ A s 134) → False :=
  fun x0 =>
  let u112 : (¬ A s 112) := fun z => c1299 h z
  c544 h u112 x0
theorem c1310 : (A s 91) → False :=
  fun x0 =>
  let u90 : (A s 90) := Classical.byContradiction (fun z => c1305 h z)
  c121 h u90 x0
theorem c1311 : (A s 92) → False :=
  fun x0 =>
  let u90 : (A s 90) := Classical.byContradiction (fun z => c1305 h z)
  c122 h u90 x0
theorem c1312 : (A s 135) → False :=
  fun x0 =>
  let u134 : (A s 134) := Classical.byContradiction (fun z => c1306 h z)
  c179 h u134 x0
theorem c1313 : (A s 136) → False :=
  fun x0 =>
  let u134 : (A s 134) := Classical.byContradiction (fun z => c1306 h z)
  c180 h u134 x0
theorem c1318 : (¬ A s 113) → False :=
  fun x0 =>
  let u135 : (¬ A s 135) := fun z => c1312 h z
  let u157 : (¬ A s 157) := fun z => c1197 h z
  let u91 : (¬ A s 91) := fun z => c1310 h z
  c560 h u91 x0 u135 u157
theorem c1319 : (¬ A s 114) → False :=
  fun x0 =>
  let u136 : (¬ A s 136) := fun z => c1313 h z
  let u246 : (¬ A s 246) := fun z => c1203 h z
  let u158 : (¬ A s 158) := fun z => c1198 h z
  let u334 : (¬ A s 334) := fun z => c1205 h z
  let u290 : (¬ A s 290) := fun z => c1184 h z
  let u92 : (¬ A s 92) := fun z => c1311 h z
  let u268 : (¬ A s 268) := fun z => c1167 h z
  let u312 : (¬ A s 312) := fun z => c1218 h z
  let u180 : (¬ A s 180) := fun z => c1176 h z
  let u202 : (¬ A s 202) := fun z => c1200 h z
  let u224 : (¬ A s 224) := fun z => c1165 h z
  c575 h u92 x0 u136 u158 u180 u202 u224 u246 u268 u290 u312 u334
theorem c1324 : False :=
  let u113 : (A s 113) := Classical.byContradiction (fun z => c1318 h z)
  let u114 : (A s 114) := Classical.byContradiction (fun z => c1319 h z)
  c152 h u113 u114
end
theorem no18 (s : Schedule) : ¬ Legal 18 s := fun legal => c1324 legal
theorem noInfinite (s : Schedule) : ¬ Always s := by
  intro h
  exact no18 s ⟨fun t => h.1 t, fun t e _ => h.2 t e⟩
theorem noPeriodic (L : Nat) (pos : 0 < L) (cycle : Fin L → Edge → Prop) :
    ¬ Always (fun t => cycle ⟨t % L, Nat.mod_lt _ pos⟩) :=
  noInfinite _
#print axioms no18
#print axioms noInfinite
#print axioms noPeriodic
def days17 : List Nat := [558354,2394693,599170,1348165,689298,600642,1344837,607378,1346121,599202,690757,1344658,599362,2394693,607378,1348169,664610]
def shown (t : Nat) (e : Edge) : Prop := days17[t]!.testBit e.val = true
theorem yes17 : Legal 17 shown := by
  constructor
  · change ∀ (t : Fin 17) (e f : Edge), clash e f = true → days17[t.val]!.testBit e.val = true → days17[t.val]!.testBit f.val = true → False
    decide
  · change ∀ (t : Fin 17) (e : Edge), t.val + period e ≤ 17 → ∃ k : Fin (period e), days17[t.val + k.val]!.testBit e.val = true
    decide
def edges := List.finRange 22
def atV (v : Nat) := edges.filter (fun e => inc e v)
def load12 (v : Nat) := ((atV v).map (fun e => 12 / period e)).sum
theorem rootOrder : ∀ e : Edge, parent e < child e := by decide
theorem periodsDivide : ∀ e : Edge, 0 < period e ∧ (12 / period e) * period e = 12 := by decide
theorem degrees : ∀ v : Fin 23, (atV v).length ≤ 3 := by decide
theorem localLoads : (∀ v : Fin 23, load12 v ≤ 10) ∧ load12 0 = 10 := by decide
def colors : List (List Edge) := [[0,2,5,7,10,14,16,19],[0,2,6,8,10,15,17,19],[0,2,6,8,10,15,17,19],[0,3,6,9,11,15,18,20],[1,4,7,10,15,18,20],[1,4,7,10,15,18,20],[1,4,7,10,15,18,21],[1,6,9,11,13,16,19],[1,6,9,11,13,16,19],[1,6,9,12,13,16,19]]
theorem colorCertificate : colors.length = 10 ∧
    (∀ m ∈ colors, ∀ e ∈ m, ∀ f ∈ m, clash e f = false) ∧
    (∀ m ∈ colors, ∀ e : Edge, e ∈ m ∨ (m.any (fun f => clash e f)) = true) ∧
    (∀ e : Edge, (colors.filter (fun m => m.contains e)).length * period e = 12) := by decide
#print axioms yes17
#print axioms rootOrder
#print axioms periodsDivide
#print axioms degrees
#print axioms localLoads
#print axioms colorCertificate
inductive TreeOn : Nat → List (Nat × Nat) → Prop where
  | root : TreeOn 1 []
  | leaf {n u rest} : TreeOn n rest → u < n → TreeOn (n+1) ((u,n)::rest)
def pairs : List (Nat × Nat) := (edges.map fun e => (parent e, child e)).reverse
theorem literalTree : TreeOn 23 pairs := by
  repeat' first | apply TreeOn.leaf | exact TreeOn.root | decide
theorem restriction {a b : Nat} {s : Schedule} (hab : a ≤ b) (v : Legal b s) : Legal a s where
  matching t := v.matching ⟨t.val, Nat.lt_of_lt_of_le t.isLt hab⟩
  cover t e ht := v.cover ⟨t.val, Nat.lt_of_lt_of_le t.isLt hab⟩ e (Nat.le_trans ht hab)
theorem exactHorizon (n : Nat) : (∃ s, Legal n s) ↔ n ≤ 17 := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases hn : n ≤ 17
    · exact hn
    · exact (no18 s (restriction (by omega) hs)).elim
  · intro hn
    exact ⟨shown, restriction hn yes17⟩
def AlwaysZ (s : Int → Edge → Prop) : Prop :=
  (∀ t e f, clash e f → s t e → s t f → False) ∧
  (∀ t e, ∃ k : Fin (period e), s (t + (k.val : Int)) e)
theorem noBiInfinite (s : Int → Edge → Prop) : ¬ AlwaysZ s := by
  intro h
  apply noInfinite (fun t e => s t e)
  constructor
  · intro t; exact h.1 t
  · intro t e
    obtain ⟨k,hk⟩ := h.2 t e
    exact ⟨k, by simpa using hk⟩
def phase (L : Nat) (pos : 0 < L) (t : Int) : Fin L :=
  ⟨(t % (L : Int)).toNat, by
    have hp : (0 : Int) < (L : Int) := by omega
    have ha := Int.emod_nonneg t (show (L : Int) ≠ 0 by omega)
    have hb := Int.emod_lt_of_pos t hp
    omega⟩
theorem noPeriodicZ (L : Nat) (pos : 0 < L) (cycle : Fin L → Edge → Prop) :
    ¬ AlwaysZ (fun t => cycle (phase L pos t)) := noBiInfinite _
#print axioms literalTree
#print axioms exactHorizon
#print axioms noPeriodicZ
noncomputable section
def allEdges : List Edge := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
theorem enumerates : allEdges = List.finRange 22 := by decide
def total (z : Edge → ℝ) := (allEdges.map z).sum
def Weight (z : Edge → ℝ) := total z = 1 ∧ ∀ e, 0 ≤ z e
def score (z : Edge → ℝ) (m : List Edge) := (m.map (fun e => z e * (period e : ℝ))).sum
def Matching (m : List Edge) := ∀ v : Fin 23, (m.filter (fun e => inc e v)).length ≤ 1
def Maximal (m : List Edge) : Prop := Matching m ∧ ∀ e : Edge, e ∈ m ∨ (m.any (fun f => clash e f)) = true
def col (i : Fin 10) := colors[i.val]!
theorem allMaximal : ∀ i, Maximal (col i) := by unfold Maximal Matching; decide
theorem average (z : Edge → ℝ) : (score z (col 0) + (score z (col 1) + (score z (col 2) + (score z (col 3) + (score z (col 4) + (score z (col 5) + (score z (col 6) + (score z (col 7) + (score z (col 8) + (score z (col 9) + 0)))))))))) = 12 * total z := by
  change ((z 0 * 3 + (z 2 * 4 + (z 5 * 12 + (z 7 * 3 + (z 10 * 2 + (z 14 * 12 + (z 16 * 3 + (z 19 * 2 + 0)))))))) + ((z 0 * 3 + (z 2 * 4 + (z 6 * 2 + (z 8 * 6 + (z 10 * 2 + (z 15 * 2 + (z 17 * 6 + (z 19 * 2 + 0)))))))) + ((z 0 * 3 + (z 2 * 4 + (z 6 * 2 + (z 8 * 6 + (z 10 * 2 + (z 15 * 2 + (z 17 * 6 + (z 19 * 2 + 0)))))))) + ((z 0 * 3 + (z 3 * 12 + (z 6 * 2 + (z 9 * 3 + (z 11 * 4 + (z 15 * 2 + (z 18 * 3 + (z 20 * 4 + 0)))))))) + ((z 1 * 2 + (z 4 * 4 + (z 7 * 3 + (z 10 * 2 + (z 15 * 2 + (z 18 * 3 + (z 20 * 4 + 0))))))) + ((z 1 * 2 + (z 4 * 4 + (z 7 * 3 + (z 10 * 2 + (z 15 * 2 + (z 18 * 3 + (z 20 * 4 + 0))))))) + ((z 1 * 2 + (z 4 * 4 + (z 7 * 3 + (z 10 * 2 + (z 15 * 2 + (z 18 * 3 + (z 21 * 12 + 0))))))) + ((z 1 * 2 + (z 6 * 2 + (z 9 * 3 + (z 11 * 4 + (z 13 * 4 + (z 16 * 3 + (z 19 * 2 + 0))))))) + ((z 1 * 2 + (z 6 * 2 + (z 9 * 3 + (z 11 * 4 + (z 13 * 4 + (z 16 * 3 + (z 19 * 2 + 0))))))) + ((z 1 * 2 + (z 6 * 2 + (z 9 * 3 + (z 12 * 12 + (z 13 * 4 + (z 16 * 3 + (z 19 * 2 + 0))))))) + 0)))))))))) = 12 * (z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + (z 7 + (z 8 + (z 9 + (z 10 + (z 11 + (z 12 + (z 13 + (z 14 + (z 15 + (z 16 + (z 17 + (z 18 + (z 19 + (z 20 + (z 21 + 0))))))))))))))))))))))
  ring
theorem largeScore {z : Edge → ℝ} (hz : Weight z) :
    ∃ m, Maximal m ∧ 6/5 ≤ score z m := by
  by_contra h
  have low (i : Fin 10) : score z (col i) < 6/5 := lt_of_not_ge (fun hi => h ⟨_, allMaximal i, hi⟩)
  linarith only [average z, hz.1, low 0, low 1, low 2, low 3, low 4, low 5, low 6, low 7, low 8, low 9]
def rootWeight (e : Edge) : ℝ := if inc e 0 then (6/5) / (period e : ℝ) else 0
theorem normalized : Weight rootWeight := by
  constructor
  · change (((6/5)/3) + (0 + (0 + (0 + (((6/5)/4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (((6/5)/4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))) = (1 : ℝ)
    norm_num
  · intro e; unfold rootWeight; split <;> positivity
theorem rt (e : Edge) : rootWeight e * (period e : ℝ) = (if inc e 0 then 6/5 else 0) := by
  have pos : ∀ f : Edge, period f ≠ 0 := by decide
  have ne : (period e : ℝ) ≠ 0 := by exact_mod_cast (pos e)
  by_cases y : inc e 0 = true <;> simp [rootWeight, y, ne]
theorem rootScore (m : List Edge) : score rootWeight m = (6/5 : ℝ) * ((m.filter (fun e => inc e 0)).length : ℝ) := by
  induction m with
  | nil => simp [score]
  | cons a l ih =>
    change rootWeight a * (period a : ℝ) + score rootWeight l = _
    rw [rt, ih]
    cases h : inc a 0 <;> simp [List.filter_cons, h, mul_add, add_comm]
theorem smallScore {m : List Edge} (hm : Matching m) : score rootWeight m ≤ 6/5 := by
  rw [rootScore]
  have h : (((m.filter (fun e => inc e 0)).length : Nat) : ℝ) ≤ 1 := by exact_mod_cast (hm 0)
  linarith
def DualValue (d : ℝ) : Prop :=
  ∃ z, Weight z ∧ ∃ m, Maximal m ∧ (∀ m', Maximal m' → score z m' ≤ score z m) ∧ d = 1 / score z m
theorem polyDensity : IsGreatest {d : ℝ | DualValue d} (5/6) := by
  constructor
  · obtain ⟨m, hm, h⟩ := largeScore normalized
    have eq : score rootWeight m = 6/5 := le_antisymm (smallScore hm.1) h
    refine ⟨rootWeight, normalized, m, hm, ?_, ?_⟩
    · intro m' hm'; rw [eq]; exact smallScore hm'.1
    · rw [eq]; norm_num
  · rintro d ⟨z, hz, m, _, hmax, rfl⟩
    obtain ⟨k, hk, h⟩ := largeScore hz
    have bound : 6/5 ≤ score z m := le_trans h (hmax k hk)
    have pos : 0 < score z m := by linarith
    apply (div_le_iff₀ pos).2
    linarith
#print axioms enumerates
#print axioms polyDensity
theorem scaleOne (e : Edge) : (1 / (period e : ℝ)) * 12 = ((12 / period e : Nat) : ℝ) := by
  have hp : 0 < (period e : ℝ) := by exact_mod_cast (periodsDivide e).1
  have hw : ((12 / period e : Nat) : ℝ) * (period e : ℝ) = 12 := by exact_mod_cast (periodsDivide e).2
  calc
    _ = 12 / (period e : ℝ) := by ring
    _ = _ := (div_eq_iff (ne_of_gt hp)).2 hw.symm
theorem scaleLoad (m : List Edge) :
    (m.map fun e => 1 / (period e : ℝ)).sum * 12 = (((m.map fun e => 12 / period e).sum : Nat) : ℝ) := by
  induction m with
  | nil => simp
  | cons e rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, scaleOne, ih]
def vertexLoad (v : Fin 23) : ℝ := ((atV v.val).map fun e => 1 / (period e : ℝ)).sum
theorem loadExact : (∀ v : Fin 23, vertexLoad v ≤ 5/6) ∧ vertexLoad 0 = 5/6 := by
  have sc (v : Fin 23) : vertexLoad v * 12 = (load12 v : ℝ) := scaleLoad (atV v.val)
  constructor
  · intro v
    have u : (load12 v : ℝ) ≤ 10 := by exact_mod_cast (localLoads.1 v)
    linarith only [sc v, u]
  · have u : (load12 0 : ℝ) = 10 := by exact_mod_cast localLoads.2
    have k := sc 0
    change vertexLoad 0 * 12 = (load12 0 : ℝ) at k
    linarith only [k, u]
theorem graphCounts : pairs.length = 22 ∧ (atV 0).length = 3 ∧
    (((List.finRange 23).filter fun v => (atV v).length == 1).length = 10) ∧
    (((List.finRange 23).filter fun v => (atV v).length == 2).length = 5) ∧
    (((List.finRange 23).filter fun v => (atV v).length == 3).length = 8) := by decide
#print axioms graphCounts
theorem counterexample : TreeOn 23 pairs ∧ (∀ v : Fin 23, (atV v).length ≤ 3) ∧
    (∀ v : Fin 23, vertexLoad v ≤ 5/6) ∧ vertexLoad 0 = 5/6 ∧
    IsGreatest {d : ℝ | DualValue d} (5/6) ∧
    (∀ n : Nat, (∃ s, Legal n s) ↔ n ≤ 17) ∧
    (∀ (L : Nat) (pos : 0 < L) (cycle : Fin L → Edge → Prop), ¬ AlwaysZ (fun t => cycle (phase L pos t))) :=
  ⟨literalTree, degrees, loadExact.1, loadExact.2, polyDensity, exactHorizon, noPeriodicZ⟩
#print axioms loadExact
#print axioms counterexample
end
end Audit