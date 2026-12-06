SOLVED

Attaching a path to the middle of $P_9$ can **double the least eventual period** of a connected subtraction game. This gives a negative answer to Dailly’s Open Question 5.2, also posed by Dailly, Moncel and Parreau. [Open Question 5.2](https://daillya.github.io/Summary.pdf#page=49) · [Journal paper, §5](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=32)

Take the allowed deletion sizes $L=\{1,4,5\}$. A move deletes a connected set of an allowed size and leaves a connected graph or the empty graph. Let $S(a,b,k)$ be the tree with one central vertex and three arms containing $a,b,k$ additional vertices. The two Grundy sequences repeat **from index zero**.

| Position | Repeating block, one digit per Grundy value | Least period |
|---|---|---:|
| Path $P_k$, with $P_0$ empty | `01012323` | 8 |
| $S(4,4,k)$, a path attached to the middle of $P_9$ | `1012023013123204` | 16 |

In particular, $S(4,4,16t+1)$ has value $0$, while $S(4,4,16t+9)$ has value $3$, for every $t\ge0$. An eight-step shift changes even the winner arbitrarily far along the sequence.

### Proof

For a digit word $U$, write $U[i]$ for its digit at zero-based index $i\bmod |U|$. Put $p(n)=\texttt{01012323}[n]$. The following formula covers every smaller star needed in the proof. For $0\le a,b\le4$, let $N=1+a+b+k$ and set


$$
s(a,b,k)=
\begin{cases}
\texttt{32101032}[k], &(a,b)=(2,2),\\
\texttt{1012023013123204}[k], &(a,b)=(4,4),\\
p(N), &\text{otherwise}.
\end{cases}
$$



On a path, deleting $d\in L$ leaves $P_{n-d}$ whenever $d\le n$. On a star, a deletion that keeps the center must trim $d$ vertices from the tip of one arm. A deletion that removes the center must leave the empty graph or a terminal segment of one arm, since both sides of the deletion must be connected. Thus the additional option $P_{N-d}$ exists exactly when


$$
0\le N-d\le\max(a,b,k).
$$


Every listed option is attainable.

It suffices to check that the proposed value is the least excluded option value, or *mex*, for $0\le n\le12$ on paths and $0\le k\le20$ on stars. For $n\ge5$, all three path moves exist and their proposed values repeat modulo 8. For $k\ge5$, all three trims of the growing arm exist, and the center-deletion condition simplifies to $1+a+b\le d$. Every proposed option value then repeats modulo 16. The finite checks cover one complete cycle after each threshold. Induction on the number of vertices therefore identifies $p$ and $s$ with the actual Grundy values.

The path block has exactly one cyclic occurrence of the adjacent pair `30`, so every eventual period is divisible by 8. The star block has exactly one `4`, so every eventual period is divisible by 16.

### Reproducible certificate and Lean 4 specification

Lean 4.36.0 checked all 538 finite mex identities with `by decide` and only `Init`. I also checked the displayed star block independently through $k=40$ by enumerating edge cuts of the actual trees. The graph move classification and the induction extending the certificate to all $k$ are proved above.

```lean
import Init

namespace ConnectedSubtraction386

def lengths : List Nat := [1, 4, 5]

def pathVal (n : Nat) : Nat :=
  (#[0,1,0,1,2,3,2,3] : Array Nat).getD (n % 8) 0

def starVal (a b k : Nat) : Nat :=
  if a = 2 ∧ b = 2 then
    (#[3,2,1,0,1,0,3,2] : Array Nat).getD (k % 8) 0
  else if a = 4 ∧ b = 4 then
    (#[1,0,1,2,0,2,3,0,1,3,1,2,3,2,0,4] : Array Nat).getD (k % 16) 0
  else pathVal (1+a+b+k)

def pathOpts (n : Nat) : List Nat :=
  lengths.flatMap fun d => if d ≤ n then [pathVal (n-d)] else []

def starOpts (a b k : Nat) : List Nat :=
  let n := 1+a+b+k
  lengths.flatMap fun d =>
    (if d ≤ a then [starVal (a-d) b k] else []) ++
    (if d ≤ b then [starVal a (b-d) k] else []) ++
    (if d ≤ k then [starVal a b (k-d)] else []) ++
    (if d ≤ n ∧ n-d ≤ max k (max a b) then [pathVal (n-d)] else [])

def isMex (v : Nat) (opts : List Nat) : Bool :=
  !opts.contains v && (List.range v).all (fun i => opts.contains i)

def smallPaths : Bool :=
  (List.range 13).all fun n => isMex (pathVal n) (pathOpts n)

def smallStars : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 21).all fun k => isMex (starVal a b k) (starOpts a b k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finiteCertificate : smallPaths = true ∧ smallStars = true := by decide

#print axioms finiteCertificate

end ConnectedSubtraction386
```

For the full formalization, use position constructors `path n` and `star a b k`, with Grundy values defined by well-founded recursion on vertex count using the moves above. The targets are `g (path n) = pathVal n` for every $n$, and `g (star a b k) = starVal a b k` for $a,b\le4$ and every $k$. With `EP f t := ∃ N, ∀ n ≥ N, f (n+t) = f n`, the exact period conclusions for positive $t$ are `EP (fun n => g (path n)) t ↔ 8 ∣ t` and `EP (fun k => g (star 4 4 k)) t ↔ 16 ∣ t`.

Ho’s Table 1 already gives the ordinary path block. The closest earlier graph counterexample I found is Beaudou et al.’s Observation 24, where a single three-vertex attachment changes an outcome for $L=\{1,2\}$. Searches by question, move set and equivalent path-extension formulation located no earlier resolution of the eventual-period question. [Ho, Table 1](https://arxiv.org/pdf/1202.2986#page=6) · [Beaudou et al., Observation 24](https://arxiv.org/pdf/1612.05772#page=21)
