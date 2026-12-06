# Finite parts in the Penney race between 1000 and 0110

## Statement and source

Let $p$ be the probability of a 1 on each independent toss. Put $v=1000$ and $w=0110$. A winning history ends as soon as either target first appears as a contiguous block. In particular, the winning target occurs exactly once, as the suffix, and the other target never occurs. For these distinct words of length four, this is equivalent to requiring the winning suffix and requiring every proper prefix to avoid both targets. The history $1000$ itself wins. Distinct stopped histories define disjoint cylinder events, so finite sums of their word probabilities give their event probabilities. [Drexel, Peng, and Richey, Definition 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=4)

On page 21 the authors ask for two partitions into finite parts and one bijection between their parts that exchanges the two biases. The paragraph introduces one choice of these objects and leaves the bias variable free in its displayed equality. Definition 17 quantifies odd symmetry over the entire interval. Read together, these give the order of quantifiers in local problem 697. The partitions and bijection are chosen first, and the mass equality must then hold for every part and every $0<p<1$. The families of parts may be infinite. As a check on this reading, the two four-bit histories each weigh $1/16$ at $p=1/2$, though their weight functions differ. Numbered Problem 26 itself asks for a classification of pairs. [Finite-parts question, followed by Problem 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=21) · [Definition 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=13) · [Preprint discussion preceding Problem 6.3](https://arxiv.org/html/2409.19195v1#S6)

## Proof

Suppose there were such partitions and a bijection $f$. Let $A$ be the part containing $1000$ and write $B=f(A)$, $m=|B|$. The history $1000$ alone contributes $p(1-p)^3$ to $M_p(A)$. Every history in $B$ ends in $0110$ and therefore has at least two zeros. Under bias $1-p$, each zero contributes a factor $p$. All remaining factors are at most one. Consequently


$$
M_p(A)\ \ge\ p(1-p)^3,\qquad M_{1-p}(B)\ \le\ mp^2.
$$


The fixed finite set $B$ determines the legal bias $p=1/[16(m+1)]$. Then $1-p>1/2$ and $mp<1/16$, so $M_p(A)\ge p/8>mp^2\ge M_{1-p}(B)$. This contradicts the asserted equality.

The minimum exponent gives an independent check. For a nonempty finite set $C$, let $r$ be the least number of ones in any of its words. Dividing $M_p(C)$ by $p^r$ and taking $p\downarrow0$ leaves exactly the number of words attaining $r$. This is positive. The least exponent for $A$ is one, while under the reversed bias the least exponent for $B$ is its minimum number of zeros, at least two.

## Formal scope

The accompanying Lean file is the complete original code block, ending with its axiom query. The type of the main theorem uses sets of finite word sets, nonempty blocks made solely of winning histories, unique coverage of every winner, and an equivalence of block families chosen before the real bias. Its stronger lemma already rules out equality on the entire interval for any finite $A$ containing $1000$ and any finite $B$ made of words ending in $0110$. The formal calculation uses finite sums of real word weights. The identification with Bernoulli cylinder probabilities is given above. The known total winning probability is credited below. The replay log records the compiled target and axiom list.

## Priority check, 30 November 2026

Drexel, Peng, and Richey give the total winning probability $\Pr_p(v\text{ wins})=1-p$ and observe that a length-preserving word bijection would have to match the two length-four histories. Their Proposition 12 also compares leading powers in overlap polynomials to study total win-probability limits. The present obstruction applies to a single pair of finite blocks. [Total probability, p. 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=9) · [Proof of Proposition 12, pp. 13–14](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=13) · [Length-preserving obstruction, p. 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p57/pdf/#page=21)

The method has an explicit antecedent. Akin, Dougherty, Mauldin, and Yingst represent a finite union of Bernoulli cylinders by a partition polynomial. In the proof of Theorem 6.4 they compare a cylinder with $k$ rare symbols to a set requiring at least $k+1$. Cancelling the common factor and evaluating at the endpoint rules out a polynomial identity. Their proof of Theorem 6.2(a) also identifies the coefficients after refining to cylinders of a common length. The application here takes $k=1$ and reverses the bias on the second block. Dababneh, Elmer, and McCulloch counted histories by numbers of heads and tails in a different race, HHH against HTH. [Akin et al., proof of Theorem 6.4](https://sites.cos.unt.edu/~mauldin/papers/no142.pdf#page=45) · [Theorem 6.2(a)](https://sites.cos.unt.edu/~mauldin/papers/no142.pdf#page=44) · [A Golden Penney Game](https://cs.uwaterloo.ca/journals/JIS/VOL24/McCulloch/mcc3.html)

Searches used the title, authors, the two identifiers, both bit strings, their complements, HTTT/THHT, finite parts, odd symmetry, bias reversal, and endpoint arguments for Bernoulli partition polynomials. Crossref returned zero indexed citations for the journal DOI. OpenAlex resolved both the preprint and journal DOI to W4416802214 with zero indexed citations. Semantic Scholar returned empty citing-paper lists for each identifier, and OpenCitations returned an empty list for the journal DOI. I found no earlier explicit refutation for this pair in those searches. These findings leave bibliographic priority open. [Crossref](https://api.crossref.org/works/10.37236/13609) · [OpenAlex](https://api.openalex.org/works/W4416802214) · [Semantic Scholar preprint citations](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2409.19195/citations) · [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.37236/13609)
