::: slopquestion
If $n$ is large enough, does $ED(n)=0$? What can be said about $\lim_{n\to\infty} ED(n)/i(n)$?
:::

# Setup

On a finite connected simple graph $G$, a legal solitaire move replaces pegs at two adjacent vertices $x,y$ by a peg at a vacant neighbor $z$ of $y$, with the three vertices distinct. A game starts with exactly one hole. Write $F(G)$ for the maximum size of a reachable terminal independent peg set, and $\alpha(G)$ for the independence number. In particular $F(G)\le\alpha(G)$. Complementing the occupied set and reversing the sequence of moves gives another legal sequence. Thus an independent set $I$ is reachable as a terminal peg set if and only if the configuration with holes exactly $I$ can be reduced to one peg (Theorem 1.1 and Corollary 1.2 in [@br]).

# Nonvanishing

For $m=n-2\ge2$ let $G$ be $K_{2,m}$ with an additional edge $e$ joining the two vertices on the small side. The independent $m$-side has a two-peg complementary configuration; the two adjacent pegs reduce to one in a single jump. Thus $F(G)=m$. On deleting $e$, every maximum independent set of $K_{2,m}$ has an independent complement of size at least two, so $F(G-e)<m$. The exact value $F(K_{2,m})=m-1$ is Theorem 3.3 of [@br]. This extends the first example in their Figure 3 (and is also implied by the later join theorem [@lw]). Hence $ED(n)>0$ for every $n\ge4$.

# A robust common-neighbor condition

#### Lemma.

If every nonempty set of at most four distinct vertices has at least four common neighbors, then $F(G)=\alpha(G)$.

#### Proof.

We reduce the complement of any independent set $I$ of size at least two to one peg. Choose distinct $i,j\in I$, and put $C=N(i)\cap N(j)$. Since $I$ is independent, every vertex of $C$ initially has a peg. Choose $p\in C$ and $q\in C\cap N(p)$; the latter exists by the hypothesis for $\{i,j,p\}$. Choose $x\in C\setminus\{p,q\}$. Jump $p$ over $q$ into $i$ and call the resulting peg the walker. For each remaining occupied vertex of $C$ except $x$, jump the walker over this peg to the other of $i,j$. These successive jumps alternate the walker between $i$ and $j$, clearing all of $C$ except $x$. The walker is now adjacent to $x$.

List all remaining nondistinguished pegs in any order, starting with $b_1=x$, say $b_1,b_2,\ldots,b_t$. At the stage of removing $b_h$, the walker is adjacent to it. For $h<t$, choose the next walker position in $$C\cap N(b_h)\cap N(b_{h+1}),$$ other than $x$ and the present walker position. It exists by applying the hypothesis to $\{i,j,b_h,b_{h+1}\}$. It is a vacant vertex distinct from both the walker and the target: the only possible nondistinguished peg in $C$ is $x$. Jump over $b_h$ to this position. For the last target, use a similarly vacant destination in $C\cap N(b_t)$, excluding $x$ and the present walker position. We finish with exactly one peg. Taking $I$ of maximum size gives $F(G)=\alpha(G)$. When $\alpha(G)=1$, the graph is complete and the same conclusion is immediate. $\square$

# Exponentially small unlabeled proportion

In the labeled random graph $G\sim G(n,1/2)$ the number of common neighbors of a fixed set of $k\le4$ vertices is $\operatorname{Bin}(n-k,2^{-k})$. The probability of fewer than five is at most $5n^4(15/16)^{n-8}$ for sufficiently large $n$. Thus a union bound shows that with probability $1-\exp(-\Omega(n))$ every such nonempty set has at least five common neighbors. Deleting any one edge removes at most one common neighbor for a fixed set. Consequently both $G$ and all $G-e$ satisfy the lemma and are connected. In particular $$F(G-e)=\alpha(G-e)\ \ge\ \alpha(G)=F(G).$$ The labeled proportion of edge-deletion-sensitive graphs is therefore at most $\exp(-c n)$ for some $c>0$.

For completeness, we pass to nonisomorphic graphs directly. Let $N=\binom n2$. For a permutation $\sigma$ of the vertices, let $o(\sigma)$ be its number of orbits on unordered vertex pairs, so $2^{o(\sigma)}$ graphs are fixed by $\sigma$. If $\sigma$ moves $s\ge2$ vertices, at most $\binom{n-s}{2}+s/2$ unordered pairs are fixed: they consist either of two fixed vertices or of a transposition pair. Every nontrivial orbit contains at least two pairs. Therefore $$N-o(\sigma)\ge \frac{s(2n-s-2)}4\ge\frac{s(n-2)}4 .$$ There are at most $n^s$ permutations moving $s$ vertices. It follows that $$\sum_{\sigma\ne1}2^{o(\sigma)-N}
 \le \sum_{s=2}^n\bigl(n\,2^{-(n-2)/4}\bigr)^s
 =\exp(-\Omega(n)).$$ By Burnside's lemma the number of sensitive unlabeled graphs is at most $$\frac{2^N}{n!}\left(\Pr(G\text{ is sensitive})+
                      \sum_{\sigma\ne1}2^{o(\sigma)-N}\right)
 \le \frac{2^N}{n!}\exp(-\Omega(n)),$$ where the displayed exponential notation denotes an upper bound. The total unlabeled count is at least $2^N/n!$, and even if only connected graphs are counted it is at least $(1-\exp(-\Omega(n)))2^N/n!$ by the five-common-neighbor property. Hence in either convention $ED(n)/i(n)$ tends to zero with an exponential upper bound.

This answers the two clauses of question (ii) in [@br]. We do not determine the maximum amount by which deletion of a single edge can lower $F$, their preceding question (i).

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent read the original questions, devised the deterministic common-neighbor reservoir strategy and its random-graph estimate, and checked a direct Burnside bound for unlabeled graphs. The original source and full current problem-catalog exports were screened for prior answers. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the reservoir moves, robustness under every single-edge deletion, and labeled-to-unlabeled exponential bound. No human peer review or formal machine proof is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
