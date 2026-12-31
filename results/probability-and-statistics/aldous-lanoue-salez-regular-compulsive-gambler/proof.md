# Bipartite Blocks Refute the Compulsive Gambler Conjecture (2014)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

We refute Aldous, Lanoue and Salez's 2014 conjecture that the largest asymptotic density of ultimately solvent agents on connected \(r\)-regular graphs is \(2/r\). By connecting complete bipartite blocks and counting protected vertices of low initial rank, we obtain a normalized limiting lower bound greater than \(2.1356\).

## The question

In the standard compulsive gambler (CG) process, the vertices of a connected simple graph each start with one unit of money. The edges carry independent Poisson meeting processes of rate one. When two solvent vertices meet, one takes their combined fortune, with probabilities proportional to their current fortunes. A vertex that loses its money remains broke. Let \(T\) be the terminal set of solvent vertices, and put \(\rho(G)=\mathbb E|T|/|V(G)|\). Aldous, Lanoue and Salez define
\[
a^*(r)=\sup_{(G_{n,r})}\limsup_{n\to\infty}\rho(G_{n,r}),
\]
where the supremum is over sequences of connected simple \(r\)-regular graphs on \(n\) vertices, at admissible orders \(n>r\) with \(nr\) even. Their Corollary 3.5 gives a density asymptotic to \(2/r\) for locally tree-like graphs. They ask whether this is optimal:

> We conjecture that in fact \(a^*(r)\sim 2/r\) as \(r\to\infty\), in other words that locally tree-like graphs are asymptotically extremal for this problem.

[Aldous–Lanoue–Salez, p. 14 (2014), arXiv:1406.1214v1](https://arxiv.org/pdf/1406.1214v1#page=14), repeated after Proposition 3.2, p. 12 of the [published article](https://doi.org/10.1214/EJP.v20-3582).

**Theorem.** For the standard equal-rate CG process,
\[
\begin{aligned}
 \liminf_{r\to\infty} r a^*(r)&\geq \frac{88606906433}{41489280000}\\
 &=2.135657847834428\ldots\\
 &>2.1356>2.
\end{aligned}
\]
In particular, \(a^*(r)\sim2/r\) is false. We do not determine the optimum, nor address the separate generating-function question of Section 3.2 of the source.

## Protected vertices

A complete bipartite block allows several early-ranked vertices of the same colour to protect later vertices by eliminating their opponents first. We count only such sufficient survival events. Switching one edge per block preserves regularity, and at large degree a fixed prefix of the lowest ranks is unlikely to contain a connector. Its colour word is asymptotically fair. This reduces the problem to finite sums of survival probabilities.

Use the token construction of Aldous, Lanoue and Salez (arXiv v1 Corollary 2.4, p. 9; version of record Corollary 2.5, p. 8). Initially assign a uniformly random permutation of distinct tokens, independently of the meeting clocks. At a meeting of solvent vertices the vertex holding the lower-ranked token wins the two piles. By induction the minimum of any nonempty pile remains its owner's initial token: if \(a\) wins against \(b\), the minimum of the union is the smaller initial token of \(a\). Hence order the vertices by increasing initial rank and orient each graph edge from its lower to its higher endpoint. At the meeting, delete the higher endpoint if the lower endpoint is still present. A deleted vertex never returns; a repeated meeting of an edge already used cannot delete anyone, because the first meeting either eliminated one endpoint or found at least one endpoint broke. We can therefore examine only the independent first meeting clocks in increasing order.

Suppose a vertex \(y\) has the following protection property. For every edge from an earlier vertex \(i\) to \(y\), there is an edge from a known terminal survivor \(a\) to \(i\) whose clock precedes the \(i,y\) clock. Then \(y\) survives. Indeed, \(a\) is still present at its meeting with \(i\), so \(i\) cannot be present when it could delete \(y\).

We apply this to the first \(m\) ranks in a complete bipartite block, assuming none of these vertices is a connector to other blocks. Then every lower-rank neighbour of any chosen vertex is among the first \(m\). Let \(w_0,\dots,w_{m-1}\in\{0,1\}\) record their sides. If the word begins with exactly \(l\) copies of one colour \(c\), the vertices of that run all survive: no lower-ranked opponent can delete them. Call them the roots \(R\).

For a later vertex \(y\) of colour \(c\), require for each earlier opposite vertex \(i\) that the first edge to meet among the \(l\) edges from \(i\) to \(R\) and its edge to \(y\) is one of the edges toward \(R\). Each such race has probability
\[
 q_l=\frac{l}{l+1}.
\]
It ensures \(y\)'s survival by the protection property. For distinct opponents the sets of edges in these races are disjoint, since one endpoint always has the opposite colour and the other has colour \(c\). Thus the races are independent. If there are \(b\) earlier opponents, the sufficient event has probability \(q_l^b\). We call this the baseline event. It is not asserted to be necessary for survival.

To improve the baseline, the same argument permits an additional protected survivor to act as a new root. Suppose the initial run of length \(l\) is followed by \(k\ge1\) opposite vertices \(A\), followed by vertex \(J=l+k\) of colour \(c\). Require that \(J\)'s baseline event holds. Then \(J\) survives. For a further vertex \(y>J\) of colour \(c\), require that every \(i\in A\) meets \(R\) before both its edges to \(J\) and \(y\), and that every opposite vertex between \(J\) and \(y\) first meets a member of \(R\cup\{J\}\) before its edge to \(y\). This again protects \(y\).

Let \(b\) count the opponents strictly between \(J\) and \(y\). Put \(p_l=l/(l+2)\). The improved event has probability \(p_l^kq_{l+1}^b\), since the first \(k\) opponent rows have two blocker edges and the later \(b\) rows have \(l+1\) possible killers.

For the joint baseline event for \(J,y\), combine the two races in each row \(i\in A\): their intersection says that the first edge to meet among its edges to \(R,J,y\) is one toward \(R\). The later opponent rows are separate, so the joint baseline probability is \(p_l^kq_l^b\). This event is contained in the improved event. Subtracting it gives a gain event of probability
\[
 p_l^k(q_{l+1}^b-q_l^b).\tag{1}
\]
On the improved event \(J\)'s baseline event is true, so the gain event is disjoint from the baseline event for \(y\). Both events guarantee survival. All statements apply to a finite prefix, even with arbitrary exterior clocks and ranks.


## Average over finitely many colour positions

Fix an integer \(N\ge0\), and take \(m=N+16\). First consider independent fair bits. We count finitely many positive contributions, using cutoffs sufficient for the required strict improvement. For the baseline retain initial run lengths \(1\le l\le11\). Count the \(l\) root vertices and estimate baseline survival for the \(N\) vertices at positions \(l+1+j\), \(0\le j<N\). Use only those of colour \(c\). For the gain additionally require \(1\le l\le5\), \(1\le k\le4\), and consider the \(N\) positions \(l+k+1+j\). The choice of \(m\) leaves enough positions for every target: even the largest baseline index is at most \(N+11\), and the largest gain index is at most \(N+9\). The initial run and its colour, and, when needed, the first return to that colour, are uniquely determined by the word. Within each family all counted vertices are distinct, roots are strictly earlier than the other targets, and a gain event and baseline event for the same vertex cannot coincide by (1). Thus the sum of the root, baseline, and gain indicators is bounded by the actual number of terminal survivors. This also applies if the two target windows overlap or one ends earlier than the other.

The probability of an initial run of length \(l\), allowing either initial colour, is \(2^{-l}\). Conditional on this run, a prospective baseline target has the required colour with probability \(1/2\), the opposite vertex immediately after the roots contributes a factor \(q_l\), and each of the \(j\) intervening bits contributes in expectation
\[
 t_l=\frac{1+q_l}{2}.
\]
Consequently the finite mean baseline contribution, including roots, is
\[
 B_N=\sum_{l=1}^{11}2^{-l}
 \left(l+\frac{q_l}{2}\sum_{j=0}^{N-1}t_l^j\right).
\]
The two-run prefix (the \(l\) roots, \(k\) opponents, and \(J\) of the root colour) has probability \(2^{-l-k}\). Conditional on it, the target bit again has probability \(1/2\) of matching the roots. Averaging (1) over the intervening \(j\) bits yields
\[
 D_N=\sum_{l=1}^{5}\sum_{k=1}^{4}2^{-l-k}\frac{p_l^k}{2}
          \sum_{j=0}^{N-1}\big(t_{l+1}^j-t_l^j\big).
\]
These are finite sums; in particular no statement about a process on an infinite ranked graph is required.

As \(0<t_l<1\) and \(1/(1-t_l)=2(l+1)\), the geometric series gives
\[
 \lim_{N\to\infty} B_N=\sum_{l=1}^{11}2^{-l}\,2l=\frac{4083}{1024},
 \qquad
 \lim_{N\to\infty} D_N=\sum_{l=1}^{5}\sum_{k=1}^{4}2^{-l-k}\left(\frac{l}{l+2}\right)^k
 =\frac{11783412241}{41489280000}.
\]
The second expression follows because the difference of the two limiting geometric sums is \(2(l+2)-2(l+1)=2\). The sum of these two exact rational numbers is
\[
 C=\frac{88606906433}{20744640000}.
\]
All inequalities and the final finite rational comparison are exact.

## Transfer to connected regular graphs

For degree \(r\ge2\) and \(B\ge3\), arrange \(B\) copies of \(K_{r,r}\) in a circle. In block \(i\), select one edge \(a_i b_i\), delete it, and add \(a_i b_{i+1}\) (cyclic indices). The vertices \(a_i,b_i\) are the connectors. This is a simple connected \(r\)-regular graph of order \(2rB\): every connector loses and gains exactly one incident edge, each complete bipartite block minus one edge remains connected because \(r\ge2\), and the switched edges join consecutive blocks. (The same construction works for \(B=1,2\), but large \(B\) is enough.) This is the bipartite version of the cyclic switching idea in the source Lemma 3.1 (VOR pp. 10–11).

Fix \(N\) and \(m=N+16\) with \(m\le2r\). The first \(m\) local ranks are uniform ordered samples without replacement from the \(2r\) vertices of each block, independently of clocks. A word with \(u\) zeros and \(v=m-u\) ones, together with the event that the prefix avoids its two connectors, has probability
\[
 \frac{(r-1)_{\underline u}(r-1)_{\underline v}}{(2r)_{\underline m}},       \tag{2}
\]
where the underline denotes the falling factorial. Indeed, select distinct allowed labels in each colour's indicated positions, giving the numerator; there are \((2r)_{\underline m}\) ordered selections in total. For fixed \(m\), (2) tends to \(2^{-m}\) as \(r\to\infty\), by dividing each factorial by the corresponding power of \(r\). On this event the protection proof applies to the actual block in the switched graph. Let \(H_{r,N}\) denote the sum over the finitely many words of (2) times the conditional lower score from the preceding section, computed using the race probabilities for that word. Off the event of avoiding connectors use the lower bound zero. Then \(H_{r,N}\to B_N+D_N\). Linearity of expectation gives
\[
 \rho(G_{2rB,r})\ \ge\ \frac{H_{r,N}}{2r}
\]
for every such \(B\), with no independence assumption on block counts.

For fixed \(r\), the block orders \(2rB\) tend to infinity. If the sequence in the source must be specified at every admissible order \(n>r\) with \(nr\) even, fill the other sizes by connected circulants: on \(\mathbb Z/n\mathbb Z\), join each vertex to its translates by \(\pm1,\ldots,\pm\lfloor r/2\rfloor\) and, for odd \(r\), to its antipode \(n/2\). The offsets are distinct and nonzero because \(n>r\), are closed under negation, and contain \(1\); the graph is simple, \(r\)-regular and connected. The limsup over all admissible \(n\) is at least the limsup over block orders. Hence \(r a^*(r)\ge H_{r,N}/2\) for every \(r\) large enough for the fixed \(m\).

First take the lower limit as \(r\to\infty\) for this fixed finite prefix, then \(N\to\infty\). We obtain \(\liminf_{r\to\infty}r a^*(r)\ge C/2\), as stated. Neither interchange of random limits nor inter-block independence is used.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3d8f14492e0c04ea462e3fda2c87d31e878de5f6/results/probability-and-statistics/aldous-lanoue-salez-regular-compulsive-gambler/lean) verifies the theorem, with the standard CG token law and its finite probability consequences as explicit inputs. The hypotheses of the source token law (Lemma 2.4 and Corollary 2.5, pp. 7–8) hold: a finite connected graph, one initial unit at each vertex, independent rate-one Poisson processes on edges, and a uniform initial token permutation independent of the clocks.

The first meeting clocks have a uniform strict order, by continuity and exchangeability. Assigning independent clocks to unused unordered pairs leaves the true edge order unchanged. Within disjoint groups the earliest labels are independent and uniform, so a group with nonempty killer set \(K\) and disjoint blocker set \(B\) has a killer first with probability \(|K|/(|K|+|B|)\). Restricting the uniform token order to a block gives a uniform permutation of its \(2r\) labels; a specified ordered prefix of \(m\leq2r\) distinct labels has probability \(1/(2r)_{\underline m}\). The formal model takes the expected terminal density of each graph and these established laws as inputs; it does not reconstruct the continuous-time CG process in Lean.

Lean proves the original-token invariant, repeated-edge inactivity, protection and distinctness of surviving targets, sizes and disjointness of clock groups, all gain probabilities, finite-word averages and avoidance sampling, regular graph construction and all-size completion, and the asymptotic inequalities. No survival estimate or extremal bound is assumed.

## AI Usage

OpenAI Dot developed the construction and formalized the protected-vertex argument.

## AI Reviewers

A separate OpenAI reviewer checked the model against the source, reviewed the proof and replayed all 21 Lean modules on the pinned toolchain. The audited theorems use only standard Lean axioms, relative to the explicit model input above.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/aldous-lanoue-salez-regular-compulsive-gambler/note.pdf) used a recurrence to compute the expected number of survivors among the 20 vertices with the lowest initial ranks in each block. We now estimate survival probabilities directly, improving the normalized lower bound from about \(2.13079\) to \(2.13566\). Lean verifies the new argument, not the previous calculation.

## Reference

David Aldous, Daniel Lanoue, and Justin Salez. The compulsive gambler process. *Electronic Journal of Probability* 20(35):1–18, 2015. [DOI 10.1214/EJP.v20-3582](https://doi.org/10.1214/EJP.v20-3582) · [arXiv:1406.1214v1](https://arxiv.org/abs/1406.1214v1).
