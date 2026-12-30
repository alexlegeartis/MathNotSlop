# Maximal oscillations of strongly impatient random walks (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The range of a strongly impatient random walk need not have an asymptotic speed, irrespective of the recurrence type of the original walk. For each of the positive-recurrent, null-recurrent and transient cases, we construct a reversible birth-and-death chain on the half-line for which the almost sure cluster set of the number of visited edges divided by physical time is the entire interval $[1/S,1]$, where $S$ is the total passage time allotted to one edge. In each case one chain and one probability-one event work for every positive nonincreasing summable passage-time sequence. This answers both strong-impatience problems of Engländer and Volkov.

## Original question
In the model of Engländer and Volkov [Engländer and Volkov, 2019, Assumption 1 and Definitions 1–5, pp. 2021–2022](https://doi.org/10.1007/s10959-019-00901-4), a discrete-time nearest-neighbour Markov chain moves on an infinite connected graph; every edge has positive transition probability in both directions. The first crossing of any undirected edge costs $s_0=1$, and its $(k+1)$-st crossing, in either direction, costs $s_k$. The sequence $(s_k)_{k\geq0}$ is nonincreasing and tends to zero. Strong impatience means that the total time $S=\sum_{k\geq0}s_k$ is finite [Engländer and Volkov, 2019, Definition 8, p. 2024](https://doi.org/10.1007/s10959-019-00901-4). Let $R_t$ be the number of distinct edges crossed by physical time $t$.

The authors ask in [Engländer and Volkov, 2019, Section 5, Problems 1–2, p. 2039](https://link.springer.com/content/pdf/10.1007/s10959-019-00901-4.pdf#page=20), respectively for recurrent and transient original chains (strong impatience in both):

> Is it true for $X^{\mathrm{imp}}$ that $\lim_{t\to\infty}R_t/t=1/S$?

> Is it true for $X^{\mathrm{imp}}$ that $\lim_{t\to\infty}R_t/t=(0,\infty)$? If so, what is the limit?

In the second question the printed equality to an interval means that the limit exists and lies in $(0,\infty)$. Both problems were posed in the September 2017 preprint [v1, p. 18](https://arxiv.org/pdf/1709.05421v1#page=18) and retained in its [December revision, v2, p. 19](https://arxiv.org/pdf/1709.05421v2#page=19).

The original model allows spatially varying transition probabilities. Uniform ellipticity is an additional assumption of Section 7 in [Engländer and Volkov, 2019](https://doi.org/10.1007/s10959-019-00901-4), not of these problems.

**Theorem.** For each of the three classifications of the original chain (positive recurrent, null recurrent and transient), there exists a reversible irreducible nearest-neighbour Markov chain on $\mathbb Z_{\geq0}$, starting at $0$, with positive probabilities in both directions of every edge, such that the following holds simultaneously for every strictly positive nonincreasing sequence $(s_k)_{k\geq0}$ with $s_0=1$ and $S=\sum_k s_k<\infty$. Almost surely,
$$
 \liminf_{t\to\infty}\frac{R_t}{t}=\frac1S,
 \qquad
 \limsup_{t\to\infty}\frac{R_t}{t}=1.
$$
Every number in $[1/S,1]$ is a subsequential limit of $R_t/t$. In each recurrence class the same chain and the same probability-one event work for all such sequences.

In particular the proposed limits fail even for $s_k=2^{-k}$, with $S=2$. The recurrence classification refers to the discrete-time original chain, not to the return times measured by the impatient clock.

## Clock and hitting probabilities

Assign a conductance $c_i>0$ to the edge $e_i=\{i,i+1\}$, for $i\geq0$, and put $c_{-1}=0$. The transition probabilities are
$$
 p(i,i+1)=\frac{c_i}{c_{i-1}+c_i},\qquad
 p(i,i-1)=\frac{c_{i-1}}{c_{i-1}+c_i}\quad(i\geq1),
$$
with $p(0,1)=1$. This chain is reversible with masses $\pi_i=c_{i-1}+c_i$.

Let $N_i(n)$ be the number of completed crossings of $e_i$ through the $n$-th jump of the original chain. Write
$$
 W(r)=\sum_{k=0}^{r-1}s_k,\qquad W(0)=0,\qquad
 A_n=\sum_{i\geq0} W(N_i(n)).
$$
Thus $A_n$ is the physical time after $n$ jumps. If $D_n=\max_{0\leq k\leq n} X_k$, the edges crossed by then are exactly $e_0,\ldots,e_{D_n-1}$. Since $1\leq W(r)\leq S$ for $r\geq1$, we have
$$
D_n\leq A_n\leq S D_n. \tag{1}
$$
Every higher finite level is reached almost surely from any lower level: while the walk remains below that level, the minimum, over the finitely many starting vertices, of the probability of reaching it by consecutive rightward steps is strictly positive. Repeated trials of bounded length therefore force a hit. It follows that $D_n\to\infty$ and $A_n\to\infty$. For $n(t)=\max\{n:A_n\leq t\}$, we have $R_t=D_{n(t)}$ and $R_{A_n}=D_n$. Because $0<s_k\leq1$, the next crossing takes at most one time unit, yielding the universal bounds
$$
R_t\leq t\leq S R_t+1. \tag{2}
$$
These asymptotic bounds are already contained in [Engländer and Volkov, 2019, Remark 3, p. 2024, and Section 5, p. 2038](https://doi.org/10.1007/s10959-019-00901-4).

Write $T_y=\inf\{n\geq0:X_n=y\}$. For $0\leq a<x<b$, the birth-and-death hitting probability is
$$
\mathbb P_x(T_b<T_a)
 =\frac{\sum_{i=a}^{x-1}c_i^{-1}}{\sum_{i=a}^{b-1}c_i^{-1}}. \tag{3}
$$
Indeed, its harmonic equation on $(a,b)$ states that $c_i(u(i+1)-u(i))=c_{i-1}(u(i)-u(i-1))$. Summation with boundary values $u(a)=0$ and $u(b)=1$ proves (3); absorption at a boundary of the finite interval is almost sure.

For completeness, starting at 0 the walk first moves to 1, so the probability of visiting $B$ before its first positive return to 0 is $c_0^{-1}/\sum_{i=0}^{B-1}c_i^{-1}$. Nonreturn at 0 is the decreasing limit of these events, up to a null set, since every higher level is reached almost surely. Hence the chain is recurrent if and only if $\sum_i c_i^{-1}=\infty$. Any stationary probability $\nu$ must have equal flows across successive cuts of the half-line:
$$
 \nu_i p(i,i+1)=\nu_{i+1}p(i+1,i).
$$
Thus $\nu_i/\pi_i$ is constant over $i$. In the recurrent case, an invariant probability exists exactly when $\sum_i c_i<\infty$, which is precisely positive recurrence. These are the classical electrical-network criteria [Doyle and Snell, 1984](https://arxiv.org/abs/math/0001057); related hitting calculations occur in [Engländer and Volkov, 2019, Sections 3.1–3.2, Lemma 2 and Theorem 4](https://doi.org/10.1007/s10959-019-00901-4).

## Blocks of increasing conductance
We specify sufficiently long blocks of nearly directed transitions, each followed by a low-conductance edge. Set $b_0=0$ and, for $j\geq1$, define
$$
 L_j=j^2(b_{j-1}+1)+2j+2,\qquad
 b_j=b_{j-1}+L_j,\qquad
 d_j=\left\lfloor\frac{L_j}{j+1}\right\rfloor,\quad
 m_j=b_{j-1}+d_j.
$$
Then $1\leq d_j<L_j$, $b_{j-1}/L_j\to0$, and $m_j/b_j\to0$. Take conductances
$$
c_{b_{j-1}+i}=a_j r_j^i\qquad(0\leq i<L_j) \tag{4}
$$
for positive $a_j,r_j$ satisfying
$$
r_j\geq 2^{j+3}jL_j,\qquad
 \frac{2j a_{j+1}}{a_j r_j^{d_j}}\leq2^{-j}. \tag{5}
$$
We will choose these parameters separately for each recurrence class.

Let $\sigma_j=T_{b_j}$. Conditional on the history at the first hit of $b_{j-1}+1$, the probability of moving successively right to $b_j$ is
$$
 \left(\frac{r_j}{1+r_j}\right)^{L_j-1}
 \geq 1-\frac{L_j-1}{1+r_j}\geq1-2^{-j}.
$$
This follows from the strong Markov property. The first Borel–Cantelli lemma therefore gives monotone first traversals of all but finitely many blocks, starting with the first crossing of $e_{b_{j-1}}$. On these traversals every edge of the $j$-th block has been crossed exactly once by time $\sigma_j$. All previous edges together can have incurred at most $Sb_{j-1}$ units of time. Consequently
$$
 R_{A_{\sigma_j}}=b_j,\qquad
 L_j\leq A_{\sigma_j}\leq L_j+S b_{j-1}.
$$
Since $b_{j-1}/L_j\to0$, it follows from (2) that $\limsup_{t\to\infty}R_t/t=1$.

We now show that, with probability tending rapidly to one, each of these new blocks is almost completely exhausted before the next new edge is crossed. Specifically, starting at $b_j$ at time $\sigma_j$, ask for $j$ full round trips down to $m_j$ and back to $b_j$ before the first crossing to $b_j+1$. Formula (3) and the geometric sum in (4) yield
$$
 \begin{aligned}
 \mathbb P_{b_j}(T_{b_j+1}<T_{m_j})
 &=\frac{\sum_{i=m_j}^{b_j-1}c_i^{-1}}
         {\sum_{i=m_j}^{b_j-1}c_i^{-1}+c_{b_j}^{-1}}\\
 &\leq a_{j+1}\sum_{i=m_j}^{b_j-1}c_i^{-1}
 \leq\frac{2a_{j+1}}{a_j r_j^{d_j}} .
 \end{aligned}
$$
Here $c_{b_j}=a_{j+1}$ and $r_j\geq2$. Once $m_j$ is reached, the return to $b_j$ is almost sure, even if the walk first goes farther left, and $b_j+1$ cannot be visited before this return. The same probability bound applies after each completed round trip by the strong Markov property. The union bound and (5) give probability at most $2^{-j}$ of failing to complete the $j$ round trips before hitting $b_j+1$. By Borel–Cantelli, both the monotone traversals and the specified round trips succeed for all sufficiently large $j$, almost surely.

On such a block let $\rho_j$ be the discrete time at which the last of the $j$ round trips finishes. The walk has discovered no new edges after $\sigma_j$, whereas every edge $e_i$ for $m_j\leq i<b_j$ has acquired at least $2j$ crossings. Thus
$$
 R_{A_{\rho_j}}=b_j,\qquad
 A_{\rho_j}\geq (b_j-m_j)W(2j).
$$
Since $W(2j)\to S$ and $m_j/b_j\to0$, we obtain $\liminf_{t\to\infty}R_t/t=1/S$ by (2). Both subsequences of physical times tend to infinity.

The eventual-success event just described concerns only the discrete-time chain, not the passage sequence. On every trajectory in this event, the two limit calculations work for every sequence in the theorem. To see the full cluster set, note that the consecutive ratios $D_n/A_n$ at positive clock times satisfy
$$
 \left|\frac{D_{n+1}}{A_{n+1}}-\frac{D_n}{A_n}\right|
 \leq\frac{2}{A_n}\longrightarrow0,
$$
because $D_{n+1}-D_n\in\{0,1\}$, $0<A_{n+1}-A_n\leq1$, and $D_n\leq A_n$. The liminf and limsup along these discrete clock times are the two endpoints, since both were attained along subsequences of them. A sequence with vanishing consecutive differences has every intermediate value between its finite liminf and limsup as a subsequential limit. No limits outside $[1/S,1]$ are possible by (2).

## Three recurrence classes

It remains to satisfy (5) with each prescribed recurrence classification.

**Transient.** Take
$$
 a_j=2^j,\qquad r_j=2^{j+3}j L_j.
$$
Since $d_j\geq1$, the second expression in (5) is at most $4j/r_j\leq2^{-j}$. Moreover
$$
 \sum_{i=b_{j-1}}^{b_j-1}\frac1{c_i}\leq\frac{2}{a_j}=2^{1-j}.
$$
The total resistance is finite, and the original chain is transient.

**Null recurrent.** Put $a_j=r_j^{-(L_j-1)}$. Choose $r_1\geq2^4L_1$, and after choosing $r_j$, choose $r_{j+1}$ sufficiently large for (5). This is possible because $L_{j+1}>1$ and $a_{j+1}=r_{j+1}^{-(L_{j+1}-1)}\to0$ as $r_{j+1}\to\infty$. The last edge of every block has conductance one. Consequently both $\sum_i c_i$ and $\sum_i c_i^{-1}$ diverge, and the original chain is null recurrent.

**Positive recurrent.** Put $a_j=2^{-j}r_j^{-(L_j-1)}$ and choose the ratios by the same inductive argument. The last edge of block $j$ has conductance $2^{-j}$; all preceding conductances within the block decrease geometrically when read backwards. Thus
$$
 \sum_{i=b_{j-1}}^{b_j-1}c_i\leq2^{1-j},
 \qquad
 \sum_{i=b_{j-1}}^{b_j-1}c_i^{-1}\geq2^j .
$$
This gives a finite total invariant mass and infinite resistance, hence positive recurrence.

These are fixed deterministic conductance sequences. They fulfill the assumptions of the impatient model, and the same full cluster-set conclusion holds for all three choices. This proves the theorem.

## Related Work
Engländer and Volkov already give the universal speed bounds and use one-dimensional hitting probabilities to study return times of the impatience model [Engländer and Volkov, 2019, Remark 3, Sections 3 and 5](https://doi.org/10.1007/s10959-019-00901-4). Our construction does not introduce new electrical-network criteria. Its role is to force successive portions of the range to be discovered with essentially no repeated crossings, and then to have their passage budgets almost entirely used before the range increases again. This shows that the universal bounds are simultaneously sharp on a single trajectory, even with the original chain positive recurrent.

Artuso, Onofri, Pozzoli and Radice [Artuso et al., 2022](https://doi.org/10.1088/1742-5468/ac98bd) study extremes of centrally biased recurrent walks in ordinary jump time, mentioning impatience as a different model. Yoshida [Yoshida, 2026](https://arxiv.org/abs/2604.22644v1) studies walks in which the transition parameter is renewed at the beginning of each excursion. The conservative walk and related coin-turning models of Engländer and Volkov [Engländer and Volkov, 2022](https://doi.org/10.1214/22-EJP863) and [Engländer and Volkov, 2024](https://doi.org/10.1142/13837) concern direction changes with varying persistence; in the present model the transition kernel is fixed and only the edge-crossing clock changes. The conclusion here addresses both linked strong-impatience problems under their stated transition assumptions. It does not assert nonconvergence for unweighted simple random walk or for uniformly elliptic chains, and makes no claim about the separate weak-impatience and arcsine-law questions.

## AI Usage
OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, source questions and related literature within the stated scope. No formalization or human review is claimed.
