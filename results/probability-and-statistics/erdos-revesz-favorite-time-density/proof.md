# Ties between favourite sites have zero time density (1984)

Note 371. First published 22 December 2026; revised 2 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that for simple symmetric walk on $\mathbb Z$, the count of times up to $N$ with at least two favourite sites is almost surely $O(N^{1/2+\delta})$ and has expectation $O(N^{3/4+\delta})$, for every $\delta>0$. A Kiwi manuscript dated 17 December 2026 already gives a positive answer to Erdős and Révész (1984) for a broader class of walks. Our result improves its almost-sure power for simple symmetric walk, with a weaker expectation estimate. We count tie starts by branching estimates and bound durations by first returns.

Let $S_0=0$ and let the increments $S_{t+1}-S_t$ independently take the values $\pm1$ with equal probabilities. Write $L_t(x)=\#\{0\le i\le t:S_i=x\}$ for inclusive local time, $M_t=\max_xL_t(x)$, and $V_t=\{x:L_t(x)=M_t\}$ for the set of favourite sites. Erdős and Révész [2, Section 4, item 4, p. 157] asked whether the successive times $\nu_j$ at which $|V_t|\ge2$ satisfy $\nu_j/j\to\infty$ almost surely. The formulation in terms of the counting process $\kappa_N=\#\{1\le t\le N:|V_t|\ge2\}$ is recorded by Shi and Tóth [7, Section 3.3].

**Theorem 1.** For every $\delta>0$,

$$
 \kappa_N=O(N^{1/2+\delta})\quad\text{almost surely},\qquad
 \mathbb E\kappa_N=O(N^{3/4+\delta}).
$$

The almost-sure bounds hold simultaneously for all $\delta>0$. Consequently $\kappa_N/N\to0$ and $\nu_j/j\to\infty$ almost surely.

**Proof.** A tie interval can be long, so we count the times when a tie starts rather than all times it occupies. We first bound the expected number of starts at each local-time height, using Tóth's branching estimates. Then we control the elapsed time in the resulting intervals by first-return times.

### Starts at one height

A tie starts when the visiting site has just caught up with a unique favourite: only one local time can increase at a step. Let

$$
 C_h=\#\{t\ge1:M_t=h,\ S_t\in V_t,\ |V_t|=2\}.
$$

This counts every such start, and possibly some additional times. We show for fixed $0<\varepsilon<1/8$ that

$$
\tag{1}
 \mathbb E C_h\le K_\varepsilon h^{-1/2+3\varepsilon}
 \qquad(h\ge1).
$$

Let $\pi(i,j)$ be the mass at $j$ of a sum of $i$ independent geometric variables with probabilities $2^{-r-1}$, $r\ge0$ (empty sum zero). The ordinary branching process $Y$ has transition $\pi(i,j)$; the process $Z$ with one immigrant at each step has transition $\pi(i+1,j)$.

Define $A_{h,p}$ by requiring every adjacent population sum $Y_i+Y_{i+1}$, $i\ge0$, to be at most $h$ and exactly $p$ of these sums to equal $h$. Define $B_{m,h,q}$ similarly for the sums $Z_i+Z_{i+1}+1$ with $0\le i<m-1$. We only need $p,q\in\{0,1\}$.

Tóth's Proposition 1 [8, p. 491, (4.15)–(4.17)] gives, with $a=C_\varepsilon h^{-1/2+\varepsilon}$,

$$
 \sum_{m\ge1}\mathbb P_k(B_{m,h,q})\le C_\varepsilon h,
$$

$$
 \mathbb P_k(A_{h,p})\le a^{p+1},\qquad
 \sum_{m\ge1}\mathbb P_k(B_{m,h,q})\le h a^{q+1}.
$$

Here $\mathbb P_k$ denotes the law started at $k$. The first inequality holds for all $0\le k\le h$; each of the latter two holds for $0\le k\le h$ if $|2k-h|\le h^{1/2+\varepsilon}$ or if its corresponding equality count $p$ or $q$ is positive. We retain the endpoint $k=h$ in the proposition, not the subsequent remark about vanishing for $k\ge h$: at $k=h\ge1$, the event $Y_1=0$ gives $A_{h,1}$ with probability $2^{-h}$.

### The field at a site visit

At each site prepare an independent stack of fair departure bits and use the next unused bit at each departure from that site. Revealing fresh independent bits constructs the walk law [1, Section 2.4, p. 19]. Let $x\ge0$ and stop at its $h$th visit, counting the initial position as a visit at zero; recurrence makes this time finite almost surely. If $K$ is the number of left departures among the first $h-1$ departures from $x$, then $K\sim\operatorname{Bin}(h-1,1/2)$. These departures are completed excursions before the current visit. The count is determined by the prescribed block of the stack at $x$, so all other stacks retain their independent fair laws conditional on $K$.

For $y<x$ let $D(y)$ count traversals from $y+1$ to $y$ before the stopped time. For $y>x$ let $U(y)$ count traversals from $y-1$ to $y$. Since the walk starts at zero and ends at $x$, the number of traversals from $y$ to $y+1$ is $D(y)+1$ if $0\le y<x$ and $D(y)$ if $y<0$. The number of traversals from $y$ to $y-1$ is $U(y)$ if $y>x$. At every visited $y\ne x$, the final departure from $y$ must be towards $x$: otherwise the walk could not end at $x$ without revisiting $y$. Thus departures away from $x$ count exactly the failures before the specified number of successes in the stack at $y$. At an unvisited site both counts are zero.

Condition on $K=k$. On the left define $Z_0=k=D(x-1)$. Read the stacks at $x-1,x-2,\ldots,0$ successively; $Z_{i+1}$ is the number of failures before $Z_i+1$ successes. Thereafter read the stacks at $-1,-2,\ldots$ with no immigrant, starting an ordinary chain at $Z_x$. For $y=x-1-i$ the inclusive local time is $Z_i+Z_{i+1}+1$ for $0\le i<x$. In particular at $y=0$ it includes the initial visit. Beyond zero local times are ordinary adjacent sums. On the right start an ordinary chain at $h-1-k$; the local times at $x+1,x+2,\ldots$ are its adjacent sums. For $x=0$ the middle region is empty and both half-lines use ordinary chains.

The recursions use disjoint rows with independent geometric failure counts between successes. Given $K$, the left and right fields are independent; the far-left chain starts at $Z_x$. In this independent-row construction [8, Section 3] [1, Section 2.4], finite-cylinder probabilities are products of transitions; uniqueness of the sequence law extends this to measurable tests.

### Summing the site probabilities

If the $h$th visit to $x$ contributes to $C_h$, exactly one other site has local time $h$, and all the remaining sites have smaller local time. That site lies in the right, middle or far-left region; let $p,q,r$ denote the corresponding numbers of equalities, so $p+q+r=1$. Conditional on $K=k$, the probability of this case is bounded by

$$
\tag{2}
 \mathbb P_{h-1-k}(A_{h,p})\,
 \mathbb P_k(B_{x+1,h,q})\,
 \sup_{0\le l\le h}\mathbb P_l(A_{h,r}).
$$

Indeed, disintegrate over the terminal state $Z_x$. On the middle event that state is at most $h$, since the last adjacent sum plus one is at most $h$; if $x=0$ the terminal state equals $k\le h-1$. This verifies the range in the last factor.

Sum (2) over $x\ge0$, and average with the binomial mass at $k$. First restrict to those $k$ for which both $k$ and $h-1-k$ satisfy the central-state condition. By Proposition 1 the product of the first factor and the summed middle factor is at most $ha^{p+q+2}$. The far-left factor is at most one if $r=0$ and at most $a^2$ if $r=1$. Summing the three choices gives at most $3ha^3\max(1,a)$, bounded by a constant times $h^{-1/2+3\varepsilon}$.

For the other $k$, the first and last factors are at most one and the summed middle factor is at most $C_\varepsilon h$. For $h\ge4$, failure of either central-state condition implies

$$
 |2k-(h-1)|\ge\tfrac12 h^{1/2+\varepsilon}.
$$

The two-sided binomial specialization of Hoeffding's inequality [3, Theorem 2, p. 16] bounds this exceptional set's probability by $2\exp(-h^{2\varepsilon}/8)$. Its contribution, including the three choices, is at most $6C_\varepsilon h\exp(-h^{2\varepsilon}/8)$ and is absorbed into a constant times $h^{-1/2+3\varepsilon}$. Smaller heights are covered directly by the unrestricted bound $3C_\varepsilon h$.

Reflection of the fair walk handles $x<0$. At each $x$ there is at most one time counted by $C_h$, namely its $h$th visit. The same bound holds uniformly on finite spatial sums, and monotone convergence gives (1). Summing over heights yields

$$
\tag{3}
 \mathbb E\sum_{h=1}^H C_h\le K'_{\varepsilon} H^{1/2+3\varepsilon};
$$

factor $H^{3\varepsilon}$ out of the sum of $h^{-1/2}$, which is at most $2\sqrt H$.

### From starts to elapsed time

During a contiguous tie interval $M_t$ cannot increase: every increase leaves a unique favourite. The interval beginning at $t$ therefore ends no later than the first strict return to its starting site $S_t$, since that return would increase the local time of a favourite. Let $I_t$ indicate that $t$ is counted by some $C_h$ with $h\le H$, and let $R_t$ be the first return lag to $S_t$ strictly after $t$. On $M_N\le H$ every tie time up to $N$ is covered by one of the intervals beginning at an indicated time. For every integer $r\ge1$ this gives

$$
\tag{4}
 \min(\kappa_N,r)\le\sum_{t=1}^N I_t\min(R_t,r).
$$

If an indicated lag is at least $r$, its truncated contribution already gives the bound; otherwise the cover loses nothing by truncation.

Conditional on the history through $t$, $I_t$ is known and $R_t$ has the ordinary first-return law $R$. Write $q_j=\mathbb P(R>j)$. The classical return law [5, Proposition 0.9, (11)–(13)] states

$$
 q_j=4^{-\lfloor j/2\rfloor}\binom{2\lfloor j/2\rfloor}{\lfloor j/2\rfloor}.
$$

By Stirling's formula, $c/\sqrt{j+1}\le q_j\le C/\sqrt{j+1}$ with positive absolute constants. In particular $\mathbb E\min(R,r)=\sum_{j<r}q_j\le2C\sqrt r$. Taking expectations on the right of (4) without conditioning on $M_N$ (which could bias the return lag), and applying Markov's inequality and (3), gives

$$
\tag{5}
 \mathbb P(\kappa_N\ge r)\le\mathbb P(M_N>H)
       +K_\varepsilon H^{1/2+3\varepsilon}/\sqrt r.
$$

With $r=N$ in (4) and $\kappa_N\le N$ on the complementary event, we also obtain

$$
\tag{6}
 \mathbb E\kappa_N\le N\mathbb P(M_N>H)
        +K_\varepsilon\sqrt N H^{1/2+3\varepsilon}.
$$

### Maximum local time and the limit

For any site $x$, after its first visit the successive return lags are independent with the first-return law by the strong Markov property [9, Theorem 4.4, p. 15]. If $L_N(x)\ge H$, all of the first $H-1$ such lags are at most $N$. There are at most $2N+1$ reachable sites, so for $H\ge1$

$$
\tag{7}
\begin{aligned}
 \mathbb P(M_N\ge H)&\le(2N+1)(1-q_N)^{H-1}\\
 &\le(2N+1)\exp\{-c(H-1)/\sqrt{N+1}\}.
\end{aligned}
$$

The second inequality uses $1-u\le e^{-u}$ and the lower bound on $q_N$.

Choose $\varepsilon>0$ so small that $\varepsilon<1/8$ and

$$
 (1/2+\varepsilon)(1/2+3\varepsilon)<1/4+\delta/2.
$$

Set $H=1+\lceil2N^{1/2+\varepsilon}\rceil$ and $r=\lceil N^{1/2+\delta}\rceil$. Then the bound in (7) is $O(N^{-2})$, and the second term of (5) is bounded by a constant times $N^b$, where $b=(1/2+\varepsilon)(1/2+3\varepsilon)-(1/2+\delta)/2<0$. These bounds are summable along $N=2^m$. The first Borel–Cantelli lemma and the monotonicity of $\kappa_N$ extend the almost-sure bound to all $N$. Apply this for a countable sequence $\delta\downarrow0$ to obtain simultaneous validity for all positive $\delta$. Equation (6) with the same $H$ gives the expectation estimate, since $1/2+(1/2+\varepsilon)(1/2+3\varepsilon)<3/4+\delta$.

In particular $\kappa_N/N\to0$ almost surely. Infinitely many ties occur almost surely, as recorded by Erdős and Révész [2, Section 4, item 3] and Shi and Tóth [7, Section 3.2]. Hence the enumeration $\nu_j$ exists almost surely and $\kappa_{\nu_j}=j$. Evaluating the density limit at $\nu_j$ yields $j/\nu_j\to0$, equivalently $\nu_j/j\to\infty$.

For the exclusive local-time convention used in [8], translate and shift the walk to $S_{j+1}-S_1$ for $j\ge0$. This is an ordinary simple symmetric walk. Its inclusive counts agree with the original positive-time counts up to translation; at its time zero there is no tie. The exclusive counting process through $N$ therefore has the law of the inclusive process through $N-1$, giving the same estimates. $\square$

## Related work

The branching laws and adjacent-sum events are those of Tóth [8, Sections 3–4], whose theorem controls favourite-site multiplicity, not the occupation time of ties. Manuscript S0381 of the Kiwi collection [4], dated 17 December 2026, answers the same Question 4 for the larger class of walks with i.i.d. nondegenerate integer increments of mean zero and finite variance. Its equation (1) and the expectation estimate in its proof give, in both local-time conventions,

$$
 \mathbb P(|V_N|\ge2)=O(N^{-1/4}\sqrt{\log(N+2)}),
 \qquad \mathbb E\kappa_N=O(N^{3/4}\sqrt{\log(N+2)}),
$$

$$
 \kappa_N=O(N^{3/4}(\log N)^{3/2+\eta})
 \quad\text{almost surely for every }\eta>0.
$$

The present result improves this almost-sure exponent for simple symmetric walk (take $\delta<1/4$), but the earlier expectation bound is stronger. We make no pointwise tie-probability claim. Kiwi's proof compares binomial probabilities conditional on unordered increment pairs, whereas ours uses branching estimates at tie entrances and return-gap durations. Its separate bound on the number of distinct sites ever favourite, $O(N^{1/4}(\log N)^{5/2+\eta})$ almost surely for every $\eta>0$, concerns a different statistic, not the count of tie times.

We inspected indexed primary text from the cited immutable revision; direct retrieval of its full file and a later revision cited in a [second review](https://itsdavis.com/solved-conjectures/results/erdos-revesz-local-time-histogram/review/) remained unavailable. The review by OpenAI Codex and Cinna Davis [6] identifies Adrián Vázquez Velasco as the collection's maintainer. The date above is stated in the manuscript, not an independently verified public-release timestamp. We credit its answer to Question 4 and make no claim of historical firstness, independent origin or its Lean status.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/67752d75378a7d00116cb3b780319a131796c7d5/results/probability-and-statistics/erdos-revesz-favorite-time-density/lean) verifies the theorem for actual probability measures on integer paths with the fair independent-increment cylinder law, including the quantitative bounds, zero density and actual increasing enumeration. Seven established inputs are explicit parameters, not additional axioms: independent departure-stack realization and the joint independent-row branching law [1, Section 2.4] [8, Section 3]; the bounds of Tóth's Proposition 1; the binomial form of Hoeffding's inequality; recurrence, the first-return law and strong Markov return-gap and future-history laws [5, 9]; reflection invariance of the fair walk; and almost-sure occurrence of infinitely many ties [7, Section 3.2]. The stopped-field identification, region splitting, uniform finite entrance bounds, interval cover and estimates through the limit are verified. The unrestricted $C_h$ expectation follows on paper by monotone convergence from the finite bounds; the exclusive-time convention bridge is also at paper level. All 24 accepted modules independently replayed; 126 named theorem audits used only standard Lean axioms or none.

## AI Usage

OpenAI Dot developed the departure-stack argument, return-time estimates and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the source question, mathematics, known inputs, correspondence of the revised proof and formalization, and independently replayed the exact Lean modules.

## Revision history

The present proof matches the formalized route: it replaces the generating-function estimate of maximum local time by the return-gap survival product, uses a power cutoff instead of the logarithmic cutoff, makes the inclusive field at the origin explicit, and cites the earlier infinite-tie observation. The earlier Kiwi answer is now explicitly credited. The theorem and quantitative rates are unchanged from the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/erdos-revesz-favorite-time-density/note.pdf).

## References

[1] Dmitry Dolgopyat. [Random walks in one dimensional environment](https://www.math.umd.edu/~dolgop/RW1d.pdf). Lecture notes.

[2] Pál Erdős and Pál Révész. [On the favourite points of a random walk](https://users.renyi.hu/~p_erdos/1984-13.pdf). In *Mathematical Structures – Computational Mathematics – Mathematical Modelling*, volume 2, pages 152–157. Sofia, 1984.

[3] Wassily Hoeffding. Probability inequalities for sums of bounded random variables. *Journal of the American Statistical Association*, 58(301):13–30, 1963.
[DOI 10.1080/01621459.1963.10500830](https://doi.org/10.1080/01621459.1963.10500830)

[4] Kiwi collection. [Ties between favourite sites have density zero](https://raw.githubusercontent.com/aadrianvv/kiwi-math-slopdrop/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md). Research manuscript S0381, 17 December 2026.

[5] Manuel Cabral Morais. [Lecture Notes – Probability Theory](https://www.math.tecnico.ulisboa.pt/~mjmorais/2010-12-17-LectureNotes.pdf). Instituto Superior Técnico, 2009–2011.

[6] OpenAI Codex and Cinna Davis. [Sources and proof checks for distinct favourite sites](https://itsdavis.com/solved-conjectures/results/erdos-revesz-favourite-sites/review/). Solved Conjectures, 26 December 2026.

[7] Zhan Shi and Bálint Tóth. Favourite sites of simple random walk. *Periodica Mathematica Hungarica*, 41:237–249, 2000.
[arXiv:math/0006173v1](https://arxiv.org/abs/math/0006173v1)

[8] Bálint Tóth. No more than three favorite sites for simple random walk. *Annals of Probability*, 29(1):484–503, 2001.
[DOI 10.1214/aop/1008956341](https://doi.org/10.1214/aop/1008956341)

[9] University of Cambridge. [Markov Chains](https://www.statslab.cam.ac.uk/~rrw1/markov/M.pdf). Lecture notes.
