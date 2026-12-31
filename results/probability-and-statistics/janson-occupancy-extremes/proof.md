# Extremes in weighted random allocations (2011)

First published 22 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Abstract

We prove three results on the largest occupancies in weighted random allocations, corresponding to questions of Janson (2011). The sparse maximum is sublogarithmic in probability, the sparse independent approximation can fail, and at positive density the joint upper-rank laws agree asymptotically in total variation under Janson’s finite-variance hypotheses. On 14 December 2026, eight days before our first version appeared, Zixuan He posted stronger answers to all three questions. We present the proofs and their Lean verification, with explicit classical inputs.

## Setting and prior results

Let $w_k\geq0$, $w_0>0$, with some positive integer in the support, and write $$\Phi(t)=\sum_{k\geq0}w_kt^k,\qquad
 \Psi(t)=t\Phi'(t)/\Phi(t).$$ Let $\rho$ be the radius of convergence and $\nu=\lim_{t\uparrow\rho}\Psi(t)$, with the boundary convention of [Janson (2012; 2011 preprint)](https://arxiv.org/pdf/1112.0510v1). For $Z_n(m)>0$, an allocation $(Y_1,\ldots,Y_n)$ of $m$ balls has mass proportional to $W(y)=\prod_iw_{y_i}$ on $\sum_i y_i=m$, where $Z_n(m)$ is the sum of these weights. For $t>0$ with $\Phi(t)<\infty$, let $p_t(k)=w_kt^k/\Phi(t)$. A row of independent variables with law $p_t$, conditioned on its sum being $m$, has exactly the allocation law, since the common tilt factor $t^m/\Phi(t)^n$ cancels. Denote the decreasing order statistics by $Y_{(i)}$; the analogous independent order statistics are $X_{(i)}$. All totals below are admissible, so $Z_n(m)>0$.

Janson [2011 preprint, pp. 86 and 89](https://arxiv.org/pdf/1112.0510v1) conjectured that the maximum is sublogarithmic at zero density for $\rho>0$, asked whether the mean-matched independent approximation extends to zero density, and asked whether total variation approximation holds for higher order statistics and their joint distribution (Conjecture 18.4 and Problems 18.9–18.10; published as Conjecture 19.4 and Problems 19.9–19.10).

He [Theorems 1–3](https://worldresearchstate.com/research/papers/WRS-P009376/v/1/) answered these three questions on 14 December 2026, before our first publication. His first theorem bounds each fixed $s$-th moment ($s>0$) by $O_{s,w}((1+\log n/\log(n/m))^s)$. The proof splits a large occupancy into small supported occupancies while keeping its residue modulo the least positive support value. Our revised proof uses a weighted marked-box recurrence, also with fixed residue representatives. His second theorem gives an arithmetic criterion for the sparse comparison with diverging totals and explicitly contains the parity obstruction below. His third theorem uses the same revealed-exceedance likelihood method as ours and permits $o(n)$ upper ranks in the interior mean-matched and fixed finite-variance central regimes, including $O(\sqrt n)$ fixed-mean deviations. It also covers the relaxed fixed interior case for fixed ranks. The following results are therefore not new answers to the numbered questions. We retain the proofs for their formalization. We also give the finite-variance moving-tilt boundary extension to joint fixed ranks, which concerns Janson's separate Remark 18.8, outside the stated regimes of He's third theorem.

**Theorem 1**.

1.  *If $\rho>0$ and $m/n\to0$, then $Y_{(1)}=o_{\mathbb P}(\log n)$.*

2.  *The zero-density mean-matched extension of Janson's maximum theorem is false, even for $m\to\infty$.*

3.  *Under the positive-density finite-variance hypotheses of Janson's maximum theorem, for every fixed $j$ the total variation distance between the joint top $j$ allocation and independent vectors tends to zero.*

In part 3 the support is unbounded, $0<\lambda\leq\nu$, and $\Psi(\tau)=\lambda$. A fixed $p_\tau$ of finite variance works when $m=\lambda n+o(\sqrt n)$. The moving law $p_{\tau_n}$ with $\Psi(\tau_n)=m/n\to\lambda$ works when $\lambda<\nu$, and also from below at a finite-variance boundary. In the interior the fixed law works under the weaker condition $m/n=\lambda+o(1/\log n)$. We make no claim at an infinite-variance boundary.


## A sublogarithmic maximum at zero density

*Proof.* Fix $m<n$. For a positive support value $a$ and $s+a\leq m$, replace a marked zero box of an allocation of $s$ balls by a marked box of size $a$. This is a bijection onto allocations of $s+a$ with a marked box of size $a$; their weights satisfy $W(y')w_0=W(y)w_a$. Before the replacement there are at least $n-m$ zero boxes and afterwards at most $m$ positive boxes. Summation gives $$\tag{1}
 (n-m)w_aZ_n(s)\leq mw_0Z_n(s+a).$$ Similarly, removing a fixed coordinate of size $k\leq m$ is injective into allocations of $m-k$ with that coordinate zero; the same weight identity gives $$\tag{2}
 w_0Z_n(m)\mathbb P(Y_i=k)\leq w_kZ_n(m-k).$$

Choose a positive support element $d$. In each residue class $r$ modulo $d$ met by the support let $a_r$ be the least support element there (set $a_r=0$ in unused classes). Every supported $k$ can be written as $a_r+dq$ with $q\geq0$. Put $D=\sum_r a_r$. Positive radius implies $w_k\leq CG^kw_0$ for fixed $G\geq1$ and $C>0$: choose $0<u<\rho$, then take $G=\max(1,u^{-1})$ and $C=\Phi(u)/w_0$.

Fix $R>1$ and put $B=GR$. Since $m/n\to0$, eventually the factor $mw_0/[(n-m)w_a]$ in (1) is at most one for every positive representative, and at most $B^{-d}$ for $a=d$. Starting at $m-k$, add $a_r$ if positive and then $q$ copies of $d$. Iterating (1) yields $$Z_n(m-k)\leq B^{-dq}Z_n(m)=B^{a_r-k}Z_n(m).$$ Together with (2) this gives $\mathbb P(Y_i=k)\leq CB^DR^{-k}$, also true for unsupported $k$. A union bound over the $n$ coordinates and at most $m+1$ possible values yields $$\mathbb P(Y_{(1)}\geq H)\leq n(m+1)CB^DR^{-H}.$$ For any $\varepsilon>0$, choose $R=\exp(4/\varepsilon)$ and $H=\lceil\varepsilon\log n\rceil$. Eventually $m+1\leq n$ and $R^H\geq n^4$, so the bound is $O(n^{-2})$. This also covers bounded totals without a separate limiting assumption on $m$. □


## Failure of sparse approximation

*Proof.* Take $w_1=0$ and $w_k=1$ otherwise, and let $m=2r+3$, $n=m^4$, with $r\to\infty$ through integers. One three, $r$ twos and zero entries form a legal allocation. If all supported occupancies were at most two, their sum would be even. Hence the allocation maximum is at least three with probability one.

Choose the interior mean-matched parameter $t$. Its existence and uniqueness follow from the strict monotonicity and continuity of the tilt mean [2011, Lemmas 3.1, 4.2 and 12.2](https://arxiv.org/pdf/1112.0510v1). The mean at $t=1/2$ is at least $1/4>m/n$, so $0<t<1/2$. Since $1\leq\Phi(t)\leq2$, we have $t^2\leq2p_t(2)\leq m/n$ and $\mathbb P_{p_t}(X\geq3)\leq2t^3$. Thus $$\mathbb P(X_{(1)}\geq3)\leq2nt^3,\qquad
 (2nt^3)^2\leq4n^2(m/n)^3=4/m\to0.$$ The maximum laws have total variation tending to one. □


## Joint upper ranks at positive density

*Proof.* We first treat a triangular row of independent variables with common law $P_n$ supported on $g\mathbb Z_{\geq0}$, converging pointwise to a probability law $P$ of span $g$ with $P(0)>0$, unbounded support and finite positive variance. Assume uniformly integrable squares, $m/n\to\lambda>0$, $m\in g\mathbb Z$, and $m-n\mu_n=o(\sqrt n)$ where $\mu_n=\mathbb E_{P_n}X$. We use Janson's scalar triangular-array lattice local central limit theorem [2011, Lemma 13.1 and Remark 13.2](https://arxiv.org/pdf/1112.0510v1), with uniform square integrability in place of a third moment. It gives $\sqrt n$ times the sum mass tending to $g/\sqrt{2\pi\mathop{\mathrm{Var}}_P(X)}$ at an admissible central target. The result holds for sample lengths asymptotic to $n$ by reindexing. For at most a fixed number of deletions it is uniform over central targets in a shrinking normalized window: otherwise select a violating target along a subsequence and apply the scalar result to that sequence.

Fix $K>0$. Put $a_n=K/(n+K+1)$, so $na_n\to K$. Choose the least integer $h_n$ with $P_n(X>h_n)\leq a_n$. Reveal each value above $h_n$ and an independently chosen fraction of the atom at $h_n$, so the revelation probability is exactly $a_n$. If the atom is zero no splitting is needed. Write $P_n=(1-a_n)Q_n+a_nR_n$ for the unrevealed and revealed conditional laws, respectively, and let $L_n,W_n$ denote the number and sum of reveals. The record is labelled and distinguishes an unrevealed symbol from every actual value, including zero. The law $Q_n$ is supported at or below $h_n$ and $R_n$ at or above it.

The threshold tends to infinity since $P$ has unbounded support. We have $$(1-a_n)Q_n(k)\leq P_n(k),\quad
 a_nR_n(k)\leq P_n(k),\quad |Q_n(k)-P_n(k)|\leq a_n .$$ Thus $Q_n$ has the same limit and uniformly integrable squares, and remains on the lattice. Moreover $$a_n\mathbb E_{R_n}X^2\leq
 \mathbb E_{P_n}[X^2\mathbf1_{\{X\geq h_n\}}]\to0 .$$ Cauchy–Schwarz gives $\sqrt n\,a_n\mathbb E_{R_n}X\to0$. The unrevealed means $\eta_n=\mathbb E_{Q_n}X$ are bounded, so the mixture mean identity gives $\sqrt n(\mu_n-\eta_n)\to0$. The expected record count is $na_n\leq K$, and $\mathbb EW_n=na_n\mathbb E_{R_n}X=o(\sqrt n)$. In particular, $$\mathbb P(L_n>B)\leq K/(B+1),\qquad
 W_n=o_{\mathbb P}(\sqrt n)$$ for integers $B\geq0$. Choose deterministic $e_n\downarrow0$ such that $\mathbb P(W_n>e_n\sqrt n)\to0$; this follows by successively imposing the bounds for thresholds $1,1/2,1/3,\ldots$.

For a record $z$ with $L$ reveals of sum $W$, every unrevealed entry has law $Q_n$, independently, while every revealed entry is fixed. Conditional on the total being $m$, the record law therefore acquires density $$\tag{3}
 D_n(z)=\frac{Q_n^{*(n-L)}(m-W)}{P_n^{*n}(m)},$$ relative to its original law. The analogous likelihood for a fixed subset of coordinates is classical (Arratia and Tavaré [Theorem 3](https://doi.org/10.1006/aima.1994.1022)); here the observed coordinates are selected by their values, as in He [Theorem 3](https://worldresearchstate.com/research/papers/WRS-P009376/v/1/). The numerator is zero when $W>m$. Fix $B$ and restrict to positive-mass records with $L\leq B$, $W\leq e_n\sqrt n$. The target $m-W$ is then a nonnegative lattice point eventually, since $m/n\to\lambda>0$. Its normalized deviation from the mean is bounded by $$\frac{|m-n\eta_n|}{\sqrt n}
 +\frac{B\eta_n}{\sqrt n}+e_n\longrightarrow0 .$$ The local limit estimate applies to numerator and denominator, which, multiplied by $\sqrt n$, approach the same positive constant uniformly on this set. For fixed $\delta>0$ we then have $D_n(z)\geq1-\delta$ there. The complement has original probability at most $K/(B+1)+o(1)$. Consequently the deficit of conditional probability relative to original probability of any event is at most $\delta+K/(B+1)+o(1)$. Applying the same estimate to the complement gives the reverse bound. Letting $B\to\infty$ and $\delta\downarrow0$ proves that the record laws converge in total variation.

Whenever $L_n\geq j$, the labelled record determines the top $j$ ranks, including ties: fill unrevealed entries with $h_n$ and take the decreasing top $j$. Under the independent law, $$\tag{4}
 \mathbb P(L_n<j)\leq 2^j\mathbb E2^{-L_n}
 =2^j(1-a_n/2)^n\leq\frac{2^j}{1+na_n/2}.$$ Here $(1-x)^n(1+nx)\leq1$ for $0\leq x\leq1$ by Bernoulli's inequality applied to $(1-x)^{-n}$. The conditional bad probability differs by at most record TV. Applying the same record-to-vector map to both laws contracts TV, and each actual upper vector differs from its reconstruction only on a bad event. Let $n\to\infty$ and then $K\to\infty$ to conclude joint convergence.

For the weighted allocation law, use $P_n=p_\tau$ in the fixed central case, or $P_n=p_{\tau_n}$ in the moving case. The exact conditioning identity was noted above. Inverse-tilt continuity and uniform square integrability are the standard properties in Janson [2011, Lemmas 3.1, 4.2, 12.2, and proof of Lemma 13.3](https://arxiv.org/pdf/1112.0510v1). In the interior a slightly larger summability parameter gives a uniform exponential envelope; at the boundary approached from below, $$p_{\tau_n}(k)\leq\frac{\Phi(\tau)}{w_0}p_\tau(k),$$ and finite second moment gives the needed uniform integrability and pointwise convergence by dominated summation. The moving means equal $m/n$ exactly. The same reasoning applies along every convergent subsequence when $m/n$ stays in a compact subinterval of $(0,\nu)$, giving the compact-range extension.

*The relaxed fixed interior comparison.* In the interior with $m/n-\lambda=o(1/\log n)$, Janson's scalar estimates [2011, Eqs. (18.44), (18.46) and subsequent text](https://arxiv.org/pdf/1112.0510v1) give, for $p=p_\tau$ and $q_n=p_{\tau_n}$, a uniform two-sided relative point-mass error $d_n=o(1)$ at $k\leq b_n=O(\log n)$, and both one-coordinate upper tails beyond $b_n$ equal $o(1/n)$. These statements follow from the positive derivative of the tilt mean in the log-parameter, the tilt ratio and uniform exponential tails. They do not require division by a zero mass.

Fix $K>0$ again and choose $h_n$ under the fixed law such that $p(X>h_n)\leq a_n\leq p(X\geq h_n)$. Observe each value strictly above $h_n$, and use one sentinel for other values under either law. On an event not containing the sentinel, the one-coordinate probability difference has absolute value at most $$d_np(X>h_n)+p(X>b_n)+q_n(X>b_n).$$ The same bound for events containing the sentinel follows by complements. The product TV bound for the $n$ independent records is at most $n$ times this bound, tending to zero, by replacing the factors one at a time.

Fill sentinels by $h_n$. This reconstructs the top vector whenever at least $j$ actual observations are at least $h_n$. The fixed-law expected count is at least $na_n\to K$. Under the moving law it is eventually at least $K/4$, since $$q_n(X\geq h_n)\geq(1-d_n)p(X\geq h_n)-p(X>b_n).$$ The same generating-function estimate (4), now using the respective probabilities of $X\geq h_n$, gives an eventual reconstruction error at most $2^j/(1+K/8)$ for each row. Let $n\to\infty$ then $K\to\infty$. The independent upper vectors therefore approach each other in TV. The triangle inequality with the moving conditional approximation proves the relaxed fixed conclusion. □


## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8259db4b7ff4169f0d3811f2ddee5f5c0580c47f/results/probability-and-statistics/janson-occupancy-extremes/lean) verifies the full sparse bound without additional mathematical premises. It verifies the parity example and the joint upper-rank result through a generic triangular-row theorem and the finite product-observation comparison. The explicit established inputs are the existence of an interior mean-matching tilt, the scalar triangular-array lattice local limit theorem with uniformly integrable squares, the weighted-law conditioning identity, the scalar tilt regularity estimates, and the scalar relative and tail estimates for the relaxed fixed comparison, all cited and applied above. The model is the actual discrete product probability law, not an approximation to that law. The axiom reports contain only Lean's standard classical axioms.

The specialized moving and relaxed wrappers impose mean matching at every positive index. This can unnecessarily restrict finite prefixes (a positive boundary mean less than one is an example). For the full original scope the mathematical argument instead applies the verified generic central and observation theorems with the preceding scalar estimates on the eventual tail. For the central theorem one may pad the finite prefix with zero total and constant tilt $\tau$. The relative estimate is applied directly in its eventual form. These instantiations and the resulting triangle inequality for the general relaxed regime are not one fully checked final wrapper. The verification is thus conditional on the stated classical inputs, with these paper-level instantiations explicitly identified.

Other Lean developments in TauCeti also formalize relevant classical inputs: the [conditional word atom formula](https://github.com/TauCetiProject/TauCeti/blob/2a83da2fc85637176a0df31e736350bbc21fea34/TauCeti/Probability/Condensation/SumConditioning.lean#L81), the [continuity and existence of a tilted mean](https://github.com/TauCetiProject/TauCeti/blob/b83f1072752137a1df7bb0ca575d35bb4bed1f97/TauCeti/Probability/GaltonWatson/TiltedLaw/Mean.lean#L174), and a [triangular-array lattice local limit theorem](https://github.com/TauCetiProject/TauCeti/blob/1e11824345dc71910e71056adc96f9a61f5dffe5/TauCeti/Probability/LocalLimit/TriangularArray.lean#L253) under a bounded third absolute moment. These are results on the inputs, not verifications of the three extreme-value conclusions. Our verification does not import them, and its local limit premise uses the weaker uniform-square integrability hypothesis.


## AI Usage

OpenAI Dot developed the original proofs, and subsequently replaced the sparse conditioning lower bound by a weighted marked-box recurrence. It formalized the finite weighted law, the parity obstruction and the rare-record comparison, with explicit classical inputs, and revised the proofs to agree with the formal development.


## AI Reviewers

Separate OpenAI Dot agents checked the mathematical argument and independently replayed the Lean development, including the scope of the classical inputs and the finite-prefix limitation of the specialized wrappers.


## Revision history

This revision credits He's earlier proofs of all three numbered questions, replaces the sparse argument by the marked-box recurrence and aligns the remaining proofs with the Lean development. The conclusions themselves are unchanged. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/janson-occupancy-extremes/note.pdf).
 
## References

- Richard Arratia and Simon Tavaré. *Independent process approximations for random combinatorial structures*. Advances in Mathematics 104(1):90–154, 1994. [DOI](https://doi.org/10.1006/aima.1994.1022) · [arXiv:1308.3279v1](https://arxiv.org/abs/1308.3279v1).
- Zixuan He. *Sparse and joint extreme-value approximation for conditioned allocations*. World Research State, preprint [WRS-P009376-v1](https://worldresearchstate.com/research/papers/WRS-P009376/v/1/), 2026.
- Svante Janson. *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*. Probability Surveys 9:103–252, 2012. [DOI](https://doi.org/10.1214/11-PS188) · [arXiv:1112.0510v1](https://arxiv.org/abs/1112.0510v1).
