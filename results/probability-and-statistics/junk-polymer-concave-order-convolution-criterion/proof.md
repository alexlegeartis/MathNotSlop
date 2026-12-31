# Convolution order is necessary for universal polymer comparison (2018)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

## Abstract

We prove that universal concave-order comparison of random-polymer partition functions holds exactly when the underlying increment laws are related by probability convolution, completing Junk's 2018 sufficiency theorem. Ordinary majorization, as proposed in his Conjecture 5.2, is not sufficient even for symmetric, strictly unimodal three-site jump distributions with bounded, positive, geometrically mixing spatial environment rows. Cyclically shifted environment rows give separating tests; a compact coordinatewise limit lifts the finite-quotient criterion to arbitrary integer laws. 

## Setting and question

Let $p$ be a probability mass function on $\mathbb Z$. For the random walk $X_0=0$ with independent increments of law $p$, define its partition function at a positive integer horizon $t$ by $$Z_t^p(W)=\mathbb E_p\prod_{s=1}^t W_s(X_s),\qquad
 W_s(i)=1+\omega(s,i)\geq0 .$$ These are Junk's weights [2018, Eq. (4.2)](https://arxiv.org/pdf/1811.03684v1); zero weights are allowed. The expectation $\mathbb E_p$ averages the walk for the given field $W$, while $\mathbb E$ averages the environment. The source's assumption (A1) is invariance of the environment law under every deterministic pathwise spatial shift $(\theta^h W)_s(i)=W_s(i+h_s)$, where $h_s\in\mathbb Z$, and (A2) is finite expectation of the product along the zero path at the given horizon. At that horizon only the first $t$ rows matter: a law on those rows satisfying invariance and integrability extends to the full field by unit later rows, and conversely restriction preserves the two properties. In particular, no independence of spatial sites is required.

For every law $p$, Tonelli's theorem and (A1) give $$\tag{1}
 \mathbb EZ_t^p=\mathbb E\prod_{s=1}^t W_s(0)<\infty.$$ All these random variables are integrable, finite almost surely, with the same mean. Following Junk, write $A\preceq_{\rm cv}B$ if $\mathbb Ef(A)\leq\mathbb Ef(B)$ for every concave test $f:[0,\infty)\to[-\infty,\infty)$. For equal finite means, $Z_t^q\preceq_{\rm cv}Z_t^p$ is equivalent to $$\tag{2}
 \mathbb E(Z_t^p-B)_+\leq\mathbb E(Z_t^q-B)_+
 \quad\text{for all }B\in\mathbb R,$$ where $u_+=\max(u,0)$. This is the classical scalar convex-order characterization [Theorems 3.A.1 and 3.A.4](https://doi.org/10.1007/978-0-387-34675-5); see also [Theorem 5](https://www.vmsta.org/journal/VMSTA/article/99/text) and Junk's Remark 3.3. In particular the call inequalities and equal means give a coupling of the two variables $A=Z_t^p,B'=Z_t^q$ with $\mathbb E[B'\mid A]=A$. Conditional Jensen gives the comparison for nonnegative extended convex tests: if a conditional expectation of such a test is finite, the conditional law is supported on the effective interval, where a supporting line at an interior barycenter proves Jensen; at a finite boundary barycenter the law must be concentrated there. If the conditional expectation is infinite there is nothing to prove.

Every proper source concave test $f$ has an affine majorant $\ell$ (a supporting line at an interior point of its effective interval, or any finite affine majorant if that interval is a singleton). Hence $\ell-f$ is a nonnegative extended convex Borel function. Subtract its extended expectation from the finite affine expectation, which is the same in both laws by (1). This proves the stated convention even for tests taking the value $-\infty$; the identically $-\infty$ test is automatic. The converse follows by the concave negatives of the positive-part tests. Thus the direction in (2) is exactly the source's direction.

Junk's Theorem 3.1 and Corollary 3.2 give convolution as a sufficient condition for universal comparison. Section 5.2 (2018 preprint pp. 18–20) asks for a full characterization, and Conjecture 5.2 proposes ordinary majorization when the two laws are compactly supported, symmetric and unimodal. Here $p\preceq_M q$ means that the leading cumulative sums of the decreasingly sorted coefficients of $p$ are no larger than those of $q$. We answer the characterization question at each positive horizon and refute the proposed equivalence.

**Theorem 1**. *Let $p,q$ be arbitrary probability distributions on $\mathbb Z$, and fix an integer $t\geq1$. The following are equivalent.*

1.  *$Z_t^q\preceq_{\rm cv}Z_t^p$ for every environment satisfying (A1)–(A2) at that horizon.*

2.  *$p=q*r$ for some probability mass function $r$ on $\mathbb Z$.*

3.  *The comparison holds for all strictly positive bounded environments whose first row is a uniformly randomly shifted deterministic periodic sequence and whose later rows are identically one.*

*If $p,q$ are supported in $[-K,K]\cap\mathbb Z$ with integer $K\geq1$, a single fixed period $N\geq6K+1$ suffices in item 3. Equal finite support diameters force $r$ in item 2 to be a point mass; if both laws are centered symmetric, they must coincide in this case.*

*Proof.* *Sufficiency.* This is Junk's path-convolution mechanism [Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/1811.03684v1). If $p=q*r$, a $p$-walk has the law of $Y+H$, where $Y,H$ are independent walks of laws $q,r$, started at zero, because the increments of their sum are independent with convolution law $p$. Expanding the nonnegative sums over their increments gives, for fixed $W$, $$Z_t^p(W)=\mathbb E_H Z_t^q(\theta^H W).$$ Almost surely all shifted partitions occurring in the countable sum are finite, by (A1) and (1). For $B\geq0$, Jensen's inequality for the positive part, followed by integration over the environment and shift invariance for every fixed path $h$, proves (2). For $B<0$ the two expectations in (2) are equal by (1). This gives item 1 from item 2; item 1 immediately implies item 3.

*A finite cyclic quotient.* For a positive integer $N$, write $G_N=\mathbb Z/N\mathbb Z$, and denote by $p_N,q_N$ the pushforwards modulo $N$. Let $\tau_u q_N(j)=q_N(j-u)$ and $C_N=\operatorname{conv}\{\tau_u q_N:u\in G_N\}$.

Suppose $p_N\notin C_N$. Strict finite-dimensional separation gives a real coefficient vector $f$ and $B\in\mathbb R$ such that $$\langle p_N,f\rangle>B>
 \langle\tau_u q_N,f\rangle\qquad(u\in G_N).$$ The hull is compact. Add a sufficiently large constant to $f$ and the same constant to $B$; since the probabilities have total mass one, the inequalities persist and $f>0$.

For $U$ uniform on $G_N$, let $W_1(i)=f(i+U\bmod N)$ and $W_s(i)=1$ for $s\geq2$. Every deterministic shift merely translates the uniform phase $U$, so this is a strictly positive bounded environment allowed by item 3. Its partitions at every $t\geq1$ are $$Z_t^p=\sum_{j\in G_N}p_N(j)f(j+U),\qquad
 Z_t^q=\langle\tau_U q_N,f\rangle .$$ The first exceeds $B$ at $U=0$, whereas the second is always below $B$. Thus $\mathbb E(Z_t^p-B)_+>0=\mathbb E(Z_t^q-B)_+$, contrary to (2). Consequently item 3 implies membership of $p_N$ in $C_N$, or equivalently $$\tag{3}
 p_N=q_N*r_N
 \quad\text{for a probability }r_N\text{ on }G_N.$$ The convex weights are precisely the convolution probability. This finite orbit criterion is the classical group-majorization mechanism [Giovagnoli and Wynn](https://doi.org/10.1016/0024-3795(85)90190-9) and their [cyclic case](https://doi.org/10.1016/S0024-3795(96)90013-0); our environment realizes its separating linear tests as actual partition comparisons.

*Bounded support, one period.* Suppose both supports lie in $[-K,K]$ and $N>6K$. Choose $q_0$ with $q(q_0)>0$. If $r_N(u)>0$, nonnegativity in (3) forces $q_0+u$ modulo $N$ into the support of $p_N$. Therefore $u$ has a representative $x-q_0\in[-2K,2K]$ for some $x$ in the support of $p$. Such a representative is unique because $N>4K$.

Define $r(z)=r_N(z\bmod N)$ on $[-2K,2K]$ and zero elsewhere. The preceding argument proves total mass one. For $|k|\leq3K$, every nonzero summand $q(i)r_N(k-i\bmod N)$ has $|k-i|\leq4K$. Its representative $z\in[-2K,2K]$ satisfies $|(k-i)-z|\leq6K<N$, and congruence forces $k-i=z$. Regrouping the cyclic convolution over the integer $q$-coefficients hence gives $$p(k)=p_N(k\bmod N)=\sum_i q(i)r(k-i).$$ The first equality uses injectivity on $[-3K,3K]$. Both sides vanish outside that interval, proving the single-period assertion. If the finite supports have equal diameters, then for every $u$ with $r(u)>0$ the extremal support points of $q$, shifted by $u$, are in the support of $p$. Equal diameters force $u=\min\operatorname{supp}p-\min\operatorname{supp}q$. Thus $r$ is a point mass; centered symmetry forces $u=0$.

*Arbitrary supports.* For each $N$ take $r_N$ from (3). Regard $w_N(k)=r_N(k\bmod N)$ as a periodic function on the integers, rather than a probability on the integers. These functions lie in the compact metrizable product $[0,1]^{\mathbb Z}$. Along a subsequence $N_j\to\infty$ let $w_{N_j}(k)\to r(k)$ for every $k$. The function $r$ is nonnegative, and if $S\subset\mathbb Z$ is finite then reduction modulo $N_j$ is eventually injective on $S$. Hence $$\sum_{k\in S}r(k)=\lim_j\sum_{k\in S}w_{N_j}(k)\leq1.$$ So $r$ is a summable subprobability. For each fixed $k$, grouping the cyclic sum in (3) over the integer $q$-coefficients gives $$\sum_i p(i)\mathbf1_{\{i\equiv k\ (\bmod N)\}}
 =\sum_i q(i)w_N(k-i).$$ The indicators on the left tend pointwise to $\mathbf1_{\{i=k\}}$. The summands on the two sides are dominated by the summable masses $p(i)$ and $q(i)$, respectively. Dominated convergence along the subsequence thus yields $p(k)=\sum_i q(i)r(k-i)$. In fact no mass is missing in the limit: sum the identity over $k$ and interchange the nonnegative sums to obtain $$1=\sum_k p(k)=\sum_i q(i)\sum_k r(k-i)=\sum_k r(k).$$ Therefore $r$ is a probability and $p=q*r$. This completes the proof at each horizon. □

## Refutation of ordinary majorization

**Proposition 1**. *There are symmetric unimodal compactly supported laws $p\preceq_M q$ for which $Z_t^q\not\preceq_{\rm cv}Z_t^p$ at every positive horizon, even for strictly positive bounded fields having a geometrically strongly mixing spatial first row.*

*Proof.* Take the laws with values on $-1,0,1$, respectively, $$p=(3/10,2/5,3/10),\qquad q=(1/4,1/2,1/4).$$ The sorted leading sums are $2/5\leq1/2$, $7/10\leq3/4$ and $1=1$. Both laws are symmetric, with strictly larger central than neighboring mass, and zero elsewhere, so satisfy (A3) of Conjecture 5.2. Let $S$ be a uniform sign, fix $0<c<1$, and take $W_1(i)=1+cS(-1)^i$, with unit later rows. This is the period-two test; translations of the first row preserve or flip $S$, so (A1) holds, and (A2) is immediate. For every $t\geq1$, $$Z_t^p=1-cS/5,\qquad Z_t^q=1 .$$ The means are one but the respective second moments are $1+c^2/25$ and $1$. The source concave test $z\mapsto-z^2$ gives a strict reversal of the proposed inequality. This already refutes the original conjecture.

*A geometrically mixing spatial row.* Take the stationary two-sided Markov chain $(S_i)_{i\in\mathbb Z}$ on signs with transition matrix $P(x,y)=\delta$ if $x=y$ and $1-\delta$ otherwise ($0<\delta<1$). It has uniform stationary marginal because its transition matrix is doubly stochastic. The classical two-sided law exists with consecutive cylinder masses $\frac12\prod_j P(s_j,s_{j+1})$ [§10.5, preprint p. 61](https://arxiv.org/pdf/1009.3248v2#page=61). Since all transition probabilities are positive, the chain is irreducible and aperiodic; Bradley's theorem [Theorem 3.1](https://arxiv.org/pdf/math/0511078v1#page=12) gives exponential strong mixing. For $\rho=2\delta-1$, direct multiplication of the two-by-two transition matrices gives $$P^m(x,y)=\tfrac12(1+xy\rho^m).$$ Together with the uniform marginal this implies $\mathbb ES_i=0$ and $\mathbb ES_iS_j=\rho^{|i-j|}$.

Use the actual field $W_1(i)=1+cS_i$ and unit later rows. Its weights belong to $[1-c,1+c]$; stationarity and boundedness give (A1),(A2). The row inherits exponential strong mixing for all past and future events, since their preimages under the coordinate map $S_i\mapsto1+cS_i$ are measurable events in the corresponding past and future of the sign chain.

For a three-site law $(a,b,a)$, $2a+b=1$, the partition at every positive horizon is $$Z_t=1+c(a S_{-1}+b S_0+a S_1).$$ Expansion of the square using the two-time correlations gives $\mathbb EZ_t=1$ and $$c^{-2}\operatorname{Var}(Z_t)=2a^2+b^2+4ab\rho+2a^2\rho^2 .$$ For $p,q$ the variance formula is respectively $$\begin{aligned}
 c^{-2}\operatorname{Var}(Z_t^p)&=17/50+(12/25)\rho+(9/50)\rho^2,\\
 c^{-2}\operatorname{Var}(Z_t^q)&=3/8+(1/2)\rho+(1/8)\rho^2.
\end{aligned}$$ Their difference, after dividing by $c^2$, is $(\rho-1)(11\rho+7)/200$, strictly positive when $0<\delta<2/11$. Hence the same negative-square concave test disproves the comparison. □

The proof is for the source's spatially correlated environment class, not the narrower model of independent spatial sites. It does not impose time stationarity. Junk's Proposition 5.1 gives ordinary majorization as necessary, using periodic rows. The new necessity argument instead tests all linear separators of the cyclic orbit hull. The source's result for a regular tree (Section 5.3) is unaffected. In later work, Li, Sun, Wei and Zhang [Lemma 3.3, Eq. (3.15)](https://arxiv.org/html/2612.47175v1) use the source's concave comparison to delete a disorder row in an independent space–time environment with simple symmetric increments. That formalized result addresses full-path overlap, not the universal comparison criterion. No earlier exact answer was located in our searches.

## Verification {#verification .unnumbered}

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9601d420a9c1a5ca80e32af0c2cb9e9474a3273a/results/probability-and-statistics/junk-polymer-concave-order-convolution-criterion/lean) verifies the actual path and environment laws, the finite mean identity, convolution sufficiency and the necessary cyclic-orbit condition, both lifts to the integers, the equal-diameter conclusion, and the original explicit negative-square counterexample without additional mathematical premises in these arguments. The full concave-order characterization uses the established scalar call-order characterization, including the martingale-coupling formulation and extended convex-test application described above. For the strengthened mixing counterexample it additionally uses the established existence of the two-sided stationary Markov law and the exponential strong-mixing theorem. The actual field transformation and all moment and variance comparisons are verified. These three inputs are explicit theorem arguments; all nineteen modules were independently replayed.

Earlier formalizations of classical inputs include Daniel Lyng's [compact-support Strassen theorem](https://github.com/danlyng/Econlib/blob/003655ccf010cdf44c4f67d6675167b54ce0e9df/Econlib/Probability/Order/Strassen.lean#L92) (July 2026); the [call-order and martingale-coupling equivalence on the real line](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/ConvexOrder/MartingaleStrassen.lean#L921) in Google DeepMind's PaperLib (December 2026); and its [two-state transition powers](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/MarkovChain/TwoState.lean#L348) and one-sided stationary path law. StatLean also proves an [exponential mixing bound from a geometric transition envelope](https://github.com/StatLean/Stat-Lean/blob/b972a0814e305fc132179660e3b2f9f1bfaf5b92/StatLean/TimeSeries/Mixing/MarkovBridge.lean#L3183) (November 2026), for an existing Markov process. These verify relevant parts of the classical inputs; they are not the complete extended-test translation, the full two-sided construction, or the polymer comparison theorem. None is imported by our development.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the counterexample and converse, then formalized the path laws, finite separation, lifts and moment calculations. The revision adopts the shorter compact coordinatewise limit from the formal proof.

## AI Reviewers {#ai-reviewers .unnumbered}

Separate AI reviewers checked the source question, the order direction, the admissible environment class, the full proofs and the scope of the classical inputs. The reviewer of the formal development independently replayed all nineteen modules. No human expert review is claimed.

## Revision history {#revision-history .unnumbered}

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/junk-polymer-concave-order-convolution-criterion/note.pdf) used centered representatives and tightness for arbitrary supports. This revision replaces that step by a compact coordinatewise limit, makes the scalar-order and geometric mixing inputs explicit, and records the formalization. The conclusions and their scope are unchanged.

## References

- Richard C. Bradley. Basic properties of strong mixing conditions. A survey and some open questions. *Probability Surveys* 2:107–144, 2005. [DOI](https://doi.org/10.1214/154957805100000104), [arXiv](https://arxiv.org/abs/math/0511078v1).
- A. Giovagnoli and H. P. Wynn. G-majorization with applications to matrix orderings. *Linear Algebra and its Applications* 67:111–135, 1985. [DOI](https://doi.org/10.1016/0024-3795(85)90190-9).
- A. Giovagnoli and H. P. Wynn. Cyclic majorization and smoothing operators. *Linear Algebra and its Applications* 239:215–225, 1996. [DOI](https://doi.org/10.1016/S0024-3795(96)90013-0).
- Alexander A. Gushchin and Dmitriy A. Borzykh. Integrated quantile functions: properties and applications. *Modern Stochastics: Theory and Applications* 4(4):285–314, 2017. [DOI](https://doi.org/10.15559/17-VMSTA88).
- Vojkan Jakšić, Claude-Alain Pillet, and Luc Rey-Bellet. Entropic fluctuations in statistical mechanics: I. Classical dynamical systems. *Nonlinearity* 24(3):699–763, 2011. [DOI](https://doi.org/10.1088/0951-7715/24/3/003), [arXiv](https://arxiv.org/abs/1009.3248v2).
- Stefan Junk. Comparison of partition functions in a space–time random environment. *Journal of Statistical Physics* 181(1):95–115, 2020. [DOI](https://doi.org/10.1007/s10955-020-02566-4), [arXiv](https://arxiv.org/abs/1811.03684v1).
- Zi'an Li, Rongfeng Sun, Ran Wei, and Hang Zhang. Full-path overlap for directed polymers in strong disorder, 2026. [arXiv](https://arxiv.org/abs/2612.47175v1).
- Moshe Shaked and J. George Shanthikumar. *Stochastic Orders*. Springer Series in Statistics, Springer, New York, 2007. [DOI](https://doi.org/10.1007/978-0-387-34675-5).
