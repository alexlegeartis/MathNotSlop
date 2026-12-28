# Optimal largest-spacing exponents under a rank-tail condition alone (2014)

**Status.** Complete affirmative answer to the explicit weakening of the hypothesis of Lemma 5.2 of Maillard–Paquette, independently reviewed. The original absolutely continuous component case and source's min-2 logarithmic exponent are prior. No universal extreme-value law is claimed.

## Historical source
Pascal Maillard and Elliot Paquette, *Choices and intervals*, [arXiv:1402.3931v1, p. 16 (2014)](https://arxiv.org/pdf/1402.3931v1#page=16), repeated [v2 pp.17–18](https://arxiv.org/pdf/1402.3931v2#page=17), published Israel J. Math. 212 (2016), 337–384, [DOI](https://doi.org/10.1007/s11856-016-1289-6). The precise question is whether the optimal largest-spacing exponent in Lemma 5.2 holds under tail condition (D) alone, removing its lower derivative bound on an absolutely continuous component of the rank distribution. Lemma 5.1 under (D) gave only exponent α<1/(κ+1), while Lemma 5.2 with the stronger hypothesis proved α<1/κ. In the discrete chain, (D) is $p(s)=1-\Psi(1-s)\ge c s^\kappa$, κ≥1. The source Poissonization is event intensity $e^t dt$.

> **Paraphrase of the original question.** Does the optimal largest-spacing exponent hold under condition (D) alone, without the derivative lower bound on an absolutely continuous component of the choice distribution?
>
> [Original source](https://arxiv.org/pdf/1402.3931v1#page=16)

## Theorem and quantitative companion

Start from any finite partition of [0,1] into intervals (positive lengths; zero-length intervals if present can be ignored). At each step let D_n(x)=sum_{length l_i≤x} l_i be the size-biased empirical CDF. Draw u with CDF Psi on (0,1], choose an interval with length D_n^{-1}(u) (uniform tie choice as in the source), and split it at an independent uniform relative location. Let L_n be the largest length. Set
\[
 p(s)=1-\Psi(1-s),\quad 0<s\le1,\qquad
 T_\ell=\inf\{n\ge0:L_n\le \ell\},\quad 0<\ell\le1.
\]
Assume first p(s)>0 for every s>0. The expected threshold time obeys the uniform bound, for every starting partition,
\[
 \mathbb ET_\ell\le B(\ell):=
 \frac1{p(\ell/2)}+\frac2\ell\int_{\ell/2}^1\frac{ds}{p(s)}. \tag{1}
\]
If L_0>ell and ell≤1/2, then for every integer n≥0,
\[
 \Pr(T_\ell\le n)\le n\,p(2\ell). \tag{2}
\]
Under source (D), there are constants depending only on c,kappa such that
\[
 B(\ell)\le\begin{cases}
 (2^\kappa/c)\ell^{-\kappa}(1+1/(\kappa-1)),&\kappa>1,\\
 (2/c)\ell^{-1}[1+\log(2/\ell)],&\kappa=1.
 \end{cases} \tag{3}
\]
The complete original conjecture follows:
\[
 \Pr(\text{for all sufficiently large }n,\ L_n\le n^{-\alpha})=1
 \qquad (0<\alpha<1/\kappa).
 \tag{4}
\]
Under the source's Poissonization, for every such alpha the largest actual spacing at continuous time t is almost surely at most exp(-alpha t) eventually. No density, continuity or smoothness of Psi is needed.

Further, if for some kappa>1 one has p(s) comparable to s^kappa near zero, then
\[
 \frac{\log L_n}{\log n}\longrightarrow -\frac1\kappa
 \quad\text{a.s.}
 \tag{5}
\]
and the family n^(1/kappa)L_n is tight and bounded away from zero in probability, with exponentially decaying upper tail in the kth power, uniformly for large n. This includes every real min-k process with k>1; the source already stated the min-2 logarithmic exponent on p. 6 (Psi(u)=1-(1-u)^k). It proves the exact order in probability for that class (not convergence to a limiting extreme-value law or a deterministic equivalent). The limiting empirical interval distribution's tail asymptotic in the source already suggests this order; we do not claim new tail asymptotics for that distribution.

## Proof

### 1. Count remaining splitting work rather than the largest interval alone

Fix threshold ell. For any state define the long-interval total mass and splitting potential
\[
 A=\sum_{l_i>\ell}l_i,\qquad
 W=\sum_{l_i>\ell}(2l_i/\ell-1).
\]
Then W=0 iff A=0 iff L≤ell; whenever nonzero, W>1 and
\[
 A/\ell\le W\le2A/\ell\le2/\ell.
\]
The inequality W≥A/ell follows separately for every l_i>ell. Atoms in Psi or ties among lengths cause no issue: under the generalized inverse CDF convention, the event selected length>ell is exactly u>D_n(ell)=1-A. Thus the conditional probability of choosing some long interval is exactly p(A). This holds also at A=1 since Psi(0)=0. Short interval splits never change A or W because both children remain short.

Consider a chosen long interval l>ell and let U be its uniform split fraction. The child lengths Ul,(1-U)l. Write f(x)=(2x/ell-1)1_{x>ell}. The potential drop is f(l)-f(Ul)-f((1-U)l). If both children exceed ell, this drop equals 1. If exactly one exceeds ell, the drop equals twice the omitted child's length divided by ell, which is nonnegative. If neither exceeds ell, the drop is f(l)>1. Hence W is pathwise nonincreasing (also for short splits). Furthermore, uniformity gives the exact conditional expected child contribution
\[
 \mathbb E[f(Ul)+f((1-U)l)]
 =\frac2l\int_\ell^l(2x/\ell-1)dx
 =2l/\ell-2.
\]
The expected drop given the length chosen is precisely 1 for every long interval, irrespective of how that interval was chosen; thus for the filtration of configurations,
\[
 \mathbb E[W_n-W_{n+1}\mid\mathcal F_n]=p(A_n) \tag{6}
\]
whenever W_n>0. This linear potential is also the elementary expected number of internal splits in uniform recursive fragmentation truncated at ell (a classical Kakutani-threshold work quantity); no claim to novelty of that expected-work identity itself is made. The new use is to combine the entire long mass with the rank-tail probability, not merely the one longest interval.

### 2. A concave stopping-time clock

The function p is nondecreasing. Define, on 0≤w≤2/ell,
\[
 G(w)=\int_0^w\frac{ds}{p((\ell/2)\max(1,s))}.
\]
It is finite, increasing, concave, and continuous: the denominator is bounded below by the positive p(ell/2), and the integrand is nonincreasing even if p has jumps. If W_n>0 then W_n>1, and W_{n+1}≤W_n. Pointwise,
\[
 G(W_n)-G(W_{n+1})
 \ge \frac{W_n-W_{n+1}}{p(\ell W_n/2)}.
\]
Indeed the integrand over the entire interval [W_{n+1},W_n] is at least the integrand at its right endpoint. From ell W_n/2≤A_n, Eq. (6) and monotonicity of p,
\[
 \mathbb E[G(W_n)-G(W_{n+1})\mid\mathcal F_n]
 \ge \frac{p(A_n)}{p(\ell W_n/2)}\ge1
\]
on n<T_ell. After T_ell both potentials are zero. Sum these conditional inequalities for the first N steps:
\[
 \mathbb E\sum_{n=0}^{N-1}\mathbf1_{\{n<T_\ell\}}
 \le G(W_0)-\mathbb E G(W_N)\le G(2/\ell).
\]
Monotone convergence gives E T_ell≤G(2/ell)=B(ell), using the substitution s↦ell s/2 in the integral from 1 to 2/ell. Thus T_ell finite almost surely and (1) holds without any prior assumption about hitting-time finiteness. This is a uniform bound over all finite starting partitions, independent of how many short intervals are initially present.

Under (D) one has p(s)≥c s^kappa for 0<s<1; at s=1, p(1)=1 and c≤1 by the limiting s↑1 lower bound and p≤1, so it remains valid. In the definition of G use integrand ≤(2/ell)^kappa c^-1 max(1,s)^(-kappa). Integrating for s from 0 to 2/ell gives precisely (3), with the upper limit enlarged to infinity when kappa>1.

### 3. Complete original conclusion

Fix alpha<1/kappa and choose beta with alpha<beta<1/kappa. For integers r≥1 set n_r=2^r, ell_r=2^{-beta r}. Monotonicity of L_n gives {L_{n_r}>ell_r}={T_{ell_r}>n_r}; Markov's inequality and (3) bound this probability by C 2^{-(1-beta kappa)r}, times a factor O(1+r) when kappa=1. The series converges. Borel–Cantelli gives L_{2^r}≤2^{-beta r} eventually almost surely. For 2^r≤n<2^{r+1}, L_n≤2^{-beta r}≤n^{-alpha} for all sufficiently large r. This proves (4). A countable sequence of exponents approaching 1/kappa implies the result simultaneously for every smaller exponent.

The source continuous-time process uses a Poisson random measure with time intensity e^t dt and independent rank/split marks; its event count N(t) is a rate-one Poisson process at time e^t-1. Thus N(t)/e^t→1 almost surely. The embedded chain is exactly the discrete process. Given any alpha<1/kappa choose beta strictly between; from L_{N(t)}≤N(t)^(-beta) eventually and N(t)≥e^t/2 eventually, obtain L_{N(t)}≤2^beta e^{-beta t}≤e^{-alpha t}. This is the exact original continuous-time statement. It holds for arbitrary Psi obeying (D), whether continuous, singular or atomic, and for kappa=1 including the endpoint exponent approached from below as requested.

### 4. Lower bound and sharp order for power tails

If initially L_0>ell, and the first passage to all lengths≤ell happens at some step n≥1, just before that step there must have been exactly one long interval. Otherwise the other long interval persists after a single split. Moreover that interval's length l must be at most 2ell, since its two child lengths sum to l and both must be ≤ell after splitting. Conditional on the preceding configuration, the chance of such a crossing at the next step is at most p(l)≤p(2ell), or zero if the configuration does not satisfy those conditions. Summing the conditional probabilities through time n proves (2). This argument applies to atoms and all tie conventions within a fixed length class.

Suppose p(s) is bounded above and below by positive multiples of s^kappa near zero, with kappa>1. By monotonicity its lower bound extends (with a possibly smaller constant) to all (0,1]; its upper bound is needed only for small s. We have already proved upper exponent (4). For beta>1/kappa, use ell_r=2^{-beta r}; for large r it is less than L_0 and half the domain length. Then (2) gives
\[
 \Pr(L_{2^r}\le2^{-\beta r})\le C\,2^{(1-\beta\kappa)r}.
\]
The series converges; Borel–Cantelli and monotone interpolation yield liminf log L_n/log n≥-1/kappa. For the interpolation, if 2^r≤n<2^{r+1}, then L_n≥L_{2^{r+1}}>2^{-beta(r+1)} eventually, implying the lower exponent after r→∞. Together with (4), and a countable beta↓1/kappa sequence, this proves (5).

For any t>0 fixed and ell=t n^{-1/kappa}, eventually ell<L_0 and ell≤1/2. Bound (2) gives
\[
 \Pr(n^{1/\kappa}L_n\le t)\le C_0 t^\kappa.
\]
For the upper tail, choose a uniform mean bound B(ell)≤C_1 ell^{-kappa} from (3). The process is Markov on finite partitions and the bound holds from every such configuration. At each block of \(M=\lceil 2C_1\ell^{-\kappa}\rceil\) time steps, conditional on T_ell not yet occurring, the chance of failing to hit within the next block is ≤1/2 by the same uniform mean bound and Markov's inequality. Therefore
\[
 \Pr(T_\ell>n)\le 2^{-\lfloor n/M\rfloor}.
\]
For 0<ell≤1, M≤(2C_1+1)ell^{-kappa}, so for ell=t n^{-1/kappa}≤1 this is bounded by \(2\exp[-c_1 t^\kappa]\), where \(c_1=\log(2)/(2C_1+1)\); for ell>1 the event is impossible. This proves the claimed tightness including the strong upper tail, and uniform positive moments of all fixed orders for the rescaled length. In particular for each fixed exponent q>0 the qth moments of L_n are of order n^{-q/kappa} by upper-tail integration and the lower-tail inequality.

The condition holds exactly for the source min-k process (any real k>1), where p(s)=s^k. Its limiting non-size-biased empirical interval tail asymptotic from the source indicates the n^{-1/k} scale; the proof here does not assume convergence controls extreme spacings. The result gives matching order in probability and sharp a.s. log exponent, not an extreme-value distribution or a deterministic a.s. ratio limit.

More generally, (1) and (2) apply to arbitrary positive p, including tails not satisfying a polynomial lower bound; no universal asymptotic scale is claimed for arbitrary irregular p. For example, if p is regularly varying at zero with index kappa>1, Karamata's integral theorem applied to (1) gives B(ell)=O(1/p(ell)) and (2) yields matching lower order in probability for T_ell. This is an optional direct corollary; the power bound proof above needs no regular variation theorem.


## Related Work
The expected splitting-work identity is classical in the Kakutani largest-interval fragmentation setting, cf. Lootgieter (1977), Proposition 1.2, van Zwet (1978), and Daly–Wade (2026), Proposition 2.1. Here it is combined with the entire rank-tail mass in the general choice process. Junge (2015) and Maillard–Paquette (2022) concern equidistribution. Source p. 6 already states the min-2 logarithmic exponent, and the smooth-case upper bound is prior. The new answer is the tail-only result for arbitrary rank CDF, plus the quantitative stopping-time/tightness statements; no general empirical-tail-to-extreme conjecture or full limit law is claimed.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot. No human or proof-assistant verification claimed.
