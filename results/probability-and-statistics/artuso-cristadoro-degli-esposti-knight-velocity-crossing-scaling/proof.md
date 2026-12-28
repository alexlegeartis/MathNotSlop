# Sparre–Andersen scaling at an actual velocity crossing (2014)

## Historical question

> **Paraphrase of the original question.** Does Sparre–Andersen scaling persist when steps with correlated displacements and durations are continuously traversed?
>
> [Original source](https://arxiv.org/pdf/1401.5685v1#page=6)

[Artuso–Cristadoro–Degli Esposti–Knight (2014), v1 p. 6](https://arxiv.org/pdf/1401.5685v1#page=6), repeated in [v2 p. 5](https://arxiv.org/pdf/1401.5685v2#page=5), explicitly ask whether Sparre–Andersen scaling persists when displacements are continuously traversed with correlated displacements and durations, mentioning the specific correlated-waiting clock of Chechkin–Hofmann–Sokolov. We give one full answer for the symmetric iid paired model and the cited clock, rather than a classification of arbitrary dependent processes. We distinguish survival scaling from pointwise density scaling.

## A. Complete answer for iid paired marks

Let S_n=sum_{i≤n}X_i, S_0=0, C_n=sum_{i≤n}T_i, C_0=0, and H=inf{n≥1:S_n>0}. By classical Sparre–Andersen, H finite a.s. and
\[
 q_n=\Pr(H>n)=\binom{2n}{n}4^{-n},\qquad q_n\sim(\pi n)^{-1/2}.
\]
The marks are independent across i, symmetric in X conditional on T, X finite non-atomic, T finite and strictly positive almost surely. C_n→∞ a.s. by iid positivity. At physical time between C_{i-1},C_i, interpolate S_{i-1} linearly to S_i. Define the first entry time into the positive side as its infimum τ. Then
\[
 \tau=C_{H-1}+T_H\frac{-S_{H-1}}{X_H},\qquad
 C_{H-1}\le\tau\le C_H.
\]
At H=1 the fraction is zero, giving the possible atom at τ=0. For H>1 almost surely S_{H-1}<0 and S_H>0 (continuous independent increments rule out exact zero), so the coefficient lies in (0,1). Before step H there can be no sign crossing during linear interpolation. Thus this is exactly the source's continuous crossing, not endpoint approximation.

Put c(s)=E exp(-sT), d(s)=1-c(s). For each s>0, 0<c(s)<1. Then
\[
 \frac12\sqrt{d(s)}\le 1-\mathbb E e^{-s\tau}\le\sqrt{d(s)}. \tag{1}
\]
Writing μ=E T∈(0,∞], one has the sharp criterion
\[
 \mu<\infty\quad\Longleftrightarrow\quad
 \Pr(\tau>t)\sim\sqrt{\mu/\pi}\,t^{-1/2}
 \quad\text{for a finite positive SA constant}. \tag{2}
\]
More precisely, if μ=∞, the survival function cannot even be O(t^-1/2) as t→∞. Thus genuine velocity interpolation leaves the finite-mean survival amplitude exactly as in the endpoint model, even with arbitrary dependence inside symmetric iid pairs. If d(s) is regularly varying as s↓0 with index a∈[0,1], then the survival tail is comparable to sqrt(d(1/t)). In particular heavy-tail T of index 0<a<1 yields the modified order t^(-a/2) times the square root of the slowly varying factor; this order in the constant-speed regular Lévy-walk class is already stated in the later literature and not newly claimed there. The generalized paired-mark comparison is the result.

### Proof of (1) and finite-mean asymptotic

For s>0, the tilted paired probability law is e^(-sT)/c(s) times the original law. It preserves independence across steps and symmetry/non-atomicity of the marginal X law. Applying classical SA to its endpoints,
\[
 \mathbb E(e^{-s C_n};H>n)=c(s)^n q_n,\qquad
 U(s):=\sum_{n\ge0}\mathbb E(e^{-s C_n};H>n)=\frac1{\sqrt{1-c(s)}}.
\]
The completed-endpoint transform also follows by telescoping the stopped cumulative clock:
\[
 1-\mathbb E e^{-sC_H}
 =\sum_{n\ge1}\mathbb E[e^{-s C_{n-1}}(1-e^{-sT_n});H\ge n]
 =d(s)U(s)=\sqrt{d(s)}. \tag{3}
\]
The event H≥n equals survival until n−1 and is independent of the nth pair; nonnegative sums justify Tonelli. Formula (3) is the source's known Eq. (13), here restated to fix conventions.

To control the difference between the completed and pre-cross clocks, use
\[
 \Delta(s):=\mathbb E[e^{-s C_{H-1}}(1-e^{-sT_H})]
 =\sum_{n\ge1}\mathbb E[e^{-s C_{n-1}}(1-e^{-sT_n});H=n].
\]
The crossing event H=n requires H≥n and X_n>0 (as S_{n-1}≤0). Spatial symmetry of the joint law and no atom at X=0 imply
\[
 \mathbb E[(1-e^{-sT})\mathbf1_{\{X>0\}}]=d(s)/2.
\]
Independence of the nth pair from the history therefore gives
\[
 0\le\Delta(s)\le \tfrac12 d(s)U(s)=\tfrac12\sqrt{d(s)}.
\]
Since \(1-\mathbb E e^{-sC_{H-1}}=\sqrt{d(s)}-\Delta(s)\), the actual τ sandwich gives (1).

If μ<∞, for fixed M>0 split the defining expectation of Δ by T_H≤M vs T_H>M. On the first event it is ≤sM. For the second sum, discard the specific crossing requirement but keep H≥n, using \(1-e^{-sT}\le sT\), to get
\[
 \Delta(s)\le sM+s\,\mathbb E[T;T>M]\ U(s).
\]
Since d(s)∼μs by dominated convergence, dividing by sqrt(d(s)) and taking s↓0 gives limsup of the ratio ≤E[T;T>M]/μ. Let M→∞. Thus Δ=o(sqrt(d)), and the sandwich yields
\[
 1-\mathbb E e^{-s\tau}\sim\sqrt{\mu s}.
\]
For the monotone survival function \(R(t)=\Pr(\tau>t)\), Tonelli gives \(1-\mathbb E e^{-s\tau}=s\int_0^\infty e^{-st}R(t)dt\). Karamata's Tauberian theorem for the cumulative integral followed by the monotone density theorem (valid since R is nonincreasing) yields \(R(t)\sim\sqrt{\mu/\pi}\,t^{-1/2}\). The atom at zero is irrelevant in this formula. This uses monotonicity of the survival function, NOT of its derivative.

If μ=∞, monotone convergence gives d(s)/s→∞ as s↓0. From (1), the transform deficit divided by sqrt(s) tends to infinity. Were R(t)=O(t^-1/2), its Laplace integral times s would be O(sqrt(s)) (split at a fixed finite time, and integrate t^-1/2 explicitly); contradiction. This proves sharp necessity, with no tail regularity assumption.

### Regularly varying heavy durations: two-sided survival comparison

Suppose d(s) regularly varying at zero with index a∈[0,1]. Set \(g(t)=\sqrt{d(1/t)}\), regularly varying at infinity of index -a/2. By (3), Karamata and monotone density applied to completed-clock survival R_+(t)=P(C_H>t), which is monotone, give
\[
 R_+(t)\sim g(t)/\Gamma(1-a/2).
\]
Thus R(t)≤R_+(t)=O(g(t)). To prove the matching lower bound with no unjustified Tauberian equivalence from mere comparability, fix a large constant M>1 and let s=1/(Mt). The integral over [0,t] is at most \((Mt)^{-1}\int_0^t R_+(u)du\), asymptotically at most \([1/((1-a/2)\Gamma(1-a/2))+o(1)]g(t)/M\) by Karamata's integral theorem (since a/2≤1/2<1). The rest over [t,∞) is no larger than R(t)e^(-1/M), by monotonicity. By (1), the entire integral times s is at least g(Mt)/2∼M^(-a/2)g(t)/2. Choose M large enough that this positive coefficient exceeds twice the upper coefficient of the first part (which is O(1/M)); then R(t)≥b g(t) eventually for some b>0. This proves the claimed two-sided order, not an exact heavy-tail constant. If P(T>t)∼t^-a L(t), 0<a<1, the standard Abelian Laplace relation d(s)∼Gamma(1-a)s^a L(1/s) gives the stated power law comparison. No exact density asymptotic follows without additional conditions.

## B. Literal pointwise density universality fails even for smooth iid finite-mean joint laws

The SA density claim under the source's unqualified symmetry and continuity assumptions is false. Construct a symmetric smooth probability density on R×(0,∞) as follows. A base component of probability w_0>0 has |X| in (1,2), T in (1,2), with smooth compactly supported product bump density in these open intervals. The sign of X is independent fair. For m≥2 put t_m=2^m, ε_m=2^(-2m), and w_m=2^(-2m-2), whose sum is <1; let w_0=1-sum w_m. The component m has independent positive-magnitude and time bumps, supported in
\[
 |X|\in(\varepsilon_m/4,\varepsilon_m/2),\quad
 T\in(t_m,t_m+\varepsilon_m),
\]
again with independent fair sign. For example take normalized strictly positive interior C∞ bump functions compactly supported in each indicated rectangle, extend by zero, and reflect the positive spatial bump. The supports of distinct positive-time components are disjoint in time, and every compact set in R×(0,∞) meets only finitely many components because t_m→∞. Their weighted sum therefore defines a genuine C∞ joint density, symmetric in X, with non-atomic X. Total mass one, E T≤2w_0+sum_m w_m(t_m+ε_m)<∞. The marginal of X may concentrate near zero but is non-atomic; joint density is smooth including at X=0 for each finite T because the sum is locally finite. The velocity is X/T, finite and nonzero a.s. Actual steps are drawn independently from this paired law.

Consider the event the first pair is from component m with negative sign and the second from the base component with positive sign. It has probability w_m w_0/4. The walk is negative at its first endpoint, positive at its second because |X_1|≤ε_m/2<1<X_2. The actual crossing time then is
\[
 \tau = T_1+|X_1|T_2/X_2\in(t_m,t_m+2\varepsilon_m).
\]
Thus the crossing probability in this window is at least w_m w_0/4, of order 2^-2m, whereas if any density of the positive-time part obeyed \(f(t)=O(t^{-3/2})\) eventually (even almost everywhere), its interval mass would be bounded by \(2C\varepsilon_m t_m^{-3/2}\). The ratio diverges, because w_m/ε_m=1/4 and t_m→∞. This is a genuine density obstruction even though (2) holds for the survival tail.

For completeness τ has no singular part on positive times in this example. Conditional on the X-sequence through H=n≥2 and times before the final step, T_H has a conditional density because the pairs have joint density and are independent across i; its coefficient -S_{n-1}/X_n lies strictly between 0 and 1 a.s., so the conditional positive crossing law has a density. Integrating over the other variables and summing n≥2 preserves absolute continuity, while n=1 yields the known atom at 0. No density representative can obey the proposed universal asymptotic. If the density is eventually nonincreasing, the monotone density theorem applied to the regularly varying survival from (2) would restore f(t)∼sqrt(μ/π)/(2t^(3/2)); such a regularity assumption is extra and is not in the original broad question.

## C. Correlated step-times in the specifically cited stable-memory model

The broader clause of ACDEK explicitly cites A. V. Chechkin, M. Hofmann, I. M. Sokolov, *Continuous-time random walk with correlated waiting times*, Phys. Rev. E 80 (2009), 031112, DOI 10.1103/PhysRevE.80.031112, arXiv:0908.0885, https://arxiv.org/pdf/0908.0885#page=8 (172214B SHA b591a25183e9e3c4ffaa34853dbcef059ffd4a6e11c57fdfe73882f8089879d5). Their discrete Eq. (19) uses a moving weighted sum of past iid positive stable waiting variables; correlated waiting times start at j=0, not stationarity. Their continuous-clock version Eqs. (20)–(26) gives known stable marginal scale. The source studies mean squared displacement, not this crossing statistic. We retain the discrete iid symmetric X increments of ACDEK (independent of this whole clock), and use exactly that discrete memory construction with indices shifted to first step i=1. This gives a precise answer to the cited interstep-dependent example without arbitrary dependence claims.

Fix 0<a<1, iid positive strictly a-stable innovations \(Z_j\), j≥0, with Laplace transform exp(-s^a), independent of iid symmetric non-atomic finite jumps X_i. Take \(M(r)>0\) on integers r≥0 and define waiting durations
\[
 T_i=\sum_{j=0}^{i-1}M(i-1-j)Z_j,\qquad i\ge1.
\]
This is CHS Eq. (19), shifted by one. For the power kernel given there as M(k)=k^-β, 0<β<1, take a finite positive lag-zero value, or M(r)=(r+1)^(-β); the asymptotic is the same. Their normalized exponential kernel is M(r)=(1-q)q^r, 0<q<1. They explicitly choose a one-sided stable waiting innovation, so infinite mean and nonstationarity of the accumulated-memory waiting times are features of the cited example, not imposed outside its scope.

Let \(W_m=\sum_{r=0}^m M(r)\). Then
\[
 C_n=\sum_{j=0}^{n-1} W_{n-1-j} Z_j\ \stackrel{d}{=}\
 b_n Z,\qquad b_n=\left(\sum_{m=0}^{n-1}W_m^a\right)^{1/a},
\]
where Z is a standard positive a-stable variable. This follows by multiplication of independent Laplace transforms; it does not assert independence of C_n across n. The clock increases and is nonexplosive in the physical sense \(C_n\to\infty\), because \(T_i\ge M(0)Z_{i-1}\) and the sum of iid positive variables diverges a.s. With H the first positive endpoint index, independence of the full clock from X gives
\[
 C_H\stackrel{d}{=}b_H Z,\quad C_{H-1}\stackrel{d}{=}b_{H-1}Z
\]
using Z independent of H in the marginal product representation, by conditioning on each integer H. This is not a joint coupling assertion; the original process supplies the pathwise actual crossing sandwich \(C_{H-1}\le\tau\le C_H\), and equal asymptotics of the bounding tails are enough.

If \(b_n\sim b n^h\) with b>0, h>0 and \(\delta=1/(2h)<a\), the SA law of H gives
\[
 \Pr(b_H>x)\sim b^\delta x^{-\delta}/\sqrt\pi,
 \qquad
 \Pr(b_{H-1}>x)\sim b^\delta x^{-\delta}/\sqrt\pi .
\]
This follows by monotone inversion of the strictly increasing b_n (ignore b_0=0). Both tails are bounded by C x^-δ for all x>0, after enlarging C at bounded x. A positive stable variable has finite δ-moment for δ<a, explicitly
\[
 \mathbb E Z^\delta=\frac{\Gamma(1-\delta/a)}{\Gamma(1-\delta)}.
\]
One proof uses \(x^\delta=\delta/\Gamma(1-\delta)\int_0^\infty(1-e^{-ux})u^{-1-\delta}du\) for 0<δ<1, applies Tonelli, then substitutes y=u^a and integrates by parts. Conditional on Z, x^δ times the tail probability of either product converges to b^δ Z^δ/√π and is dominated by C Z^δ. Dominated convergence and the crossing sandwich therefore prove the exact continuous crossing survival
\[
 \Pr(\tau>t)\sim \frac{b^\delta}{\sqrt\pi}
 \frac{\Gamma(1-\delta/a)}{\Gamma(1-\delta)}\,t^{-\delta}. \tag{4}
\]

For the normalized exponential memory, W_m→1 and b_n∼n^(1/a), so h=1/a, δ=a/2, b=1. For the discrete power memory \(M(r)\sim r^{-\beta}\), \(0<\beta<1\), integral comparison gives W_m∼m^(1-β)/(1-β) and
\[
 b_n\sim b n^{h},\quad
 b=\frac{1}{1-\beta}[1+a(1-\beta)]^{-1/a},\quad
 h=\frac1a+1-\beta,\quad
 \delta=\frac{a}{2[1+a(1-\beta)]}.
\]
Here δ<a automatically. Formula (4) proves a different exponent under persistent power memory, rather than ordinary SA scaling. For completeness, the continuous CHS memory clock sampled at discrete operational epochs gives the same exponent: using the classical source Eq. (26) with \(F(u)=\int_0^u M(r)dr\), its marginal scale is \(b_n=(\int_0^n F(u)^a du)^{1/a}\). For normalized exponential kernel \(F(u)\to1\), b_n∼n^(1/a). For source continuous power kernel \(M(u)=u^{-\beta}/\Gamma(1-\beta)\), \(F(u)=u^{1-\beta}/\Gamma(2-\beta)\), hence the preceding b becomes \(\Gamma(2-\beta)^{-1}[1+a(1-\beta)]^{-1/a}\) while h,δ unchanged, as the source's Eq. (39)/(40) implies. This is an independent sampled operational clock in the original discrete velocity model, not a claim about a Brownian path started exactly at the origin.

These formulas use only the iid symmetric endpoint jumps and independent explicitly specified stable-memory clock, as in the cited model; they do not require or imply universality for arbitrary dependent paired sequences. In particular no counterexample based on a nonstationary clock is being passed off as stationary, finite-common-mean: CHS itself has the specified initially empty memory and stable infinite-mean innovations. The literal universal density proposition is already refuted in section B inside the iid smooth finite-mean source class.


## Related Work

The completed-endpoint transform is the original Eq. (13), not a new identity. Classical discrete Sparre–Andersen and regular-variation Tauberian results are credited. Palyulin et al. (2019), [arXiv:1910.05539](https://arxiv.org/abs/1910.05539), and Giona et al. (2019), [arXiv:1909.04604](https://arxiv.org/abs/1909.04604), already discuss these exponent values for specific fixed-speed Lévy walks. Mori et al. (2020), [Section IV A, p. 17 after Eq. (117)](https://arxiv.org/pdf/2006.06989#page=17), give exact endpoint calculations and conjecture that actual continuous instantaneous-tumble motion and the corresponding wait-then-jump process with nonexponential run durations have equivalent survival, with numerical support for the finite-mean and power-tail exponents. Their Eq. (89) uses a separate speed distribution. Here we prove the finite-mean survival amplitude in the more general paired model and the heavy-tail order, not an asymptotic equivalent with equal heavy-tail amplitude. The smooth density counterexample separates literal density convergence from survival convergence. The stable-memory application uses the actual model in Chechkin–Hofmann–Sokolov (2009), not arbitrary step-time dependence. The 2025 conference abstract of Bystryk and Denysov reports asymptotics for a run-and-tumble model with arbitrary flight-time density; its full proof is unavailable for comparison. No absolute historical priority is asserted.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot. No human or proof-assistant verification claimed.
