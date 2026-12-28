# Resonant activation with infinite-mean switching waits (2000)

Tomáš Novotný and Petr Chvosta, [*Resonant activation phenomenon for non-Markovian potential-fluctuation processes*](https://doi.org/10.1103/PhysRevE.63.012102), first preprint 20 April 2000, conjectured that divergent moments of the switching waiting-time law prevent a resonant activation minimum of the mean first-passage time. The October 2000 revision p. 5 clarifies that the relevant divergent first moment can be either an ordinary waiting time in the fresh renewal model or the first equilibrium residual in the stationary model. Our fixed waiting densities give counterexamples for both. In the first case we obtain a slowly varying tail with an exact static fast limit and a separate power-law tail with a sufficient fast limit-inferior gap. In the second case the ordinary wait has finite mean but the first residual has infinite mean, while the mean absorption time tends to the zero-drift value at fast switching. In all cases a finite positive global minimizer lies strictly below the endpoint values or limit inferior.

The source's particular numerical inverse-gamma examples are not refuted; only the universal moment obstruction is false. The earlier first-version wording mentions second moments as well, but [v1 p. 11](https://arxiv.org/pdf/cond-mat/0004351v1#page=11) already reports a shallow numerical minimum for a fresh finite-mean heavy ordinary wait. The [revised source p. 5](https://arxiv.org/pdf/cond-mat/0004351v3#page=5) gives the precise relevant first-moment assertion discussed here.

## 1. Precise stochastic model and uniform first-passage control

Fix \(F=8\) and a standard Brownian motion \(B\). For any locally integrable sign process \(Q_\mu(t)\in\{-1,1\}\), independent of \(B\), define
\[
 Y_\mu(t)=1+F\int_0^tQ_\mu(s)\,ds+\sqrt2 B(t),\qquad
 X_\mu(t)=Y_\mu(t)-\max_{0\le s\le t}(Y_\mu(s)-1)^+.
\tag{1}
\]
The second expression is the one-sided Skorokhod reflection at the upper boundary \(1\). The path is not reflected below \(0\): define
\[
 \tau_\mu=\inf\{t\ge0:X_\mu(t)\le0\},
 \qquad T(\mu)=\mathbb E\tau_\mu.
\tag{2}
\]
Because the paths are continuous, before \(\tau_\mu\) this is exactly the source's reflected/absorbed diffusion, with diffusion generator \(\partial_x^2\) and drift \(FQ_\mu\partial_x\). Continuing the upper-reflected path after absorption is only a way of defining the first passage and proving its continuity.

For every sign process in this class and every integer \(k\ge0\), on survival to \(k\) we have \(X_\mu(k)\le1\). The upper reflection regulator in (1) is nondecreasing. Thus
\[
 X_\mu(k+1)
 \le 1+F+\sqrt2(B(k+1)-B(k)).
\]
Whenever the Brownian increment is at most \(-(1+F)/\sqrt2\), the particle has hit \(0\) by time \(k+1\), whatever its drift history. Since the sign process is independent of \(B\), one may condition on the complete sign schedule and Brownian history up to \(k\); the next Brownian increment remains standard normal and independent. Let
\[
 p_0=\Pr(N(0,1)\le-(1+F)/\sqrt2)>0.
\]
Induction yields the uniform estimate
\[
 \Pr(\tau_\mu>k)\le(1-p_0)^k.
\tag{3}
\]
It holds also for a constant drift anywhere in \([-F,F]\). In particular all means are finite, with a uniform integrable exponential survival envelope. There is NO need for any finite mean of the sign-switching waits to control the particle absorption time.

The upper-reflection map in (1) is Lipschitz with constant two on bounded intervals in supremum norm. The hitting times of an upper-reflected bounded-drift Brownian comparison path are continuous in law under uniform-in-probability path convergence: after a first hit of zero the path takes negative values immediately, by strong Markov and small-time Brownian oscillations beyond bounded linear drift (upper reflection is inactive near the hit). Thus at continuity points of the passage-time distribution, the running minimum has no atom at zero. Compare survival probabilities by the path-distance error plus the probability that the comparison running minimum lies within a vanishing interval about zero. This also applies if the comparison copies vary but have a fixed law. Integrate their survival functions using the uniform bound (3) to conclude convergence of means.

## 2. A strict Markov reference gap

For rate-one exponential unscaled waits, sign flips have rate \(\mu\), so the coupled mean functions \(u_\pm(x)\) solve \(u_\pm''\pm F u_\pm'+\mu(u_\mp-u_\pm)=-1\), \(u_\pm(0)=u_\pm'(1)=0\). Put \(s=(u_++u_-)/2\), \(d=(u_+-u_-)/2\), so \(s'=C-x-Fd\) and \(d''-(F^2+2\mu)d=F(x-C)\). Define \(k=\sqrt{F^2+2\mu}\), \(q=F^2/k^2\), \(a=\tanh k\), \(b=1/\cosh k\). Solving \(d(0)=d'(1)=0\) gives
\[
 d(x)=\frac{F}{k^2}[-C\cosh(kx)+(Ca+b/k)\sinh(kx)+C-x],
\]
and \(s'(1)=0\) yields \(C(1-q+qb)=1-q+qa/k\). Integrating \(s'=C-x-Fd\) yields
\[
 T_{\mathrm{exp}}(\mu)=s(1)=
 \frac{(1-q+qa/k)^2}{1-q+qb}
 -\frac{1-q}2-\frac{q(1-b)}{k^2}.
\]
The bounded smooth solution is the expectation by stopped Itô's formula with the Markov jumps, zero reflecting derivative and absorbing value zero, using the uniform tail to pass to the limit. The calculation is classical; it fixes the exact margin rather than asserting novelty of the Markov resonance.

At \(F=8,\mu=18\), \(k=10,q=16/25\), so \(0<a,b<1\) gives
\[
 T_{\rm exp}(18)
 < \frac{(9/25+8/125)^2}{9/25}-\frac9{50}
 =\frac{2809}{5625}-\frac9{50}<\frac8{25}<\frac13 .
\]
For constant drift \(c\ne0\), direct integration of \(u_c''+cu_c'=-1\), \(u_c(0)=u_c'(1)=0\), gives \(u_c(1)=(e^c-1-c)/c^2\); at \(c=0\) it gives \(1/2\). Thus the equally likely static mixture of \(+8,-8\) has mean \(T_{\rm stat}=(e^8+e^{-8}-2)/128>1\), using \(e>2\).

## 3. Perturbing the wait without losing finite-scale resonance

Let \(E\) be a rate-one exponential random variable. Let \(H\) be any positive random variable with an absolutely continuous law, density specified in the constructions below. For \(0<\epsilon<1\), define the unscaled wait
\[
 W_\epsilon=\begin{cases}E &\text{with probability }1-\epsilon,\\ H&\text{with probability }\epsilon.\end{cases}
\tag{9}
\]
At each renewal take an independent copy of (9), divide it by \(\mu\), and flip the sign. Use independent fair initial sign. The waiting times are positive almost surely; because \(\Pr(W_\epsilon>\delta)>0\) for some \(\delta>0\), sums of iid waits tend to infinity almost surely by independent Bernoulli lower bounds, so every bounded time interval has finitely many renewals. Scaling preserves this property.

At \(\mu=\mu_0=18\), couple a fresh sign process with the exponential reference using the same exponential draw at every uncontaminated wait, choosing independent Bernoulli tags for contamination. Conditional on the reference's first \(N_T+1\) draws, where \(N_T\) is its number of renewals by a finite horizon \(T\), if none of these draws is contaminated then the two sign paths coincide up to \(T\); use the same Brownian path and hence the same particle path. The contamination probability is at most
\[
 \epsilon\mathbb E(N_T+1)=\epsilon(18T+1)
\tag{10}
\]
because \(N_T\) is Poisson of mean \(18T\). The same estimate, adding the probability of a nonexponential initial residual, applies for the stationary example below. Since \(\tau\wedge T\) is bounded by \(T\), the expectation difference of truncated first-passage times is bounded by \(T\) times the coupling failure probability. The uniform tail integral (3) bounds the difference between each full and truncated mean by a quantity tending to zero uniformly as \(T\to\infty\). It follows that for each fixed heavy component law,
\[
 T_\epsilon(18)\longrightarrow T_{\rm exp}(18)<1/3
 \quad\text{as }\epsilon\downarrow0.
\tag{11}
\]
In fact the estimate (10) is independent of the heavy law. Thus we can choose \(\epsilon>0\) sufficiently small uniformly across the nonstationary heavy-law choices with arbitrary tail parameters, such that \(T_\epsilon(18)<2/5<1/2\). For the stationary choice the extra first-wait contamination probability also tends to zero; its own sufficiently small \(\epsilon\) suffices. Existence choices are constructive: choose a large finite \(T\) to make twice the uniform tail contribution less than, say, \(1/30\); then (10) makes the truncated error arbitrarily small. We do not need a measured or computed approximate \(\epsilon\).

For every one of our fixed wait laws and either allowed initialization, the mean \(T_\epsilon(\mu)\) is continuous on \((0,\infty)\). Couple all scales by the same unscaled waiting sequence, the same initial sign and Brownian motion. When \(\mu_i\to\mu\in(0,\infty)\), the finitely many switching times in a bounded horizon, uniformly bounded in number for scales in a compact neighborhood of \(\mu\), move continuously since they are the same partial sums divided by \(\mu_i\). The integrated sign paths converge uniformly on that horizon (the integral of the sign discrepancy is bounded by twice the sum of the finitely many switch-time displacements). Apply the reflection Lipschitz bound, (4) and (3). At \(\mu\downarrow0\), the first unscaled wait, whether ordinary or residual, is positive almost surely; its scaled duration therefore tends to infinity almost surely, so up to each fixed horizon the sign is eventually constant. The same argument gives the common slow limit \(T_\epsilon(\mu)\to T_{\rm stat}\).

## 4. Nonstationary infinite mean: exact fast limit using a slowly varying tail

Take \(H\) with tail
\[
 \Pr(H>t)=
 \begin{cases}
 1,&0\le t<1,\\
 (1+\log t)^{-1},&t\ge1 .
 \end{cases}
\tag{12}
\]
This is a continuous survival function with density \(1/[t(1+\log t)^2]\) on \(t>1\), positive total mass one, and infinite first moment. In (9), \(W_\epsilon\) also has infinite mean for every \(\epsilon>0\). Its scaled density \(f_\mu(t)=\mu f(\mu t)\) is admissible in the original nonstationary model and is used for the first wait as well.

Fix a time horizon \(T>0\) and unscaled iid waits \(W_1,W_2,\ldots\). Let \(J_\mu=\min\{j:W_j>\mu T\}\), which is finite almost surely by independence and the positive tail, and let
\[
 L_\mu=\frac1\mu\sum_{j<J_\mu} W_j
\]
be the physical start time of the first wait long enough to cover the horizon \(T\). The geometric first-success identity gives the exact expectation
\[
 \mathbb E L_\mu =
 \frac{\mathbb E[W_\epsilon{\bf1}_{W_\epsilon\le \mu T}]}
      {\mu\,\Pr(W_\epsilon>\mu T)}.
\tag{13}
\]
For example, summing the expected \(j\)-th prior wait times its indicator that all first \(j\) waits are short gives \(\sum_{j\ge1}(1-p)^{j-1}\mathbb E[W_\epsilon{\bf1}_{W_\epsilon\le\mu T}]\), where \(p=\Pr(W_\epsilon>\mu T)\), proving the formula without an invalid assumption of independence between the stopping index and the waits.

For \(r>1\),
\[
 \mathbb E[H{\bf1}_{H\le r}]=\int_1^r\frac{dt}{(1+\log t)^2}.
\]
Splitting the integral at \(\sqrt r\) bounds it by \(\sqrt r+4r/(1+\log r)^2\). The contribution of \(E\) to the numerator of (13) is bounded by its mean 1. The denominator satisfies \(\Pr(W_\epsilon>r)\ge\epsilon/(1+\log r)\). Thus
\[
 \frac{\mathbb E[W_\epsilon{\bf1}_{W_\epsilon\le r}]}{r\Pr(W_\epsilon>r)}\longrightarrow0,
\]
and (13) implies \(L_\mu\to0\) in \(L^1\) as \(\mu\to\infty\), for each fixed \(\epsilon>0,T>0\). This elementary proof is a special slowly varying renewal aging calculation, not a use of an unjustified stationary mean.

Let \(Z_\mu=Q(0)(-1)^{J_\mu-1}\) be the sign of that long wait. Conditional on the entire waiting sequence, \(J_\mu\) is determined but \(Q(0)\) is still fair and independent. Hence \(Z_\mu\) is itself a fair sign independent of the waiting sequence and of \(B\). After \(L_\mu\), if \(L_\mu<T\), it stays constant through time \(T\) because the long wait lasts more than \(T\) in physical time. Consequently, including the case \(L_\mu\ge T\),
\[
 \sup_{0\le t\le T}\left|\int_0^t Q_\mu(s)ds-Z_\mu t\right|\le2L_\mu.
\tag{14}
\]
Use the same Brownian path to form the upper-reflected comparison diffusion with constant drift \(FZ_\mu\). Its law is the same fair static mixture for all \(\mu\), and the reflection Lipschitz inequality shows the supremum discrepancy is at most \(4F L_\mu\) on \([0,T]\). This tends to zero in probability. By (4) and (3), the first-passage mean tends to \(T_{\rm stat}\), i.e.
\[
 \lim_{\mu\to\infty}T_\epsilon(\mu)=T_{\rm stat}.
\tag{15}
\]
The slow limit is the same by Section 3, while the value at \(\mu=18\) is strictly lower by (11). Continuity therefore ensures a finite positive global minimizer, with a strict gap to BOTH limiting means: choose a compact interval containing 18 outside which values exceed a fixed level between the interior value and the common endpoint. The extreme value theorem gives the minimum inside. No claim is needed that the minimizer is unique. This is a true mean-based resonant activation minimum with infinite mean every waiting time, refuting the nonstationary universal claim.

## 5. Nonstationary variant with a genuine power-law density

The source tests inverse-power tails. To exclude an interpretation restricting attention to such tail behavior, we give a second construction. Replace (12) in (9) by
\[
 \Pr(H_\beta>t)=1\ (0\le t<1),\qquad
 \Pr(H_\beta>t)=t^{-\beta}\ (t\ge1),
 \quad 0<\beta<1.
\tag{16}
\]
The density is \(\beta t^{-1-\beta}\) on \(t>1\); the mean is infinite. The preceding finite-scale estimate (10) is uniform in \(H_\beta\), so fix a single sufficiently small \(\epsilon>0\) for which \(T_{\epsilon,\beta}(18)<2/5\) for ALL \(0<\beta<1\). The slow limit and continuity still hold.

Now the first-long-wait calculation gives, for fixed \(\beta\),
\[
 \mathbb E[H_\beta{\bf1}_{H_\beta\le r}]
 =\frac{\beta}{1-\beta}(r^{1-\beta}-1),
 \quad
 \lim_{\mu\to\infty}\mathbb E L_\mu=\frac{T\beta}{1-\beta},
\tag{17}
\]
using \(\Pr(W_\epsilon>r)\sim\epsilon r^{-\beta}\) and the bounded exponential contribution. The sign coupling and path estimate (14) remain exact. To obtain a lower bound sufficient for resonance, no claim of the exact limiting fast law is necessary.

For fixed horizon \(T\), let \(X^Z\) denote any constant-fair-sign reflected comparison path, and for \(\delta>0\) put \(a_\delta=4F\delta\). On \(L_\mu\le\delta\), (14) ensures that whenever \(\min_{s\le t}X^Z(s)>a_\delta\) for \(t\le T\), the actual process survives to \(t\). Therefore
\[
 \begin{split}
 T_{\epsilon,\beta}(\mu)
 &\ge\int_0^T \Pr(\tau_{\epsilon,\beta}(\mu)>t)\,dt\\
 &\ge \int_0^T \Pr\bigl(\min_{0\le s\le t}X^Z(s)>a_\delta\bigr)\,dt
       -T\Pr(L_\mu>\delta).
 \end{split}
\tag{18}
\]
The law of \(X^Z\) is independent of \(\mu,\epsilon,\beta\). By monotone convergence as \(\delta\downarrow0\), the integral increases to \(\mathbb E(\tau_{\rm stat}\wedge T)\), because for a continuous path the condition \(\min_{s\le t}X^Z(s)>0\) is exactly \(\tau_{\rm stat}>t\).

Choose \(T\) large enough that \(\mathbb E(\tau_{\rm stat}\wedge T)>1\), which is possible by (8). Then choose \(\delta>0\) small enough that the integral in (18) exceeds \(3/4\). By (17) and Markov's inequality,
\[
 \liminf_{\mu\to\infty} T_{\epsilon,\beta}(\mu)
 \ \ge\ \frac{3}{4}-\frac{T^2\beta}{(1-\beta)\delta}.
\]
Finally choose \(\beta>0\) sufficiently small that the last fraction is below \(1/8\); then the fast liminf is at least \(5/8>2/5\). This choice is independent of \(\mu\) and \(\epsilon\) already fixed. All these choices involve strict inequalities and finite positive constants, so they produce a single fixed power-law-tailed waiting law with infinite mean. The interior value is below both endpoint limits/liminf, and continuity again gives an attained finite positive global minimum. In particular a genuine pure power asymptotic \(f(t)\sim\epsilon\beta t^{-1-\beta}\) does not obstruct resonant activation. We do not assert this for every exponent or every pure inverse-gamma form; that would be stronger than needed to refute the universal claim.

## 6. Stationary finite ordinary mean, infinite mean first residual

Now let \(H\) have survival \((1+t)^{-3/2}\) on \(t\ge0\), an absolutely continuous law with mean 2 and infinite second moment. Use (9). The ordinary wait \(W_\epsilon\) has mean \(m_\epsilon=1+\epsilon<\infty\), but \(\mathbb E W_\epsilon^2=\infty\). Use exactly the stationary initialization prescribed in the original paper:
\[
 h_\epsilon(t)=\frac{\Pr(W_\epsilon>t)}{m_\epsilon}
       =\frac{(1-\epsilon)e^{-t}+\epsilon(1+t)^{-3/2}}{1+\epsilon},
 \qquad t\ge0.
\tag{19}
\]
This density integrates to one and has infinite mean, since for a nonnegative waiting time \(W\) with finite positive mean the residual expectation is \(\int_0^\infty t\,\Pr(W>t)\,dt/\mathbb E W=\mathbb E W^2/(2\mathbb E W)\), by Tonelli; in this example the integral diverges. The initial sign is fair and independent of the residual and future ordinary waits. This is the usual equilibrium initialization of a symmetric alternating renewal process (equivalently start in a length-biased interval, at a uniform point therein, with independent fair sign, followed by iid original waits). All subsequently sampled ordinary waits are iid \(W_\epsilon\). Divide the first residual and every subsequent wait by \(\mu\); its scaled density \(\mu h_\epsilon(\mu t)\) is the equilibrium residual density for the scaled ordinary wait. Thus this is stationary in exactly the source's sense, even though its first residual mean is infinite. The reciprocal scaled ordinary mean, which is the source's rate coordinate when the mean is finite, is \(\mu/(1+\epsilon)\); this fixed positive rescaling preserves the minimum and translates the interior reference point to \(18/(1+\epsilon)\).

The first residual law (19) is a mixture of rate-one exponential with weight \((1-\epsilon)/(1+\epsilon)\), and the probability density \((1+t)^{-3/2}/2\) with weight \(2\epsilon/(1+\epsilon)\). Couple the first residual to the exponential reference by this mixture; its probability of a nonexponential tag is \(2\epsilon/(1+\epsilon)\to0\). All later wait tags have probability \(\epsilon\). On a fixed horizon at \(\mu_0=18\), the probability of a failed path coupling is thus bounded by \(2\epsilon/(1+\epsilon)+\epsilon\cdot18T\). The argument of Section 3, using the same uniform tail bound, gives \(T_\epsilon(18)\to T_{\rm exp}(18)<1/3\), so fix \(\epsilon>0\) sufficiently small that \(T_\epsilon(18)<2/5\).

As \(\mu\downarrow0\) the limit is \(T_{\rm stat}\) as before. For the fast limit, use the unscaled stationary sign path \(Q(t)\) with (19) and define \(A(u)=\int_0^uQ(v)dv\). Its first residual is finite almost surely, even though its expectation is infinite, so the first interval contributes only a fixed finite length to long-time averages. Subsequently group ordinary iid waits into pairs. A pair's duration is \(W_{2j-1}+W_{2j}\) with finite mean \(2m_\epsilon\), and its signed integral, up to the common sign at the first phase of each pair, is \(W_{2j-1}-W_{2j}\) with mean zero and integrable absolute value. By the strong law, the ratio of the sum of completed signed pair integrals to time in completed pairs tends to zero. The remaining partial pair contributes at most the next pair duration to the absolute signed integral, which is \(o(j)\) almost surely for pair index \(j\) (subtract consecutive partial sums divided by their indices in the strong law). Since completed-pair time grows linearly in \(j\), the partial-pair relative contribution tends to zero. Therefore \(A(u)/u\to0\) almost surely. It follows for any \(T>0\) that
\[
 \sup_{0\le t\le T}\left|\int_0^tQ(\mu v)dv\right|
 =\frac1\mu\sup_{0\le u\le\mu T}|A(u)|\longrightarrow0
 \quad\text{almost surely}.
\tag{20}
\]
Indeed for large \(u\), \(|A(u)|\le\eta u\), while the supremum over an initial bounded interval is finite; divide by \(\mu\) and send \(\eta\downarrow0\). The sign process scaling is precisely \(Q_\mu(t)=Q(\mu t)\). Applying reflection and first-passage continuity (4) and uniform integrability (3) to (20) gives the zero-drift mean:
\[
 \lim_{\mu\to\infty}T_\epsilon(\mu)=\tfrac12.
\tag{21}
\]
The finite-scale value below \(2/5\), slow static limit (8), and continuity force an attained global interior minimum strictly below both limits. This exactly refutes the source's stationary no-min assertion in the case of an infinite-first-moment equilibrium initial wait. The ordinary density has power tail exponent \(5/2\) and the residual density tail exponent \(3/2\), matching the two moment thresholds singled out by the source, though with different distribution shapes.



## Related Work

Doering and Gadoua's [1992 Markov result](https://doi.org/10.1103/PhysRevLett.69.2318) and the original source establish the classical Markov resonance. Section 2 supplies a self-contained strict numerical-free margin rather than a new Markov theorem. Chvosta and Reineker's [1997](https://doi.org/10.1088/0305-4470/30/10/002) and [1999](https://doi.org/10.1016/S0378-4371(99)00021-7) work develops related semi-Markov escape dynamics. The full primary text of the latter was not accessible for the priority check. Novotný's June 2000 [dissertation, §4.2, pp. 54–55](https://dspace.cuni.cz/bitstream/handle/20.500.11956/24811/150014725.pdf?isAllowed=y&sequence=1#page=62) repeats the historical question. Szczepaniec and Dybiec (2014), [arXiv:1401.7246](https://arxiv.org/abs/1401.7246), study heavy-tailed continuous-time random walks where the particle's first-passage mean can itself diverge, and use quantile-based measures; this is different from the source's ordinary Brownian diffusion with renewal-modulated drift. Here the particle's mean is finite regardless of the switching waits. No absolute historical firstness is asserted.

## AI Usage

OpenAI Dot developed the heavy-tailed constructions, exact reference-gap calculation, convergence proofs and manuscript.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked all three mathematical constructions, exact source formulation and priority. No formal proof-assistant verification or human review is claimed.
