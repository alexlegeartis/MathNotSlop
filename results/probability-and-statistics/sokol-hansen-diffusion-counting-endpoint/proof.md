# The linear-growth threshold for diffusion-driven counting processes (2012)

## Original question

Sokol and Hansen change measure from unit-intensity counting processes to ones whose rates are functions of a coupled diffusion. In Example 2 of their DYNSTOCH presentation, the drift has an additive coefficient growing as a count to power \(1-\delta\) and a uniformly bounded linear coefficient. The diffusion coefficient grows as a count to power \((1-\delta)/2\). They ask:

> Can Example 2 be extended to the case where \(\delta=0\)?

[Slide 17, second bullet, DYNSTOCH, 8 June 2012](https://www.alexandersokol.dk/presentations/2012_dynstoch_exponentialMartingales.pdf#page=17). We use the precise model with a Lipschitz intensity map in [Example 4.4 of their paper](https://doi.org/10.1080/07362994.2015.1040890), numbered [Example 3.4 in the current arXiv version](https://arxiv.org/pdf/1205.2244#page=9). The answer is yes. The noise coefficient can in fact grow linearly in the count rather than only as its square root.

## A finite-horizon martingale

Let \(N^1,\dots,N^d\) be counting processes with unit reference intensities under \(P\), starting at zero and having no simultaneous jumps. Write \(J=\sum_i N^i\), and let \(W\) be Brownian motion in the reference filtration. Let \(X\) be the continuous process
\[
dX_t=(A_t+B_tX_t)\,dt+\sigma_t\,dW_t,\qquad X_0=x_0,
\]
with deterministic \(x_0\) and predictable coefficients. In the original example the coefficients are functions of the count and of the time since the most recent event in each coordinate; using left limits leaves both integrals unchanged. Put \(M_t^i=N^i_t-t\). For nonnegative predictable candidate intensities \(\mu_i\), the likelihood is \(Z=\mathcal E(\sum_i(\mu_i-1)\cdot M^i)\), where \(\mathcal E\) denotes the Doléans–Dade exponential and the dot denotes stochastic integration.

**Theorem 1.** Suppose \(X\) is defined on every finite interval under \(P\) and, for a constant \(C\),
\[
\begin{aligned}
|A_t|+\|\sigma_t\|_{\mathrm{HS}}&\le C(1+J_{t-}),\\
x^\top B_t x&\le C|x|^2\quad\text{for all }x,\\
\sum_i\mu_i(t)&\le C(1+|X_t|+J_{t-}).
\end{aligned}
\]
Then \(Z\) is a martingale. At any finite horizon \(T\), its value \(Z_T\) defines an absolutely continuous change of measure under which \(N^i\) has intensity \(\mu_i\) and \(W\) is still Brownian.

Here \(\|\cdot\|_{\mathrm{HS}}\) is the square root of the sum of squared entries. For the original coefficients, finite reference counts and the linear SDE give the required reference solution on compact time intervals, and the Lipschitz intensity map has at most linear growth. The theorem allows degenerate noise and bounds written with \(1+J\), including at zero count. If the original positivity condition \(\phi_i(x)>0\) for \(x_i\ne0\) and nondegenerate noise hold, the change of measure is equivalent: occupation time gives zero Lebesgue time at \(X^i=0\), and the predictable compensator implies that \(N^i\) has no arrivals there.

**Proof.** Set \(\tau_m=\inf\{t:|X_t|+J_t\ge m\}\) for \(m>|x_0|\). These increase to infinity \(P\)-almost surely. Up to and including \(\tau_m\) the integrands in the stopped likelihood \(Z^{(m)}=Z^{\tau_m}\) are deterministically bounded, since \(X\) is continuous and the intensity bound uses \(J_-\). The product formula gives \(\sup_{t\le T}Z^{(m)}_t\le e^{dT}K_m^{J_T}\) for some \(K_m\ge1\). This is integrable since \(J\) has deterministic intensity \(d\) and unit jumps, and hence is Poisson. Thus \(Z^{(m)}_T\) defines a probability \(Q_m\).

By the counting-process change of measure ([Sokol–Hansen, Lemma 3.5](https://doi.org/10.1080/07362994.2015.1040890)), intensities under \(Q_m\) are \(\mu_i\) up to \(\tau_m\). The likelihood has zero covariation with \(W\), so Girsanov's theorem and Lévy's characterization keep \(W\) Brownian; independence of \(W\) and the counts under \(Q_m\) is not required. For \(V=1+|X|^2+J^2\), Itô's formula before stopping gives drift
\[
 2\langle X,A+BX\rangle+\|\sigma\|_{\mathrm{HS}}^2
  +(2J_-+1)\sum_i\mu_i \le C'V_- .
\]
The compensated terms stopped at \(\tau_m\) have mean zero because there their integrands and compensators are bounded. Gronwall gives \(\mathbb E_{Q_m}V_{T\wedge\tau_m}\le V_0 e^{C'T}\). On \(\{\tau_m\le T\}\) the stopped value of \(V\) is at least \(m^2/2\), so
\[
\mathbb E_P[Z_T\mathbf1_{\{\tau_m>T\}}]=Q_m(\tau_m>T)
\ge 1-\frac{2V_0 e^{C'T}}{m^2}.
\]
Let \(m\to\infty\). The nonnegative local martingale has \(\mathbb E_P Z_T=1\) at every finite \(T\), so is a true martingale. There is no claim of uniform integrability on \([0,\infty)\).

## An exact scalar threshold

Set \(B=0\), take \(x_0>0\) and constant \(\sigma\), let \(a_n\ge0\) be nondecreasing, and take the reference unit-rate Poisson process independent of \(W\). Put
\[
X_t=x_0+\int_0^t a_{N_s}\,ds+\sigma W_t,\qquad
\mu_t=1+(X_t)_+ .
\]

**Theorem 2.** The likelihood is a martingale at every finite horizon if and only if
\[
\sum_{n\ge0}\left(1+\sum_{j=0}^n a_j\right)^{-1/2}=\infty .
\]
If the series converges, the candidate count explodes with positive probability. For \(a_n\asymp n^p\), the boundary is \(p=1\); for \(a_n\asymp n(\log n)^\beta\), it is \(\beta=2\). In both cases equality is nonexplosive.

**Proof. No noise.** Use independent mean-one exponential variables \(E_n\) as successive integrated hazards. With zero noise and positive starting state, put \(Y_n=1+X_{T_n}\) at arrival times \(T_n\), \(T_0=0\), and \(y_0=Y_0\). Between arrivals the intensity grows linearly with slope \(a_n\). Exact integration gives
\[
 Y_{n+1}^2=y_0^2+2\sum_{j=0}^n a_jE_j,\qquad
 T_{n+1}-T_n=\frac{2E_n}{Y_n+Y_{n+1}}.
\]
The waiting time lies between \(U_n=E_n/Y_{n+1}\) and \(2U_n\). Put \(S_n=\sum_{j\le n}a_j\) and \(d_n=y_0^2+S_n\).

For the lower bound \(\mathbb E U_n\ge c/\sqrt{d_n}\), intersect \(1\le E_n\le2\) with \(\sum_{j<n}a_j E_j\le2S_n\). These independent events have a joint probability bounded below by Markov's inequality, and on them \(Y_{n+1}^2\le y_0^2+8S_n\).

For the upper bound \(\mathbb E U_n^2\le C/d_n\), we always have \(\mathbb E U_n^2\le2/y_0^2\). If \(a_n\ge S_n/4>0\), then \(U_n^2\le E_n/(2a_n)\). Otherwise, for \(S_n>0\), split the indices into two groups with weight sums \(b_1,b_2\ge S_n/4\) by using the shortest prefix of weight at least \(S_n/4\) and its complement; every weight is at most \(a_n<S_n/4\). Write \(V_1,V_2\) for the corresponding independent sums of \(a_jE_j\). Jensen gives \(\mathbb E V_i^{-1/2}\le\sqrt{\pi/b_i}\), hence \(\mathbb E(V_1+V_2)^{-1}\le\frac12\mathbb E V_1^{-1/2}\mathbb E V_2^{-1/2}\le2\pi/S_n\). Conditional on other marks, \(E_n^2\) and \(Y_{n+1}^{-2}\) are oppositely monotone functions of \(E_n\). Thus \(\mathbb E U_n^2\le2\mathbb E Y_{n+1}^{-2}\); combine with the baseline bound.

If \(\sum_n d_n^{-1/2}<\infty\), Cauchy–Schwarz makes the sum of the mean waiting times finite. If it diverges, partial sums of \(U_n\) have unbounded means and \(L^2\) norms at most a constant times their means, by Minkowski's inequality. Paley–Zygmund gives a positive probability of divergence. Deleting any finite prefix of marks changes the squared denominators \(Y_{n+1}^2\) for all later times by a single finite constant, and both are bounded below by \(y_0^2\). Hence their ratios are uniformly bounded. Divergence is therefore a tail event, and occurs almost surely.

**Brownian noise.** With a continuous path \(w\) fixed, construct arrival times successively by the same exponential marks, with \(X_t=x_0+\sigma w(t)+\int_0^t a_{N_s}\,ds\). If \(\sigma w\le K\) throughout \([0,T]\), the noisy count up to \(T\) is bounded above by the no-noise count started at \(x_0+K\). Indeed, before a first putative overtaking arrival the count histories are ordered. Monotonicity of \(a_n\) orders the drifts, then the intensities and their accumulated hazards. This precludes overtaking since both processes use the same cumulative hazard marks. A lower bound \(\sigma w\ge-K\) similarly gives a lower comparison started at \(x_0-K\).

In the divergent case take an integer \(K\) bounding the Brownian path on the finite window, and use the simultaneous no-noise comparisons for all integers \(K\). In the convergent case the no-noise process started at \(x_0/2\) explodes by some deterministic \(T\) with positive probability. Independently Brownian stays above \(-x_0/2\) after multiplication by \(\sigma\) throughout that window with positive probability. The lower comparison shows positive probability of explosion in the noisy process.

**Likelihood mass.** Conditional on the reference Brownian path, the density of \(m\) ordered Poisson arrivals in \([0,T]\) and no later arrival through \(T\) is \(e^{-T}\) with respect to the ordered times. Multiplying by \(Z_T\) changes it to \(\exp(-\int_0^T\mu_sds)\prod_{j=1}^m\mu_{t_j}\), with \(\mu\) evaluated along the given history. This is exactly the finite-history density of the process constructed from exponential marks, including survival from its last arrival through \(T\). Summing over \(m\ge0\) and averaging over the Brownian path shows that \(\mathbb E_P Z_T\) is the probability of no explosion by \(T\). This proves the equivalence.

## Related Work

[Gjessing, Røysland, Peña and Aalen (2010), Sections 5 and 7.2–7.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4066394/), give linear-growth nonexplosion arguments and a joint count–diffusion example with an autonomous Ornstein–Uhlenbeck covariate and affine count intensity. [Sokol and Hansen, Example 4.4](https://doi.org/10.1080/07362994.2015.1040890), instead allow diffusion coefficients depending on count and elapsed time, but their published proof uses \(\delta>0\). Their Example 4.7 treats rates prescribed directly by the current count. [Yang and Zhu, Proposition 22](https://arxiv.org/abs/1412.3771), study explosion for intensities depending on \(N_{t-}/(1+t)\) rather than for a count integrated into the diffusion drift. The stopped-density and Lyapunov arguments here are standard tools; the scalar result uses the exact waiting identity. A targeted search through December 2026, including arXiv and public AI-assisted mathematical repositories, found no later statement of either exact result.

## AI Usage

OpenAI Dot developed the joint Lyapunov bound and the scalar waiting-time criterion. It checked the reference and candidate laws, the scopes of the original question and the published example, and drafted the proof.

## AI Reviewers

A separate OpenAI research agent checked the stopped change of measure and exit estimate, the scalar moment and tail arguments, the Brownian path comparison, and the likelihood mass identity.

