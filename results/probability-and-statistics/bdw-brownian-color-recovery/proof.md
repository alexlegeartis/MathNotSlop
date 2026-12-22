# Non-Recovery in the Brownian Color Merge (2018)

## Original question

Let \(V=B^b\) and \(W=B^r\) be independent standard Brownian motions starting at zero. Put \(\theta(u)=u+\inf\{s:W_s<-u^2/2\}\), \(U_t=\inf\{u:\theta(u)>t\}\), and \(T_t=t-U_t\). The observed path is \(B_t=V_{U_t}+W_{T_t}\). The authors ask:

> Is it possible to derive \(B^b\) and \(B^r\) from \(B\) in a measurable way?
>
> [Broutin, Duquesne and Wang (2018), Problem 2](https://math.pku.edu.cn/teachers/renyx/Homepage/bbpv/OpenProblemsBook.pdf#page=7).

**Theorem.** Neither input individually is measurable with respect to the entire observed path \(B\), even modulo null sets.

## Red reflection and the clock

Let \(L_s=-\inf_{r\le s}W_r\) and \(Y_s=W_s+L_s\). In red time define \(A_s=s+\sqrt{2L_s}\). Its continuous inverse is \(T\), and \(U_t=\sqrt{2L_{T_t}}\). Indeed the first time \(s\) with \(L_s>u^2/2\), as an infimum, is the right endpoint of that level set; \(A_s=s+u\) there. Thus \(\theta\) is the right inverse of \(U\) and the displayed \(T,U\) are precisely the original clocks. Put \(R_t=Y_{T_t}\), \(K_t=L_{T_t}=U_t^2/2\).

Use the calendar filtration \(\mathcal F_t\) of the red and blue paths stopped at \(T_t,U_t\). Since \(T_t\le t\) is a red stopping time, \(N_t=W_{T_t}\) is a continuous martingale of bracket \(T\); one may first enlarge the red filtration by the entire independent blue path. Likewise \(M_t=V_{U_t}\) is a continuous martingale of bracket \(U\), as conditioning on the full red path gives a deterministic clock in an independent blue Brownian motion. The red zero set has Lebesgue measure zero in red time, so \(dT\) does not charge \(\{R=0\}\). The blue clock is constant locally wherever \(R>0\). Because \(dT+dU=dt\), the two bracket measures are disjoint. Orthogonality and Lévy's characterization show \(B=N+M\) is Brownian in \(\mathcal F_t\). Its future increments are thus independent of \(\mathcal F_t\). The exact equations are
\[
 dR_t=\mathbf 1_{\{R_t>0\}}dB_t+dK_t,\quad
 dU_t=\mathbf 1_{\{R_t=0\}}dt,\quad
 dK_t=U_t\mathbf 1_{\{R_t=0\}}dt.
\]
For \(t>0\), \(T_t>0\) and Brownian motion has negative values arbitrarily soon. Thus \(\mathbb E R_t=\mathbb E K_t>0\); \(R_t\) has a finite second moment since \(T_t\le t\) and \(K_t\le t^2/2\).

## Uniform positive-collar bound

The reflected red excursions \(e_\ell\) are indexed by their regulator \(L\); write \(n\) for the corresponding Itô measure, normalized by \(n(\sup e>x)=1/x\). An excursion starting at red time \(s_{\ell-}\) starts at calendar time \(a_\ell=s_{\ell-}+\sqrt{2\ell}\) and keeps its path and duration. This start is predictable in the excursion process indexed by \(\ell\). For \(g_\varepsilon(v)=n(0<e(v)\le\varepsilon,\ v<\zeta)\) at \(v>0\) and zero otherwise, compensation and the change of variable by the left inverse \(a_\ell\) give
\[
\mathbb P(0<R_t\le\varepsilon)
 =\mathbb E\int_0^\infty g_\varepsilon(t-a_\ell)d\ell
 =\mathbb E\int_0^t g_\varepsilon(t-s)dK_s .
\]
The usual positive-excursion entrance density in this normalization is \(2y(2\pi v^3)^{-1/2}e^{-y^2/(2v)}dy\); it integrates to \(2\,dy\) in \(v>0\) (twice the positive measure in [Le Gall–Miermont, Proposition 2.9](https://arxiv.org/pdf/1101.4856#page=11)). Since \(dK_s\le t\,ds\) for \(s\le t\),
\[
 \mathbb P(0<R_t\le\varepsilon)\le 2t\varepsilon.
\]

## Non-recovery of the reflected red path

Suppose \(R=f(B)\) for a measurable map on path space. The reflection is adapted to \(\mathcal F_t\). A calendar-past variable measurable from the entire observed path must be measurable from its observed past: future Brownian increments are independent of \(\mathcal F_t\), so conditioning on them as well does not change the conditional expectation. Thus the supposed map is adapted to its driver, and the same map with any Brownian driver has the same joint law and satisfies the displayed equations.

Take independent Brownian paths \(B_1,C\), put \(B_2=\rho B_1+\sqrt{1-\rho^2}C\) for \(0<\rho<1\), and set \(R_i=f(B_i)\), with \(U_i,K_i\) determined by the equations. Both equations hold in the joint filtration. Gaussian hypercontractivity for the noise operator at correlation \(\rho\), from \(L^{1+\rho}\) to \(L^{(1+\rho)/\rho}\), and Hölder give
\[
 \mathbb P(0<R_1(s)\le\varepsilon,\ 0<R_2(s)\le\varepsilon)
 \le \mathbb P(0<R_s\le\varepsilon)^{2/(1+\rho)}
 \le (2t\varepsilon)^{2/(1+\rho)},\qquad s\le t .
\]
Use finite Gaussian cylinders to apply the inequality on Wiener space.

Put \(S=R_1+R_2\) and \(Z=\max(R_1,R_2)\). The martingale of \(Z\) selects the driver of the larger coordinate and has bracket density \(\mathbf1_{\{Z>0\}}\). Its variation part is nondecreasing by Tanaka's formula. The bracket density of \(S\) is at most four. In the right-local-time occupation approximations, these densities agree when exactly one copy is positive, since then \(S=Z\), and both vanish when both copies are zero. The difference in absolute value is bounded by
\[
 \frac{5}{\varepsilon}\int_0^t
       \mathbf1_{\{0<R_1(s)<\varepsilon,\ 0<R_2(s)<\varepsilon\}}\,ds .
\]
Its expectation goes to zero for fixed \(\rho<1\); therefore the two right local times at zero agree. For a nonnegative semimartingale, the integral of its differential on its zero set is half that local time. Apply this to \(S,Z\). The full nondecreasing variation part of \(Z\) dominates its zero-set contribution, while its martingale has mean zero. We get
\[
 \mathbb E \max(R_1(t),R_2(t))\ge
 \mathbb E\int_0^t (U_1(s)+U_2(s))
             \mathbf1_{\{R_1(s)=R_2(s)=0\}}ds.
\]

As \(\rho\uparrow1\), \(B_2\to B_1\) locally uniformly. Lusin's theorem gives the same convergence in probability for \(f(B_2)\to f(B_1)\): use a compact set of arbitrarily high common Wiener measure where \(f\) is continuous. The left side tends to \(\mathbb E R_t\) by finite second moments. The zero indicators converge in integrated \(L^1\) because a mismatch requires either a difference of at least \(\varepsilon\) or one positive height at most \(\varepsilon\), whose probability is bounded by the collar estimate. Then \(U_2\to U_1\) uniformly in \(L^1\), so the right side tends to \(2\mathbb E K_t\). This contradicts \(\mathbb E R_t=\mathbb E K_t>0\).

## Neither input is measurable

By the red-only clock formulas, measurability of \(W\) would imply measurability of \(R\), just ruled out. Suppose \(V\) were measurable from the whole observed path. For any deterministic \(q>t\), independence of future observed increments from the calendar past implies that both conditional moments of \(V_q\) given \(\mathcal F_t\) are functions of the observed past. Conditioning instead first on the entire red path and blue path stopped at \(U_t\) gives
\[
 \mathbb E[V_q\mid\mathcal F_t]=V_{U_t},\qquad
 \operatorname{Var}(V_q\mid\mathcal F_t)=q-U_t .
\]
Indeed the clock \(U_t\le t\) is deterministic given the red path, the blue process is independent, and these conditional moments are already \(\mathcal F_t\)-measurable. Hence \(U_t\) is observed-past measurable. Use rational \(t\) and continuity to recover \(U\). Then \(R_t=B_t-V_{U_t}+U_t^2/2\) would be measurable from \(B\), a contradiction. This proves both individual non-recoveries in the Brownian case; it does not classify the other Lévy regimes.

## Related Work

The [continuum-graphs paper](https://doi.org/10.1214/21-AAP1737) by Broutin, Duquesne and Wang supplies the setting of the question. [Warren (1997)](https://www.numdam.org/item/SPS_1997__31__1_0/) gives the conditional law for constant stickiness. We adapt the sum/max local-time argument from [Warren (1999), §2, Theorem 6 and Corollary 7](https://www.numdam.org/article/SPS_1999__33__257_0.pdf#page=6) to the variable rate \(U_t\). The positive-collar bound comes from compensating the excursions for the parabolic clock. The blue non-recovery follows from the conditional variance, not from any constant-rate conditional law.

## AI Usage

OpenAI Dot identified the variable sticky reflection, developed the excursion estimate and correlated-driver argument, and derived the conditional-variance reduction for the blue path. It checked the primary question and the distinction from constant stickiness.

## AI Reviewers

An independent OpenAI research agent checked the clock and filtration, the excursion measure normalization, the maximum and sum local times, and the individual non-recovery arguments.

