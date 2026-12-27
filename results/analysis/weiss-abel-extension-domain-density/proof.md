# Weiss's Abel Extension Density Conjecture (1994)

[Weiss (1994), p. 43](https://www.researchgate.net/profile/George-Weiss/publication/227127333_Regular_linear_systems_with_feedback/links/09e4150fa87f0d95fc000000/Regular-linear-systems-with-feedback.pdf#page=21) asks whether the generator domain is dense in the strong Abel-extension domain equipped with the supremum resolvent norm. This is the same question as Problem 2.6 in [Katsnelson and Weiss (1995), p. 711](https://ems.press/content/serial-article-files/34831#page=7).

## Theorem: logarithmically spread resolvents give norm density

Let \(X,Y\) be Banach spaces; \(A\) generate a strongly continuous semigroup on \(X\). Suppose \(C:D(A)\to Y\) is bounded for the graph norm. Let \(R_\lambda=(\lambda I-A)^{-1}\), where the real threshold \(\lambda_0\) satisfies \([\lambda_0,\infty)\subset\rho(A)\), and \(F_x(\lambda)=\lambda C R_\lambda x\). Denote by \(D(C_\Lambda)\) the set of \(x\in X\) for which \(F_x(\lambda)\) has a strong limit \(C_\Lambda x\) as real \(\lambda\to+\infty\). Its norm is \(\|x\|_\Lambda=\|x\|_X+\sup_{\lambda\ge\lambda_0}\|F_x(\lambda)\|_Y\). For any \(x\in D(C_\Lambda)\) and real \(T>1\) sufficiently large define
\[
 Q_Tx=\frac{1}{\log T}\int_T^{T^2}R_\mu x\,d\mu
     =\int_T^{T^2}\mu R_\mu x\,\frac{d\mu}{\mu\log T}.
\]
This is a Bochner integral in the graph norm on \(D(A)\), and \(Q_Tx\in D(A)\). Then
\[
 \boxed{\quad\|Q_Tx-x\|_\Lambda\longrightarrow0\quad(T\to\infty).\quad}
\]
In particular, \(D(A)\) is dense in \(D(C_\Lambda)\). This proves Weiss's full conjecture for all the original admissible Hilbert-space observation operators, and in fact no admissibility / Hilbert structure is needed. The theorem concerns ordinary strong Abel limits along the real axis; it does not assert density in a domain defined by weak Abel convergence alone.

The key is averaging over a widening logarithmic range, rather than a bounded ratio of real resolvent parameters. A resolvent divided difference is singular-looking when the two parameters approach one another; averaging on this range controls the resulting logarithm uniformly by the normalization, without differentiating an Abel-limit assertion. The construction is common to all x, not a subsequence chosen after x or after a dual functional.

## Step 1: basic bounds and domain

For sufficiently large positive \(s\), semigroup resolvent estimates give
\[
 \|R_s\|_{X\to X}\le K/s,\qquad
 \|AR_s\|_{X\to X}=\|sR_s-I\|\le K+1
\]
for a fixed \(K\). E.g. if \(\|T(t)\|\le M e^{\omega t}\), the Laplace resolvent gives \(\|R_s\|\le M/(s-\omega)\); choose \(s\ge 2|\omega|+1\) and enlarge \(K\). Consequently \(\|C R_s\|_{X\to Y}\le K_C\) for such \(s\), by graph boundedness. The resolvent map on a compact real subinterval of the resolvent set is continuous into \(\mathcal L(X,D(A))\): continuity into \(\mathcal L(X)\) is standard resolvent identity, and \(AR_s=sR_s-I\) gives the graph-norm part. Thus the defining integral for \(Q_Tx\) exists in \(D(A)\), a Banach space, and each \(Q_T\) maps \(X\) boundedly into \(D(A)\).

The standard Yosida convergence \(sR_sx\to x\) in \(X\) follows directly from \(\|sR_s\|\le K\) and density of \(D(A)\): for \(x\in D(A)\) we have \(sR_sx-x=R_sAx\to0\), so the assertion extends to all \(X\). Since the probability measure \(d\mu/(\mu\log T)\) on \([T,T^2]\) is supported on \(\mu\ge T\), we have
\[
 \|Q_Tx-x\|_X\le \sup_{\mu\ge T}\|\mu R_\mu x-x\|_X\to0.
\]
Also \(D(A)\subset D(C_\Lambda)\). Indeed for \(z\in D(A)\), \(sR_sz\to z\) in graph norm because \(A(sR_sz)=sR_sAz\to Az\) in \(X\); applying \(C\) gives \(F_z(s)\to Cz\). Thus the extension-domain norm of \(Q_Tx-x\) is well-defined.

## Step 2: bounded derivative and exact difference kernel

Fix \(x\in D(C_\Lambda)\). Set
\[
 f(\lambda)=F_x(\lambda),\qquad \ell=C_\Lambda x,\qquad
 B=\sup_{\lambda\ge\lambda_0}\|f(\lambda)\|,\qquad
 \delta(S)=\sup_{s\ge S}\|f(s)-\ell\|.
\]
Continuity on bounded parts of the resolvent interval and the defining strong limit imply \(B<\infty\), \(\delta(S)\to0\). Throughout, the supremum is over real \(s\). The derivative for sufficiently large real \(s\) is
\[
 f'(s)=CR_sx-sCR_s^2x,\qquad
 \|f'(s)\|\le K_C(1+K)\|x\|=:D_x.
\]
Indeed \(R_s'=-R_s^2\) also in the graph topology, either by differentiating \(AR_s=sR_s-I\) or taking the difference quotient \(R_{s+h}-R_s=-hR_{s+h}R_s\) in operator norm into \(D(A)\). The estimate only needs \(sR_s\) bounded and \(CR_s\) bounded. It does not claim \(sf'(s)\to0\), which the 1995 counterexample rules out.

For real \(\mu\ne\lambda\) in the resolvent interval, the resolvent identity \(R_\lambda R_\mu=(R_\lambda-R_\mu)/(\mu-\lambda)\) and graph-boundedness of \(C\) give
\[
 F_{\mu R_\mu x}(\lambda)-F_x(\lambda)
   =\frac{\lambda}{\mu-\lambda}\bigl(f(\lambda)-f(\mu)\bigr).
\]
The right side has its removable value \(-\lambda f'(\lambda)\) at \(\mu=\lambda\); this agrees with the exact resolvent square identity. Applying the bounded map \(F_\bullet(\lambda):X\to Y\) to the Bochner integral defining \(Q_Tx\) therefore gives
\[
 F_{Q_Tx}(\lambda)-F_x(\lambda)
 =\frac1{\log T}\int_T^{T^2}
  \frac{\lambda(f(\lambda)-f(\mu))}{\mu(\mu-\lambda)}\,d\mu. \tag{1}
\]
No singular integral principal-value convention is required: the integrand is genuinely continuous at its apparent singularity.

## Step 3: uniform estimate over all real \(\lambda\ge\lambda_0\)

Choose \(T\ge4\) sufficiently large so that \(|\lambda_0|\le\sqrt T\) and every \(s\ge\sqrt T\) satisfies the derivative and resolvent estimates. Put \(\delta_T=\delta(\sqrt T)\). We show the useful explicit bound
\[
 \sup_{\lambda\ge\lambda_0}\|F_{Q_Tx}(\lambda)-F_x(\lambda)\|
 \le \frac{4B}{\sqrt T}+20\delta_T+\frac{4D_x}{\log T}.       \tag{2}
\]
All terms tend to zero.

Case A: \(\lambda\le\sqrt T\). Then \(|\lambda|\le\sqrt T\), \(\mu\ge T\), and \(|\lambda/(\mu-\lambda)|\le \sqrt T/(T-\sqrt T)\le2/\sqrt T\). Also \(\|f(\lambda)-f(\mu)\|\le2B\). The probability-average version of (1) gives at most \(4B/\sqrt T\). This handles the whole bounded and slowly growing parameter range, even if \(\lambda_0<0\).

Case B: \(\lambda>\sqrt T\). All parameters \(\lambda,\mu\) are then beyond \(\sqrt T\) and \(\|f(\lambda)-f(\mu)\|\le2\delta_T\). Split the \(\mu\)-integral into the far region where \(\mu\le\lambda/2\) or \(\mu\ge2\lambda\), and the rest. On the far region \(|\lambda/(\mu-\lambda)|\le2\), so its contribution is at most \(4\delta_T\) by the probability-average version of (1).

In the near region \(J=[T,T^2]\cap[\lambda/2,2\lambda]\), one has \(\lambda/\mu\le2\) and
\[
 \|f(\lambda)-f(\mu)\|\le
 \min\{D_x|\lambda-\mu|,\ 2\delta_T\}.
\]
The first bound uses the derivative estimate on the whole segment between \(\lambda\) and \(\mu\), which is beyond \(\sqrt T\). By (1), the near contribution is bounded by
\[
 \frac2{\log T}\int_J
       \min\left\{D_x,\frac{2\delta_T}{|\mu-\lambda|}\right\}\,d\mu.
\]
For \(|\mu-\lambda|\le1\), the interval length is at most 2, yielding \(4D_x/\log T\). For distance exceeding 1, use \(|\mu-\lambda|\le T^2\) on \(J\): if \(\lambda\ge\mu\) then \(\lambda\le2\mu\) and \(\lambda-\mu\le\mu\le T^2\); otherwise \(\mu-\lambda\le\mu\le T^2\). Thus, on either side of \(\lambda\), the integral of the inverse distance from 1 to \(T^2\) is at most \(2\log T\). Including both sides and the factor \(4\delta_T/\log T\) gives at most \(16\delta_T\). Together the far and near contributions give \(20\delta_T+4D_x/\log T\), exactly as claimed in (2).

The sum of the estimate (2) and the \(X\)-norm convergence from Step 1 proves the asserted strong extension-domain convergence. The construction simultaneously controls every real resolvent parameter, not only the value of the limiting operator.

## Step 4: finite convex combinations

Directly,
\[
 C Q_Tx=\int_T^{T^2}F_x(\mu)\frac{d\mu}{\mu\log T},
\]
so \(\|C Q_Tx-C_\Lambda x\|\le\delta(T)\), as also follows from the uniform estimate. Each Bochner integral may be approximated arbitrarily closely in the graph norm by finite Riemann sums of genuine \(D(A)\) elements. This also approximates in the extension-domain norm: for \(z\in D(A)\), \(\lambda R_\lambda z\to z\) in graph norm by Step 1 and the family \(\lambda R_\lambda\) is uniformly bounded in graph norm (use commutation with A and base-space resolvent bound, including compact real parameters). Hence the embedding \(D(A)\hookrightarrow D(C_\Lambda)\) is bounded. A constructive sequence of finite convex combinations of ordinary Yosida approximants is therefore available if desired. Neither a singleton subsequence nor a rate independent of the Abel-tail modulus is asserted.

Remark: the proof uses only that A is closed densely defined, \([\lambda_0,\infty)\subset\rho(A)\), and \(\sup_{s\text{ large}}\|sR_s\|<\infty\). Under these hypotheses the base Yosida convergence still follows by density, so the positive theorem is slightly broader than the strongly continuous semigroup class. 

