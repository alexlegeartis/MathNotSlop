# Endpoint Atoms in a Time-Dependent Pólya Urn (1990)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

At draw \(n\), the time-dependent Pólya urn adds a deterministic positive mass \(a_n\) of the sampled color. The red fraction is a bounded martingale and converges to \(X_\infty\). After Theorem 4, Pemantle asks for an interpolation between his results for full endpoint concentration and bounded reinforcements,

> giving a necessary condition for the probability that \(v\in\{0,1\}\) to be nonzero.
>
> [Pemantle (1990), p. 629, after Theorem 4](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf#page=3).

Here \(v\) is the limiting proportion.

## Result

Suppose both initial masses are positive. Write \(T_n=T_0+\sum_{i=1}^n a_i\), \(\gamma_n=a_n/T_n\), and
\[
H_\gamma(u)=(1-\gamma)u+\frac{\gamma u}{1+\gamma u}.
\]
Both limiting endpoint probabilities are positive if and only if the deterministic scalar iteration \(W_n=H_{\gamma_n}^{-1}(W_{n-1})\) tends to infinity from some finite \(W_0>0\). Each step is the unique positive root of
\[
\gamma_n(1-\gamma_n)W_n^2+(1-\gamma_nW_{n-1})W_n-W_{n-1}=0.
\]
The criterion covers arbitrary positive real additions. It does not decide the effect of an unspecified infinite tail from a finite prefix.

## Proof

Let \(C_{m,N}=H_{\gamma_{m+1}}\circ\cdots\circ H_{\gamma_N}\), with \(C_{m,m}\) the identity. Put \(C_m(v)=\lim_{N\to\infty}C_{m,N}(v)\) at each fixed \(v\), and \(D_m=\lim_{v\to\infty} C_m(v)\). Both ordered limits exist: each map is increasing and at most the identity, so the first limit decreases in \(N\) and the second increases in \(v\).

**One draw.** Set \(F(s)=1-e^{-s}\). For \(s\ge0\),
\[
 \frac{s}{1+s}\le F(s)\le \frac{2s}{2+s}.
\]
The first bound uses \(e^s\ge1+s\). The second is trivial for \(s\ge2\), and otherwise follows by differentiating \(\log((2+s)/(2-s))\ge s\).
Given \(X_{i-1}=x\), the conditional Laplace transform at \(v\) is
\[
e^{-v(1-\gamma_i)x}(1-xF(v\gamma_i)).
\]
It is at most \(e^{-x H_{\gamma_i}(v)}\) by \(1-y\le e^{-y}\) and the lower bound for \(F\).
If \(x\le1/2\), concavity in \(x\) yields \(\log(1-xF(s))\ge2x\log((1+e^{-s})/2)\ge-2xF(s/2)\). The last inequality follows since \(\log((1+u^2)/2)-u+1\) has value zero at \(1\) and derivative \(-(u-1)^2/(1+u^2)\le0\) for \(u=e^{-s/2}\in[0,1]\). At \(s=4v\gamma_i\), the upper bound for \(F\) now gives a lower bound \(e^{-4x H_{\gamma_i}(v)}\) for the conditional transform at \(4v\).

**Stopped iteration.** At fixed \(N,v\), the process \(\exp(-X_i C_{i,N}(v))\) is a supermartingale. The process with exponent multiplied by four is a submartingale when stopped at the first state \(X_i>1/2\) or at \(N\), since its current state before that stop is at most \(1/2\). Conditional on \(X_m=x\), the probability of exit is at most \(2x\) by the maximal inequality for the nonnegative martingale \(X\). The stopped and terminal tests lie in \([0,1]\), so the terminal lower bound loses at most \(2x\). Let \(N\to\infty\) at fixed \(v\), then \(v\to\infty\), using bounded convergence each time. This gives
\[
 e^{-4xD_m}-2x
 \le \mathbb P(X_\infty=0\mid X_m=x)
 \le e^{-xD_m}
\]
(the lower bound is automatic for \(x>1/2\)). Exchanging colors gives the corresponding bounds at one.

**Criterion.** Since \(H_{\gamma_i}(u)\ge(1-\gamma_i)u\) and \(\prod_{i=1}^m(1-\gamma_i)=T_0/T_m\), we have \(D_m\le(T_m/T_0)D_0\). If \(T_\infty<\infty\), the same bound gives \(C_0(v)\ge (T_0/T_\infty)v\), so \(D_0=\infty\). At \(D_0=\infty\), the upper bound at time zero rules out both atoms. At finite \(D_0\), therefore \(T_m\to\infty\). Starting with red mass \(r\), there is positive probability that the first \(m\) draws are all black. Then \(x=r/T_m\), and the conditional lower bound is at least \(\exp(-4rD_0/T_0)-2r/T_m>0\) for large \(m\). The other color is symmetric.

**Forward test and initial totals.** The inverse-map sequence is nondecreasing and \(W_N<v\) exactly when \(W_0<C_{0,N}(v)\). For \(W_0<D_0\), choose \(v\) with \(C_0(v)>W_0\) to bound the sequence. For \(W_0>D_0\), each fixed \(v\) is eventually exceeded because \(C_0(v)<W_0\). Thus some finite initial value has unbounded iterates exactly when \(D_0<\infty\). If the initial total is increased to \(T_0'\ge T_0\), then \(\gamma_i'\le\gamma_i\) and
\[
 H_{\gamma_i}(u)\le H_{\gamma_i'}(u)\le
 \frac{1-\gamma_i'}{1-\gamma_i}H_{\gamma_i}(u).
\]
Use that \(u-H_\gamma(u)=(\gamma u)^2/(1+\gamma u)\) and compare the terms defining \(H\). Concavity passes the factors through compositions, and their product is \( (T_0'/T_0)(T_N/T_N')\le T_0'/T_0\). After the two ordered limits, \(D_0\le D_0'\le (T_0'/T_0)D_0\), so finiteness is independent of the total, and hence of both initial masses.

**Three regimes.** If the squared-step sum diverges and \(C_0(v)>0\) for some finite \(v\), every intermediate input in the backward composition is in \([C_0(v),v]\); total loss is at least \(C_0(v)^2\sum_{i=1}^N\gamma_i^2/(1+v)\), impossible. If the sum is finite, choose \(v>0\) with \(v\sum_i\gamma_i^2\le1/2\). Total loss is at most \(v/2\), so \(D_0>0\). The conditional identity \(\mathbb E[X_n(1-X_n)]=X_0(1-X_0)\prod_{i\le n}(1-\gamma_i^2)\) gives positive interior mass exactly when the square sum is finite. Thus \(D_0=0\) gives all mass at the endpoints, \(0<D_0<\infty\) gives positive mass at both endpoints and in the interior, and \(D_0=\infty\) gives no endpoint mass.

## Domination without monopoly

Start with eight balls of each color. At stage \(k\ge2\) go from total \(k^4\) to \((k+1)^4\) using \(k^3\) unit additions and then one addition of size \((k+1)^4-k^4-k^3>0\). The unit blocks contribute at least \(1/(k+1)\) each to \(\sum_n 1/T_n\). Both colors are drawn infinitely often by conditional Borel–Cantelli, since their masses stay at least eight. The square sum is finite: the unit block contributes at most \(k^{-5}\) and the final fraction is at most \(4/(k+1)\).

For the forward test start \(W_0=16\) and put \(z_n=W_n/T_n\). The raw inverse identity is
\[
 z_{n-1}=z_n+\frac{a_n z_n}{T_{n-1}(1+a_n z_n)}.
\]
It shows \(z_n\ge(T_{n-1}/T_n)z_{n-1}\) and \(z_{n-1}-z_n\le 1/T_{n-1}\). If \(Z_k\) denotes the stage-start value, the unit block retains a factor at least \(k/(k+1)\), and the last addition loses at most \(k^{-4}\). Thus \((k+1)Z_{k+1}\ge kZ_k-(k+1)/k^4\). From \(Z_2=1\) and \(\sum_{k\ge2}(k+1)/k^4\le2\int_1^\infty x^{-3}\,dx=1\), we obtain \(kZ_k\ge1\). The forward iterates at stage starts are at least \(k^3\). Both atoms have positive mass and the interior has positive mass, although monopoly has probability zero.

## Related Work

[Pemantle (1990), Theorems 2–4](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf#page=3) gave the square-sum criterion for full endpoint concentration, interior non-atomicity and no atoms for bounded additions. [Sidorova (2018), Theorems 1.1–1.3 and Proposition 2.3](https://arxiv.org/pdf/1807.04844#page=3) used Laplace estimates and obtained presence and absence criteria under specified schedule hypotheses. The absence theorem under a divergent reciprocal sum also requires regularity. The stopped two-sided bound here gives an exact criterion for arbitrary positive schedules. The example addresses existence of domination without monopoly (her Remark 3), not its general convergence rate. [Schapira (2026), Section 1.2](https://arxiv.org/abs/2607.16707) investigates a different batched, nonlinear reinforcement model.

## AI Usage

OpenAI Dot developed the two-sided stopped Laplace comparison, the rational inverse criterion, and the integer schedule. It checked the primary question and the scope of later results.

## AI Reviewers

An independent OpenAI research agent checked the stopped comparison, the finite-prefix argument, the rational inverse test, and the initial-total comparison. It also checked the integer-stage method and compared the scope with Pemantle and Sidorova.
