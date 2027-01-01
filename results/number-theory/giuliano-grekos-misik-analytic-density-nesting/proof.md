# Nesting and endpoint equality of analytic densities (2010)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 27 December 2026; revised 1 January 2027.

**Abstract.** We prove both assertions in Open Problem 1 of Giuliano, Grekos and Mišík (2010). Analytic density intervals are nested for all real weight exponents \(\alpha\geq-1\), including the logarithmic endpoint. A criterion in terms of nearly constant weighted averages on multiplicative scale windows characterizes when either endpoint agrees with its ordinary weighted counterpart. We construct sets realizing every prescribed pair of logarithmic endpoints, with equality of the corresponding analytic endpoints, even when the densities do not converge.

Earlier, Giuliano Antonini and Grekos proved that the analytic interval is contained in the corresponding weighted density interval, showed that this inclusion can be strict, and obtained equality of the endpoints for regular sets of regularity exponent \(1\) when the weight exponent is greater than \(-1\) [1, Proposition 2.1, Theorems 3.1 and 4.2]. The original problem [3] ([author preprint p. 5](https://perso.univ-st-etienne.fr/grekos/Open2f.pdf#page=5)) distinguishes endpoint equality for nonconvergent densities from the already known equivalence in the convergent case.

For \(A\subseteq\mathbf N_{>0}\) and \(\alpha\geq-1\), put
\[
H_\alpha(n)=\sum_{k=1}^n k^\alpha,\qquad
D_\alpha(n)=\frac{\sum_{k=1}^n k^\alpha\mathbf1_A(k)}{H_\alpha(n)},\qquad
\Delta_\alpha(t)=t\sum_{k\geq1} k^\alpha e^{-tH_\alpha(k)}\mathbf1_A(k).
\]
Write \(\underline d_\alpha,\overline d_\alpha\) for the limit inferior and superior of \(D_\alpha(n)\) as \(n\to\infty\), and \(\underline\delta_\alpha,\overline\delta_\alpha\) for those of \(\Delta_\alpha(t)\) as \(t\downarrow0\).

> Is there a class of sets with identical lower and upper logarithmic and analytic density endpoints? For \(-1\leq\alpha\leq\beta\), must the \(\alpha\)-analytic density interval be contained in the corresponding \(\beta\)-analytic density interval?
>
> Giuliano, Grekos and Mišík (2010), [3, Open Problem 1(a,b), preprint p. 5] (paraphrased).

**Theorem.** For all \(A\subseteq\mathbf N_{>0}\) and \(-1\leq\alpha\leq\beta\),
\[
\underline\delta_\beta\leq\underline\delta_\alpha
 \leq\overline\delta_\alpha\leq\overline\delta_\beta,
 \qquad
\underline d_\alpha\leq\underline\delta_\alpha
 \leq\overline\delta_\alpha\leq\overline d_\alpha.
\]
Let \(U\) be the ordinary weighted mean interpolated along the cumulative weight axis: if \(H_\alpha(n)\leq y<H_\alpha(n+1)\), set
\[
 U(y)=\frac{\sum_{k\leq n}k^\alpha\mathbf1_A(k)
     +(y-H_\alpha(n))\mathbf1_A(n+1)}{y}
 \quad(y>0).
\]
For \(d=\overline d_\alpha\) (respectively \(\underline d_\alpha\)), equality \(d=\overline\delta_\alpha\) (respectively \(d=\underline\delta_\alpha\)) holds if and only if there are \(y_j\to\infty\) such that \(U(vy_j)\to d\) uniformly on every compact subinterval of \(0<v<\infty\). Moreover, for every \(0\leq a\leq b\leq1\), there exists a set with
\[
\underline d_{-1}=\underline\delta_{-1}=a,\qquad
\overline d_{-1}=\overline\delta_{-1}=b.
\]

*Proof.* The nesting follows by expressing exponential sampling on a slower cumulative weight axis as a mixture on a faster one. To study endpoint equality, Abel summation then gives positive weights on the ordinary averages.

## Exponential sampling of a clock

A clock is a nonnegative, strictly increasing sequence \(C_n\to\infty\). Its increment is \(w_n=C_{n+1}-C_n\). For any sequence \(0\leq z_n\leq1\), set \(s_n(t)=e^{-tC_n}\), and consider the probability weights
\[
m_n(t)=s_n(t)-s_{n+1}(t),\quad
Q_C(t)=\sum_{n\geq0}m_n(t)z_n,\quad
\Delta_C(t)=\sum_{n\geq0}t w_n s_{n+1}(t)z_n.
\]
We use the term probability weights when \(C_0=0\); in general their sum is \(s_0(t)\leq1\). The elementary exponential inequalities yield
\[
t w_n s_{n+1}(t)\leq m_n(t)\leq t w_n s_n(t).
\tag{1}
\]
Thus both sums converge for \(t>0\), with \(0\leq\Delta_C(t)\leq Q_C(t)\leq1\). Our original density is \(\Delta_C\) for \(C_n=H_\alpha(n)\), \(z_n=\mathbf1_A(n+1)\).

Call two clocks \(C,B\) asymptotically close if their increments and their values have ratio tending to one, and their successive values have ratio tending to one. For each \(0<\varepsilon<1\), all sufficiently large \(n\) then satisfy
\[
\begin{gathered}
 w_n^C\leq(1+\varepsilon)w_n^B,\quad
 w_n^B\leq(1+\varepsilon)w_n^C,\\
 (1-\varepsilon)B_{n+1}\leq C_{n+1},\qquad
 (1-\varepsilon)C_{n+1}\leq B_n .
\end{gathered}
\]
Applying (1) on the tail of the two series and bounding the finite initial terms by their increments times \(t\) gives
\[
\begin{aligned}
\Delta_C(t)&\leq
 \frac{1+\varepsilon}{1-\varepsilon}Q_B((1-\varepsilon)t)
 +t\sum_{n<N}w_n^C,\\
Q_B(t)&\leq
 \frac{1+\varepsilon}{1-\varepsilon}\Delta_C((1-\varepsilon)t)
 +t\sum_{n<N}w_n^B.
\end{aligned}
\tag{2}
\]
Consequently \(Q_B\) and \(\Delta_C\) have identical lower and upper endpoints at zero. Indeed, the positive rescaling of \(t\) does not change either endpoint; first take the limit inferior or superior in (2), and then let \(\varepsilon\) decrease to zero.

For \(q=\alpha+1\geq0\) choose the normalized model clock
\[
B_q(n)=
\begin{cases}
((n+1)^q-1)/q,&q>0,\\
\log(n+1),&q=0.
\end{cases}
\]
With \(x=n+1\), the ratio of its increment to the increment \(x^{q-1}\) of \(H_\alpha\) is
\[
\frac{(1+1/x)^q-1}{q/x}\quad(q>0),
   \qquad x\log(1+1/x)\quad(q=0).
\]
Both tend to one by differentiation at \(1\). The clock \(H_\alpha\) diverges by comparison with the harmonic series. To pass from increments to cumulative values, fix \(\eta>0\) and take \(N\) so large that
\[
|(B_q(n+1)-B_q(n))-(H_\alpha(n+1)-H_\alpha(n))|
  \leq \eta(H_\alpha(n+1)-H_\alpha(n))
\]
for \(n\geq N\). Summing gives
\[
|B_q(n)-H_\alpha(n)|\leq |B_q(N)-H_\alpha(N)|
                  +\eta(H_\alpha(n)-H_\alpha(N)).
\]
Division by the divergent \(H_\alpha(n)\) and arbitrary \(\eta\) prove the value ratio. Moreover the model increment divided by \(B_q(n)\) tends to zero: for \(q>0\) it is asymptotic to \(q/(n+1)\), and for \(q=0\) the numerator tends to zero while \(B_0(n)\to\infty\). The successive-value ratios therefore tend to one for both clocks. This verifies every condition for (2).

The useful consequence of normalization is that the entire family of model clocks admits a single mixture identity, also at \(q=0\). If \(0\leq q<r\), set \(\theta=q/r\) and
\[
\Psi_{\theta,c}(x)=
 \begin{cases}((1+cx)^\theta-1)/\theta,&0<\theta<1,\\
 \log(1+cx),&\theta=0.
 \end{cases}
\]
For \(c,b>0\), there is a probability law \(\mu\) on \([0,\infty)\) with Laplace transform
\[
\int e^{-p x}\,\mu(dp)=e^{-b\Psi_{\theta,c}(x)},\qquad x\geq0.
\tag{3}
\]
These are classical tempered-stable and gamma transforms. In the first case take the law of \(cT_\theta(b/\theta)\), where the tempering parameter of \(T_\theta\) is one, with exponent \((1+x)^\theta-1\) [4, equation (3.1)]. In the second take the gamma law of shape \(b\) and scale \(c\), whose exponent is \(b\log(1+cx)\) [2, equation (1.1) and §1.2]. Equivalently, both exponents are Bernstein functions vanishing at zero: the derivative of \(\Psi_{\theta,c}\) is \(c(1+cx)^{\theta-1}\), whose successive derivatives alternate in sign. The subordinator representation [5, Theorem 5.2] supplies a measure, with total mass one since the transform equals one at zero. Each transform integrand is bounded by one on the support. No atom exclusion is needed below.

The identity
\[
\Psi_{q/r,r}(B_r(n))=r B_q(n)
\tag{4}
\]
holds exactly: \(1+r B_r(n)=(n+1)^r\), and the power or logarithm gives (4). In (3) take \(b=t/r\) and \(c=r\), and denote the resulting law by \(\mu_t\). For every finite \(N\) the linearity of the integral gives
\[
\sum_{n<N}m_n^{B_q}(t)z_n
 =\int \sum_{n<N}m_n^{B_r}(p)z_n\,\mu_t(dp).
\tag{5}
\]
Let \(d=\limsup_{p\downarrow0}Q_{B_r}(p)\). For each \(\varepsilon>0\) choose \(\delta>0\) so small that \(Q_{B_r}(p)\leq d+\varepsilon\) when \(0<p<\delta\). All finite prefixes on the right of (5) are at most one for \(p\geq0\), are zero at \(p=0\), and are bounded by \(d+\varepsilon\) for \(0<p<\delta\). In particular they are bounded by
\[
d+\varepsilon+\frac{1-e^{-p}}{1-e^{-\delta}}.
\]
This bound also holds for \(p\geq\delta\) because the fraction is at least one, and \(d\geq0\). Integrate, use (3) at \(x=1\), and let \(N\to\infty\):
\[
Q_{B_q}(t)\leq
 d+\varepsilon+
 \frac{1-e^{-(t/r)\Psi_{q/r,r}(1)}}{1-e^{-\delta}}.
\]
Taking \(t\downarrow0\) and then \(\varepsilon\downarrow0\) proves the upper-endpoint nesting. Replacing \(z_n\) by \(1-z_n\) proves the lower-endpoint nesting, since for each normalized clock the two sampled sums add to one for \(t>0\). The case \(q=r\) is equality. Finally (2) transfers these inequalities to the exact source series. In particular no passage to a limiting family of positive exponents is required at the logarithmic endpoint.

## When averaging preserves an endpoint

Fix now one of the source clocks \(C=H_\alpha\), so \(C_0=0\) and \(C_n/C_{n+1}\to1\). Write
\[
S_n=\sum_{i<n}w_i z_i,\qquad D_n=S_n/C_n\quad(n>0),\qquad D_0=0.
\]
Thus \(D_n=D_\alpha(n)\) for positive \(n\). Since \(0\leq z_i\leq1\), one has \(0\leq D_n\leq1\) and, for \(m\geq n>0\),
\[
|D_m-D_n|\leq1-C_n/C_m.
\tag{6}
\]
Indeed \(D_m=(C_n/C_m)D_n+(S_m-S_n)/C_m\), and the last fraction lies between zero and \(1-C_n/C_m\).

For \(t>0\), introduce the nonnegative weights
\[
g_n(t)=t C_n(s_n(t)-s_{n+1}(t)).
\]
Finite Abel summation gives the exact equality
\[
\sum_{i<N}t w_i z_i s_{i+1}(t)
=\sum_{i<N}g_i(t)D_i+tS_N s_N(t).
\tag{7}
\]
It follows either by telescoping or by induction on \(N\), using \(S_{N+1}-S_N=w_Nz_N\). The boundary term vanishes as \(N\to\infty\) since \(0\leq S_N\leq C_N\). Thus \(\Delta_C(t)=\sum_n g_n(t)D_n\). The weights have total mass \(\Delta_C^{(1)}(t)\), the series with every \(z_i=1\), because \(g_0(t)=0\). By (2) with the fine clock \(B=C\) and the all-ones sequence, \(\Delta_C^{(1)}(t)\to1\).

Write \(d=\limsup D_n\). For large \(n\), \(D_n\leq d+\varepsilon\), and the \(g_n\) over any fixed finite initial segment vanish as \(t\downarrow0\) (each \(g_i\leq tC_i\)). Formula (7) therefore implies \(\limsup\Delta_C\leq d\).

The contributions to (7) from very small or very large \(tC_n\) are uniformly small. On \(tC_n<l\), \(g_n(t)\leq l\,m_n(t)\); summing gives a bound \(l\). For the large side note that, if \(0\leq x\leq x'\) and \(u\leq x\),
\[
x(e^{-x}-e^{-x'})
 \leq8e^{-u/4}(e^{-x/4}-e^{-x'/4}).
\tag{8}
\]
To see this, put \(P=e^{-x/4}\), \(R=e^{-x'/4}\). Factoring \(P^4-R^4\) gives a bound \(4P^3(P-R)\); also \(xP^2\leq2\) by \(e^{x/2}\geq x/2\), and \(P\leq e^{-u/4}\). Applied with \(x=t C_n,x'=tC_{n+1}\), this bounds the sum of \(g_n\) over \(tC_n>u\) by \(8e^{-u/4}\).

We claim that \(\limsup\Delta_C=d\) if and only if there are \(y_j\to\infty\) with \(D_n\to d\) uniformly over clock points in every compact scale window
\[
l y_j\leq C_n\leq u y_j,\qquad 0<l<u<\infty.
\tag{9}
\]
If the uniform deviations in the window are at most \(\varepsilon\), the previous bounds and \(0\leq D_n,d\leq1\) show, at \(t=1/y_j\),
\[
|\Delta_C(t)-d\Delta_C^{(1)}(t)|
 \leq \varepsilon\Delta_C^{(1)}(t)+l+8e^{-u/4}.
\]
Choose small \(l\) and large \(u\), then let \(j\to\infty\); this proves sufficiency.

For necessity take \(t_j\downarrow0\) attaining the analytic upper limit \(d\), and put \(y_j=1/t_j\). If uniformity failed on some fixed window, then along a subsequence there would be indices \(n\) in (9) with \(D_n\leq d-e\) for a fixed \(e>0\), since all indices in that window tend to infinity and upper deviations are excluded by the ordinary limit superior. Let \(N\) be the first index with \(C_N>(1+e/2)C_n\). For \(n\leq i<N\), (6) gives \(D_i\leq d-e/2\). The \(g_i\)-mass of that whole block is bounded away from zero:
\[
\begin{aligned}
\sum_{i=n}^{N-1}g_i(t_j)
 &\geq t_jC_n(s_n(t_j)-s_N(t_j))\\
 &\geq l e^{-u}(1-e^{-el/2}).
\end{aligned}
\tag{10}
\]
Here \(t_jC_n\geq l\), \(t_jC_n\leq u\), and \(t_j(C_N-C_n)>el/2\). The first inequality telescopes, so no regularity or mesh estimate is needed for this step. Outside this block, all sufficiently late \(D_i\) are at most \(d+\sigma\), for arbitrarily small \(\sigma>0\), while the finite initial weights vanish. In (7) the block therefore subtracts at least \(e/2\) times the fixed positive bound in (10), contradicting \(\Delta_C(t_j)\to d\). This proves necessity.

The construction in (9) is precisely the continuous profile criterion in the theorem. For \(C_n\leq y<C_{n+1}\), define
\[
U(y)=\frac{S_n+(y-C_n)z_n}{y}\qquad(y>0).
\]
It is the selected clock length up to \(y\), divided by \(y\), equivalently the integral of the cell indicator over \([0,y]\) divided by \(y\). It agrees with \(D_n\) at positive clock points. The same convex-weight decomposition used for (6) gives \(|U(y)-D_n|\leq1-C_n/y\) for \(n>0\). Since \(C_n/C_{n+1}\to1\), this error tends to zero uniformly as \(y\to\infty\), the continuous and discrete endpoints agree, and \(C_n/y\to1\). Thus the window in (9) can be enlarged slightly, for example replacing its lower bound \(l\) by \(l/2\); the discrete plateau holds exactly when \(U(vy_j)\to d\) uniformly on every compact subinterval of \(0<v<\infty\). Requiring a suitable \(y>M\) for each fixed \(l,u,\varepsilon,M>0\) is equivalent to the sequential condition: choose windows \([1/(j+1),j+2]\), errors \(1/(j+1)\), and \(M=j+1\), and use a diagonal sequence. Replacing \(z\) by \(1-z\) gives the lower-endpoint criterion with \(d=\liminf U\), since the ordinary and analytic complementary sums tend to one.

## Realizing every logarithmic endpoint pair

Take \(\alpha=-1\), for which \(w_i=1/(i+1)\leq1\), and fix \(0\leq a\leq b\leq1\). Choose \(N_0=0\) and increasing integer cuts so widely separated that
\[
 C_{N_{j+1}}>(j+2)^2(C_{N_j}+1)
\]
for every \(j\); this is possible by divergence. On each index block \(N_j\leq i<N_{j+1}\) prescribe a target \(c_i=c_j^*\), with \(c_j^*=a\) for even \(j\) and \(c_j^*=b\) for odd \(j\). To select whole cells instead of fractional ones, choose \(z_i=1\) if the current weighted error
\[
E_i=\sum_{k<i}w_k(z_k-c_k)
\]
is nonpositive, and choose \(z_i=0\) otherwise. Starting with \(E_0=0\), the error always lies in \([-1,1]\): when it is nonpositive the next nonnegative increment has size at most one, and when it is positive the next nonpositive increment has magnitude at most one. This global rounding bound works across block boundaries without resetting the error.

Let \(A=\{i+1:z_i=1\}\). The target values are everywhere in \([a,b]\), so \(a-1/C_n\leq D_n\leq b+1/C_n\). Hence the ordinary endpoints lie in \([a,b]\). Put
\[
 y_j=(j+2)(C_{N_j}+1).
\]
For any fixed \(0<l<u\), eventually \(l y_j>C_{N_j}\) and \(u y_j<C_{N_{j+1}}\). In the window \(l y_j\leq C_n\leq u y_j\), all target values after \(N_j\) and before \(n\) equal \(c_j^*\). Earlier targets contribute an error of magnitude at most \(C_{N_j}\) relative to this constant target. With the rounding error at most one,
\[
|D_n-c_j^*|\leq \frac{C_{N_j}+1}{C_n}
 \leq \frac{1}{l(j+2)}.
\]
The even and odd subsequences therefore give plateaux at \(a\) and \(b\), respectively. The sufficiency argument for (9) gives analytic limit superior at least \(b\); applied to the complement it gives analytic limit inferior at most \(a\). As the analytic interval is contained in the ordinary interval and the latter is contained in \([a,b]\), all four endpoints must be as claimed. In particular there are genuinely nonconvergent examples whenever \(a<b\).

\(\square\)


## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d1ad10d8d508ef16d0516f89ba7c27bb0c15ffb9/results/number-theory/giuliano-grekos-misik-analytic-density-nesting/lean) verifies the exact one-based weighted and analytic density definitions, their lower and upper endpoints, both directions of the continuous scale-window criterion, and the set construction for every pair \(0\leq a\leq b\leq1\). It proves the inclusion of analytic intervals in ordinary weighted intervals as well. The nesting of the analytic intervals is verified with one explicit established input: the probability-transform law (3) for all \(0\leq\theta<1\), \(b,c>0\). The tempered-stable transform [4, Eq. (3.1)] and the gamma transform [2, §1.2] give precisely this law with the indicated parameter choices. Nonnegativity of the measure and integrability of \(e^{-px}\) for \(x\geq0\) follow from its support in \([0,\infty)\) and its total mass one. No density-interval comparison or other part of the conclusion is assumed. The remaining conclusions are unconditional in the formalization.

The gamma probability measure itself is already available in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Distributions/Gamma.lean#L128); this ingredient does not discharge the complete transform input in the present development. The formalized route replaces the continuous approximation in the previous version by normalized discrete cumulative weights and an exact finite-sum mixture, and replaces integration by parts by discrete Abel summation.

## AI Usage

OpenAI Dot developed the original proof and the revised discrete-clock argument and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

A separate OpenAI Dot review checked the matched mathematical proof and the exact classical transform input, and independently replayed fourteen Lean modules. This is AI review, not human peer review.

## Revision history

This revision replaces continuous mixture and quadrature approximations with an exact mixture identity on the normalized clocks. It proves the plateau criterion by discrete Abel summation and uses a global rounding error bound in the construction. All mathematical conclusions are unchanged. Formal verification is added. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/giuliano-grekos-misik-analytic-density-nesting/note.pdf).

## References

[1] Rita Giuliano Antonini and Georges Grekos. [Comparison between lower and upper \(\alpha\)-densities and lower and upper \(\alpha\)-analytic densities](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol03/no2/GiuGr08-2.pdf). Uniform Distribution Theory, 3(2):21–35, 2008.

[2] Jean Bertoin. Subordinators: Examples and Applications. In Lectures on Probability Theory and Statistics, Lecture Notes in Mathematics, 1717:1–91, Springer, 1999. [10.1007/978-3-540-48115-7_1](https://doi.org/10.1007/978-3-540-48115-7_1).

[3] Rita Giuliano, Georges Grekos, and Ladislav Mišík. Open Problems on Densities II. AIP Conference Proceedings, 1264:114–128, 2010. [10.1063/1.3478172](https://doi.org/10.1063/1.3478172); [preprint, Open Problem 1](https://perso.univ-st-etienne.fr/grekos/Open2f.pdf#page=5).

[4] Mark M. Meerschaert, Erkan Nane, and P. Vellaisamy. Transient anomalous sub-diffusion on bounded domains. Proceedings of the American Mathematical Society, 141(2):699–710, 2013. [10.1090/S0002-9939-2012-11362-0](https://doi.org/10.1090/S0002-9939-2012-11362-0); [arXiv:1004.3986v2](https://arxiv.org/abs/1004.3986v2).

[5] René L. Schilling, Renming Song, and Zoran Vondraček. Bernstein Functions: Theory and Applications. De Gruyter, 2010. [10.1515/9783110215311](https://doi.org/10.1515/9783110215311).
