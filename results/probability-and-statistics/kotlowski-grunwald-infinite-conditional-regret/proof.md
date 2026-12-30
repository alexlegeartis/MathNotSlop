# Infinite Conditional Regret in Regular Exponential Families (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A regular, minimal two-dimensional exponential family on its full open natural parameter domain can have infinite minimax log-loss regret after every finite initial observation sequence and at every positive remaining horizon. In the example, the maximum likelihood estimator nevertheless exists uniquely in the interior for every finite sample. Thus neither conditioning on initial observations nor advance knowledge of the horizon guarantees finite regret without parameter restrictions. This gives a negative answer to the open problem in Section 5.5 of Kotłowski and Grünwald (2011). A related closed-domain family illustrates the finite-redundancy and infinite-regret phenomenon already implied in dimension two by the earlier three-dimensional example of Grünwald and Harremoës (2009).

## Original question
[Kotłowski and Grünwald (2011)](https://proceedings.mlr.press/v19/kotlowski11a.html) analyze online density prediction under logarithmic loss for regular minimal exponential families, with full natural parameter space open and convex (Section 2.1). They obtain logarithmic regret relative to parameters restricted to a compact subset of the mean parameter space. In Section 5.5 they ask whether ignoring finitely many initial prediction losses suffices to attain the same order without such a restriction.
> Assume that the first $n_0\ge1$ prediction losses are omitted from the strategy's cumulative regret. Is it then possible to achieve worst-case regret $\frac{k}{2}\log n+O(1)$ without restricting the parameter space of the exponential family?
>
> [Kotłowski and Grünwald (2011), Section 5.5, p. 472 (paraphrased).](https://proceedings.mlr.press/v19/kotlowski11a/kotlowski11a.pdf#page=16)
Here $k$ is the dimension of the parameter. The question concerns the best fixed parameter as comparator, in the entire sequence likelihood (see their equation (5)), and allows the sequential strategy to predict outside the family. We construct a family for which every strategy has infinite worst-case regret after any fixed prefix. No lack of an ordinary maximum likelihood estimator is involved.

## A radial exponential family
For $x\in\mathbb R^2$, put $r=\|x\|_2$. For $\alpha>0$ define
$$
 q_\alpha(x)=c_\alpha e^{-r}(1+r)^{-\alpha},\quad
 Z_\alpha(\theta)=\int_{\mathbb R^2}e^{\theta\cdot x}q_\alpha(x)\,dx,\quad
 p_{\theta,\alpha}(x)=\frac{e^{\theta\cdot x}q_\alpha(x)}{Z_\alpha(\theta)},
$$
where $c_\alpha>0$ normalizes the base probability density. Its full natural parameter domain is $\Theta_\alpha=\{\theta:Z_\alpha(\theta)<\infty\}$, and its log partition function is $\psi_\alpha=\log Z_\alpha$.

Write $s=\|\theta\|_2$ and $Z_\alpha(\theta)=z_\alpha(s)$. Polar coordinates give
$$
 z_\alpha(s)=c_\alpha\int_0^\infty u(1+u)^{-\alpha}e^{-u}A(su)\,du,
 \qquad A(t)=\int_{-\pi}^{\pi}e^{t\cos\phi}\,d\phi.\tag{1}
$$
There are absolute constants $a,b>0$ such that
$$
 a\frac{e^t}{\sqrt{1+t}}\le A(t)\le b\frac{e^t}{\sqrt{1+t}},
 \qquad t\ge0.\tag{2}
$$
Indeed, for $|\phi|\le\pi$,
$$
 \frac{2\phi^2}{\pi^2}\le1-\cos\phi\le\frac{\phi^2}{2}.
$$
For $t\ge1$, the upper bound follows by extending a Gaussian integral to the real line, and the lower bound by integrating only over $|\phi|\le t^{-1/2}$. The bounded interval $0\le t\le1$ is covered by changing the constants. The function $A$ is nondecreasing on $[0,\infty)$ by pairing $\cos\phi$ with $-\cos\phi$ and using the monotonicity of $\cosh$ on nonnegative arguments. Also $Z_\alpha(\theta)\ge1$ wherever finite by Jensen's inequality, since the base density has mean zero.

Equations (1) and (2) imply that $z_\alpha(s)$ is finite for $s<1$ and infinite for $s>1$. At $s=1$ the integrand is comparable at infinity to $u^{1/2-\alpha}$. Thus
$$
 \Theta_\alpha=
 \begin{cases}
 \{\theta:\|\theta\|_2<1\},&0<\alpha\le3/2,\\
 \{\theta:\|\theta\|_2\le1\},&\alpha>3/2.
 \end{cases}\tag{3}
$$
On the open disk, all derivatives with respect to $\theta$ may be taken under the integral: on every smaller closed disk the relevant polynomial moments have exponential domination. The covariance identity
$$
 \nabla^2\psi_\alpha(\theta)=\operatorname{Cov}_{\theta,\alpha}(X)
$$
is positive definite because $p_{\theta,\alpha}$ has full support in $\mathbb R^2$. In particular the representation is minimal.

## Infinite regret after arbitrary initial observations

For a prefix $z^m=(z_1,\ldots,z_m)\in(\mathbb R^2)^m$ and $N>m$, write $y=(y_{m+1},\ldots,y_N)$. A sequential predictor specifies a conditional density $Q(y\mid z^m)$ by multiplying its successive predictive densities. Such a density is normalized over the suffix variables. Define the likelihood envelope and its integral by
$$
 L_{z^m,N}(y)=\sup_{\theta\in\Theta_\alpha}
 \prod_{i=1}^m p_{\theta,\alpha}(z_i)
 \prod_{j=m+1}^N p_{\theta,\alpha}(y_j),
 \qquad
 S(z^m,N)=\int L_{z^m,N}(y)\,dy.
$$
The conditional regret, when the strategy's initial losses are excluded but the comparator uses the entire sample, is $\log(L_{z^m,N}(y)/Q(y\mid z^m))$, exactly the convention of [Hedayati and Bartlett (2012)](https://proceedings.mlr.press/v23/hedayati12.html), [2017](https://doi.org/10.1109/TIT.2017.2735799). An additive adjustment depending only on the prefix is immaterial for finiteness. If this regret is bounded above by a finite $R$, then $Q\ge e^{-R}L_{z^m,N}$ almost everywhere, so $S(z^m,N)\le e^R$. This is the elementary Shtarkov envelope obstruction [Shtarkov (1987), *Universal sequential coding of single messages*](https://www.mathnet.ru/eng/ppi811).

**Theorem 1.**
For $\alpha=3/2$, the family $p_{\theta,\alpha}$ is regular and minimal, with full natural parameter domain the open unit disk. Every finite nonempty sample has a unique interior maximum likelihood estimator. Nevertheless,
$$
 S(z^m,N)=\infty
$$
for every finite prefix $z^m$, including the empty prefix, and every integer $N>m$. Hence every predictor has infinite worst-case conditional regret, even if it is told the horizon.

*Proof.*
Abbreviate $z(s)=z_{3/2}(s)$ and write $\psi(\theta)=\varphi(\|\theta\|_2)$ with $\varphi=\log z$. Symmetry gives $\varphi'(0)=0$, and the positive definite covariance identity gives $\varphi''(s)>0$ for $0<s<1$. By monotone convergence in (1), $\varphi(s)\to+\infty$ as $s\uparrow1$. The increasing derivative therefore tends to infinity: a finite upper bound on it would bound $\varphi$ on $[0,1)$. Consequently $\varphi'$ maps $[0,1)$ continuously and strictly increasingly onto $[0,\infty)$. Since
$$
 \nabla\psi(\theta)=\varphi'(s)\frac{\theta}{s}\quad(s>0),
 \qquad \nabla\psi(0)=0,
$$
every sample mean $\overline x\in\mathbb R^2$ is the gradient at a unique $\theta$ in the open disk. The strictly concave function $\theta\mapsto\theta\cdot\overline x-\psi(\theta)$ is maximized at that point. This proves existence and uniqueness of the ordinary maximum likelihood estimator for every finite sample.

To show the divergence, first note from (2) that for $s\ge1/2$,
$$
 z(s)\le C\int_0^\infty\frac{u e^{-(1-s)u}}{(1+u)^2}\,du
 \le C\int_0^\infty\frac{e^{-(1-s)u}}{1+u}\,du.
$$
At $s=1-1/r$ with $r\ge2$, split the last integral at $r$. The part below $r$ is bounded by $\log(1+r)$; on the remaining part, $u=rv$ bounds it by $\int_1^\infty e^{-v}\,dv/v$. Therefore
$$
 z(1-1/r)\le C'(1+\log r).\tag{4}
$$
Fix any prefix $z^m$ and any $N>m$. Let the last observation be $x=y_N$ of norm $r\ge2$ and restrict every other suffix observation to the unit disk. Choose the permissible parameter
$$
 \theta_r=(1-1/r)x/r.
$$
Since $\theta_r\cdot x-r=-1$, (4) gives
$$
 p_{\theta_r,3/2}(x)\ge c\,\frac{(1+r)^{-3/2}}{1+\log r}.
$$
For any fixed $w$, using $\theta_r\cdot w-\|w\|_2\ge-2\|w\|_2$ gives
$$
 p_{\theta_r,3/2}(w)\ge
 \frac{c_\alpha e^{-2\|w\|_2}(1+\|w\|_2)^{-3/2}}
 {C'(1+\log r)}.
$$
The numerator is strictly positive, uniformly bounded below on the unit disk. Multiplying over all observations yields, for a constant $c_{z^m,N}>0$,
$$
 L_{z^m,N}(y)\ge
 c_{z^m,N}\frac{(1+r)^{-3/2}}{(1+\log r)^N}.\tag{5}
$$
The envelope is measurable by continuity in the parameter and a countable dense subset of the open disk. Integrating the lower bound in the last coordinate gives a divergent integral, since
$$
 \int_2^\infty\frac{r^{-1/2}}{(1+\log r)^N}\,dr=\infty.
$$
For example, the substitution $t=\log r$ gives an exponential numerator $e^{t/2}$ divided by a fixed power of $1+t$. Integrating over the other suffix coordinates in the unit disk preserves divergence, by Tonelli's theorem. The Shtarkov obstruction now proves the regret assertion.
∎

This proves the negative answer to Section 5.5 of [Kotłowski–Grünwald (2011)](https://proceedings.mlr.press/v19/kotlowski11a.html). If the comparator is normalized by its best-prefix likelihood, that factor is fixed and strictly positive and finite: $Z_\alpha\ge1$, the base density is bounded, and the MLE exists by the theorem. The conclusion is unchanged. Likewise, using only the best fixed parameter for the suffix amounts to the empty-prefix case of the theorem. Even evaluating only the suffix likelihood at the whole-sample MLE leaves an infinite integral, because the whole-sample envelope divided by an upper bound on the prefix likelihood is a lower bound for that suffix likelihood.

## An earlier planar discrepancy and an explicit companion
In 2009, [Grünwald and Harremoës (2009)](https://doi.org/10.1109/ISIT.2009.5205676) gave a three-dimensional canonical exponential family with finite redundancy and infinite regret and conjectured that such an example exists in dimension two. In fact this planar existence already follows from the earlier example by marginalization.

Let the base density in their example be proportional to
$$
 e^{-\sqrt{r^2+t^2}}(r^2+t^2)^{-5/4},
 \qquad (x,t)\in\mathbb R^2\times\mathbb R,\quad r=\|x\|_2.
$$
The planar marginal $h(x)$ satisfies, for $r\ge1$,
$$
 h(x)\ge c e^{-r}r^{-2}.
$$
To see this, integrate over $|t|\le\sqrt r$, where $\sqrt{r^2+t^2}\le r+1/2$ and $r^2+t^2\le2r^2$. The integration interval has length $2\sqrt r$. Tilting the planar marginal by $\theta\in\mathbb R^2$ is precisely taking the planar marginal of the original tilt by $(\theta,0)$. The three-dimensional boundary partition function at norm one is finite: the spherical angular integral is $4\pi\sinh u/u$, and the resulting radial tail is proportional asymptotically to $u^{-3/2}$. By radial symmetry it is constant on the unit sphere; its interior values are no larger. The partition function diverges for parameter norms greater than one, as follows also by integrating over any fixed small angular cap on which the linear tilt exceeds the exponential radial decay. The planar family therefore has full closed disk natural domain. Finite redundancy transfers from the original three-dimensional example by data processing for relative entropy, projecting a reference density as well as each member of the family. The unit tilt $\theta=x/r$ gives a likelihood envelope bounded below by $c'r^{-2}$, which is not integrable on $\mathbb R^2$. Thus the earlier three-dimensional example already implies finite redundancy and infinite regret in dimension two. This deduction is not counted as a separate new historical solution.

For completeness, the radial family of Section 2 provides a direct explicit planar illustration.
**Proposition 2.**
If $3/2<\alpha\le2$, for example $\alpha=7/4$, then the planar family $p_{\theta,\alpha}$ on its full natural parameter domain has finite expected minimax redundancy and infinite worst-case regret.

*Proof.*
By (3) the domain is the closed disk. Monotonicity of $A$ gives $1\le Z_\alpha(\theta)\le z_\alpha(1)=M_\alpha<\infty$. The same polar integral with the extra factor $\log(1+u)$ is uniformly finite, since $u^{1/2-\alpha}\log(1+u)$ is integrable at infinity. Therefore $\sup_\theta\mathbb E_{\theta,\alpha}\log(1+\|X\|_2)<\infty$.

The reference density $g(x)=c_g(1+\|x\|_2)^{-3}$ is integrable, and
$$
 \log\frac{p_{\theta,\alpha}(x)}{g(x)}
 \le \log(c_\alpha/c_g)+(3-\alpha)\log(1+r).
$$
Its positive part is uniformly $p_{\theta,\alpha}$-integrable. The negative part is integrable as well, since $v(-\log v)\le1/e$ on $0<v<1$ applied to $v=p_{\theta,\alpha}/g$. Hence $\sup_\theta D(p_{\theta,\alpha}\Vert g)<\infty$. For each sample size, the product reference density gives finite expected redundancy.

On the other hand, $\theta=x/r$ for $r>0$ gives
$$
 \sup_{\theta\in\Theta_\alpha}p_{\theta,\alpha}(x)\ge
 c_\alpha M_\alpha^{-1}(1+r)^{-\alpha},
$$
whose integral diverges for $\alpha\le2$. Thus worst-case regret is infinite. All finite-prefix and finite-horizon envelopes likewise diverge: fix the prefix, restrict all but one free observation to the unit disk, and use the same boundary tilt for the remaining observation. The other likelihood factors have uniform positive lower bounds because $1\le Z_\alpha\le M_\alpha$.
∎
The closed natural domain in Proposition 2 is not regular under the full-domain convention of [Kotłowski–Grünwald (2011)](https://proceedings.mlr.press/v19/kotlowski11a.html). Theorem 1 instead requires the critical exponent $3/2$, with a logarithmically divergent boundary partition function. We do not assert finite expected redundancy for that critical family.

## Related work and scope
[Grünwald and Harremoës (2009)](https://doi.org/10.1109/ISIT.2009.5205676) developed the finiteness relations among redundancy, regret and Jeffreys integrals and furnished the antecedent radial three-dimensional construction. Their planar discrepancy follows as above. [Bar-Lev, Bshouty, Grünwald and Harremoës (2010)](https://doi.org/10.1016/j.stamet.2010.06.001) gave examples of finite Shtarkov integrals and improper Jeffreys integrals, a different finiteness issue. [Harremoës (2025)](https://doi.org/10.3390/stats8040093) discusses the one-dimensional equivalence and three-dimensional discrepancy in Section 4. Neither the general Shtarkov criterion nor the earlier discrepancy of expected and pointwise regret is new here.

The conditional normalization criterion and the convention for initial data are classical; see [Shtarkov (1987), *Universal sequential coding of single messages*](https://www.mathnet.ru/eng/ppi811); [Hedayati–Bartlett (2012)](https://proceedings.mlr.press/v23/hedayati12.html), [2017](https://doi.org/10.1109/TIT.2017.2735799). [Hedayati and Bartlett (2012)](https://proceedings.mlr.press/v23/hedayati12.html), [2017](https://doi.org/10.1109/TIT.2017.2735799) and [Bartlett et al. (2013)](https://arxiv.org/abs/1305.4324) study optimality and horizon independence when the relevant conditional laws are proper. The Tweedie example in Section 3.3 of [Bartlett et al. (2013)](https://arxiv.org/abs/1305.4324), with infinite unconditional regret, is different because conditioning permits the SNML prediction considered there. [Harremoës (2013)](https://arxiv.org/abs/1301.6465) gives a divergent conditional Jeffreys posterior for a family with finite ordinary minimax regret, which does not imply failure of every predictor. [Watanabe and Roos (2015)](https://jmlr.org/papers/volume16/watanabe15a/watanabe15a.pdf) establish conditional asymptotic results for the multinomial model, not an unrestricted regular-family assertion. [Kojima and Komaki (2016)](https://arxiv.org/abs/1412.7794) compare variants of conditional normalized maximum likelihood, rather than establish their existence in every full regular family. [Grünwald and Roos (2019)](https://arxiv.org/abs/1908.08484) describe how initial conditioning can sometimes restore finite complexity. The survey of [Clarke and Chanda (2026)](https://doi.org/10.1214/26-SS155), Section 3, treats streaming prediction with univariate outcomes and Shtarkov normalization when finite. These developments do not remove the obstruction in Theorem 1: no normalized predictive strategy can dominate its divergent conditional likelihood envelope, even after an arbitrary fixed finite prefix.

The new historical result is confined to the negative answer to the first open question of [Kotłowski–Grünwald (2011)](https://proceedings.mlr.press/v19/kotlowski11a.html), in its full regular minimal family setting. We make no assertion about the separate question on equality of SNML and Jeffreys prediction, or the possibility of finite conditional regret for other families.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the exact original question, the complete proof and the related work. The review identified the direct marginal consequence of the earlier Grünwald–Harremoës example and limited the historical claim accordingly.
