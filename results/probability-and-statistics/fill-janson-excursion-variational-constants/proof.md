# Sharp Brownian-excursion variational constants for random trees (2007)

Fill and Janson, *Precise logarithmic asymptotics for the right tails of some limit random variables for random trees*, Annals of Combinatorics 12(4), 403–416 (2009), preprint arXiv:math/0701259v1 (2007), define \(\mathcal K\) as all nonnegative, absolutely continuous functions on \([0,1]\) vanishing at both endpoints with squared derivative integral at most one. For each of their two functionals \(\Psi\), the logarithmic right-tail rate of \(\Psi(B_{\rm ex})\), where \(B_{\rm ex}\) is the standard Brownian excursion on \([0,1]\), is \(-1/(2\gamma^2)\); here \(\gamma=\max_{f\in\mathcal K}\Psi(f)\). This probabilistic principle is their Theorems 2.1 and 2.4. The present proof evaluates the two open global maxima.

## Wiener-index question and answer

Example 4.4, printed/PDF pp. 8–9, states the maximum over symmetric unimodal functions is \(1/\sqrt{30}\) but leaves the unrestricted maximum undetermined. Its explicit final request on p. 9 is “Problem. Find γ for the random variable ζ.” Source: https://arxiv.org/pdf/math/0701259v1#page=9.

Let \(m(f;s,t)=\min_{u\in[s,t]} f(u)\), and let
\[
 \Phi(f)=2\int_{0<s<t<1} [f(s)+f(t)-2m(f;s,t)]\,ds\,dt.
\]
The problem is to compute \(\gamma=\max_{f\in\mathcal K}\Phi(f)\) for the full class, not merely the symmetric unimodal subclass. Here \(\zeta=\Phi(B_{\rm ex})\). The exact answer is
\[
 \gamma=\frac{1}{\sqrt{30}},\qquad \lim_{x\to\infty}x^{-2}\log\Pr(\zeta>x)=-15.
\]
The given article already proved the symmetric-unimodal lower bound and exhibited the corresponding maximizing shape. The new part is the global upper bound; it does not depend on assuming concavity, monotonicity or symmetric unimodality of the maximizer.

The decisive mechanism is to express the tree distance functional in terms of open excursion intervals at each height. A branch of total length \(m\) splitting into children cannot increase a certain squared-weight primitive. This solves the variational problem without a symmetry assumption.

## Subtree-power question and answer

The article explicitly restricts its subtree power discussion to \(\alpha>1/2\) on printed/PDF p. 9. Example 4.6 (pp. 10–11) concerns \(1/2<\alpha<1\), where the previously computed symmetric-unimodal extremum \(1/\sqrt{2\alpha+1}\) is only a lower bound for the full variational maximum. Its explicit closing request on p. 11 is “Problem. Find γ for Wα when α < 1.” See https://arxiv.org/pdf/math/0701259v1#page=11 and the functional definition in Eq. (9), p. 9. This is a separate explicitly posed constant problem, not merely an expectation of symmetry.

For \(\alpha\in(1/2,1)\), let \(m(f;s,t)=\min_{u\in[s,t]}f(u)\). The source functional is
\[
\begin{split}
 \Phi_\alpha(f)={}&\alpha\int_0^1
       [t^{\alpha-1}+(1-t)^{\alpha-1}]f(t)\,dt\\
 &+\alpha(1-\alpha)\int_{0<s<t<1}
    (t-s)^{\alpha-2}[f(s)+f(t)-2m(f;s,t)]\,ds\,dt.
\end{split}
\]
The exact answer is
\[
 \gamma_\alpha=\max_{f\in\mathcal K}\Phi_\alpha(f)
  =\frac{1}{\sqrt{2\alpha+1}},\qquad
 \lim_{x\to\infty}x^{-2}\log\Pr(W_\alpha>x)=-\frac{2\alpha+1}{2}.
\]
Here \(W_\alpha=\Phi_\alpha(B_{\rm ex})\) in the source normalization, not an unscaled discrete tree statistic. Theorem 2.4 applies as already explained in source Example 4.6, taking a Hölder exponent strictly between \(1-\alpha\) and \(1/2\). No new claim is made for \(\alpha\geq1\), already known in the source; \(\alpha\leq1/2\) is outside the question. The previously proved symmetric-unimodal lower bound is credited. The key new step is a direct level-set cancellation of the singular-looking Eq. (9), followed by an upper bound where branch splits cannot improve the objective.

## Shared deterministic level-set estimate

Let \(\mathcal K\) be the set of real absolutely continuous functions \(f\) on \([0,1]\) with \(f(0)=f(1)=0,\ f\geq 0\) and \(\int_0^1 |f'(t)|^2\,dt\leq 1\). For \(h>0\), write \(\mathcal I_f(h)\) for the open interval components of \(\{t:f(t)>h\}\) and \(\ell_I(h)\) for the length of \(I\). First suppose that \(f\) is polygonal, with strictly positive and distinct heights of its finitely many interior vertices and no horizontal segments. For a continuous \(w:[0,1]\to[0,\infty)\), define
\[
  G(x)=\int_0^x w(s)^2\,ds .
\]
Assume that \(G(a+b)\geq G(a)+G(b)\) whenever \(a,b\geq0\) and \(a+b\leq1\).

At a noncritical height \(h\), a component \(I=(a_I,b_I)\) has endpoints on affine segments of nonzero slope. As \(h\) increases without meeting a vertex height, its length decreases with
\[
 -\ell_I'(h)= |f'(a_I)|^{-1}+|f'(b_I)|^{-1}.
\]
For \(t\) outside the finitely many preimages of vertex heights, put \(L(t)=\ell_I(f(t))\), where \(I\) is the unique adjacent superlevel component having \(t\) in its boundary. Define \(L\) arbitrarily on the exceptional finite set. Changing variables \(h=f(t)\) on each affine segment gives
\[
 2\int_0^\infty \sum_{I\in\mathcal I_f(h)} w(\ell_I(h))\,dh
  =\int_0^1 w(L(t))|f'(t)|\,dt,
\]
because each regular component has two boundary points. A second change of variables, this time in the unweighted length integral, gives
\[
 \int_0^1 w(L(t))^2\,dt
 =\int_0^\infty\sum_{I\in\mathcal I_f(h)}
        w(\ell_I(h))^2(-\ell_I'(h))\,dh .
\]
On each interval of regular heights the integrand is the negative derivative of \(\sum_I G(\ell_I(h))\). At height zero there is one component of limiting length 1; just above the overall maximum there are no components. At a local maximum a component disappears continuously with length tending to zero. At an interior local minimum a single component of limiting length \(m\) splits into two child components of limiting lengths \(m_1,m_2\) with \(m_1+m_2=m\), since the single separating point has zero length. Monotone crossings of vertices leave the component lengths continuous. These are all transitions since the positive vertex heights are distinct. Telescoping the finitely many intervals of regular heights, the preceding integral exactly equals
\[
 G(1)+\sum_{\text{splits}}\bigl[G(m_1)+G(m_2)-G(m)\bigr]\leq G(1).
\]
Cauchy–Schwarz thus yields the sharp general upper estimate
\[
 \boxed{2\int_0^\infty \sum_I w(\ell_I(h))\,dh
 \leq \sqrt{G(1)}\,\|f'\|_{L^2([0,1])}.}
\]
The important quantity is the primitive of the squared component weight: branching cannot increase the telescoping total if the primitive is superadditive.

For passage to a general \(f\in\mathcal K\), interpolate \(f\) at the nodes of the uniform partition with spacing \(1/n\). The derivative of the polygonal interpolation is the average of \(f'\) on each cell and converges to \(f'\) in \(L^2\): this follows from density of continuous functions and the \(L^2\)-contraction of cell averaging. The interpolation is nonnegative. At any fixed \(n\), the finitely many interior nodal values can be perturbed by arbitrarily small amounts to strictly positive, distinct values, while keeping both endpoints zero. The resulting derivatives approach those of the unperturbed interpolation in \(L^2\) as the perturbations vanish (finite-dimensional continuity); choose the perturbation to have derivative error at most \(1/n\). Finally divide by the maximum of 1 and the new derivative norm to obtain a polygonal function \(f_n\in\mathcal K\) of the required generic type. This scaling tends to 1, so \(f_n'\to f'\) in \(L^2\), and \(\|f_n-f\|_\infty\leq\|f_n'-f'\|_2\to0\) by the common zero left endpoint. We will apply the estimate to \(f_n\) and pass to the desired continuous functional, rather than assuming any convergence of component trees.

## Application: Wiener-index functional

Layer cake gives, for every continuous nonnegative excursion,
\[
 \int_0^1 f(t)\,dt=\int_0^\infty\sum_{I\in\mathcal I_f(h)}\ell_I(h)\,dh,
 \quad
 \int_{0<s<t<1}m(f;s,t)\,ds\,dt
 =\frac12\int_0^\infty\sum_I\ell_I(h)^2\,dh .
\]
The second identity follows since \(m(f;s,t)>h\) means both endpoints lie in the same interval component of the superlevel set, and the triangular region \(s<t\) inside a component of length \(\ell\) has area \(\ell^2/2\). All integrands are nonnegative; countable component sums and Tonelli are legitimate. Also, \(\int_{s<t}(f(s)+f(t))\,ds\,dt=\int_0^1 f(t)\,dt\). Thus
\[
 \Phi(f)=2\int_0^\infty\sum_I \ell_I(h)(1-\ell_I(h))\,dh.
\]
Use \(w(s)=s(1-s)\), so
\[
 G(x)=x^3/3-x^4/2+x^5/5,\quad G(1)=1/30.
\]
For superadditivity, write \(\rho(s)=s^2(1-s)^2\), symmetric about \(1/2\) and increasing on \([0,1/2]\), decreasing on \([1/2,1]\). Fix \(b\in[0,1]\). The integral over a length-\(b\) interval, \(H_b(a)=\int_a^{a+b}\rho(s)\,ds\) for \(0\leq a\leq1-b\), has derivative \(\rho(a+b)-\rho(a)\). By the symmetry and monotonicity of \(\rho\) as a function of distance from \(1/2\), this is nonnegative for \(a\leq (1-b)/2\) and nonpositive for \(a\geq(1-b)/2\). Indeed, \((a+b-1/2)^2-(a-1/2)^2=b(2a+b-1)\). Hence the minimum of \(H_b\) is at an endpoint, whose two values agree by symmetry. Thus \(G(a+b)-G(a)=H_b(a)\geq H_b(0)=G(b)\), as needed, including \(b=0,1\).

The shared estimate gives \(\Phi(f_n)\leq1/\sqrt{30}\) for the polygonal approximations. The minimum over any compact interval is 1-Lipschitz in the uniform norm, so \(|\Phi(f)-\Phi(g)|\leq4\|f-g\|_\infty\). Passing to the limit proves the upper bound for every \(f\in\mathcal K\).

For equality take the symmetric excursion \(f_*(t)=\sqrt{30}(t^2-4t^3/3)\) on \([0,1/2]\) and define \(f_*(t)=f_*(1-t)\) on the other half. Its derivative on the first half is \(\sqrt{30}\,2t(1-2t)=\sqrt{30}\,w(1-2t)\). On either half the superlevel component abutting \(t\) has length \(|1-2t|\). Direct change of variables along the increasing branch gives
\[
 \|f_*'\|_2^2=30\int_0^1 w(s)^2\,ds=1,\quad
 \Phi(f_*)=2\int_0^{1/2} w(1-2t)f_*'(t)\,dt
 =\sqrt{30}\int_0^1w(s)^2\,ds=1/\sqrt{30}.
\]
This also recovers the source's known symmetric-unimodal extremum, where the novelty is the global inequality. Fill–Janson's Theorem 2.1 therefore gives the stated tail exponent. No claim is made about finer prefactors or full equality classification.

Optional elementary consequence, not another original question: the full maximizer need not be unimodal. Fix \(a\in(0,1)\). On each of the intervals \([0,a]\) and \([a,1]\), make a symmetric arch vanishing at its endpoints, with derivative \(\sqrt{30}\,w(L-2u)\) on the first half of a length-\(L\) arch (local variable \(u\)) and its negative reflected derivative on the second half. Each arch contributes derivative energy \(30G(L)\) and functional value \(\sqrt{30}G(L)\) by the same component integration; cross-component distance contributions are already included in the weight \(w(\ell)=\ell(1-\ell)\) on the full unit time domain. Because \(\rho(s)=\rho(1-s)\), \(G(a)+G(1-a)=G(1)\). The joined nonunimodal excursion belongs to \(\mathcal K\) and has the same maximum. This observation is not used in the proof.

## Application: the subtree-power functional

For fixed \(f\in\mathcal K\), the interval distance 
\(d_f(s,t)=f(s)+f(t)-2m(f;s,t)\) is nonnegative and at most
\(2\|f'\|_2\sqrt{t-s}\), since both terms \(f(s)-m\) and \(f(t)-m\) obey this bound without the factor 2 by absolute continuity and Cauchy–Schwarz. This proves integrability of the second term of \(\Phi_\alpha\), since \((t-s)^{\alpha-3/2}\) is integrable over \(s<t\) for precisely \(\alpha>1/2\) in this estimate. The first term is plainly integrable.

At level \(h>0\), let \(I=(a,b)\) be a component of \(\{f>h\}\), with \(\ell=b-a\). The layer-cake contribution from the first term to this component at that height is
\[
 B_I=b^\alpha-a^\alpha+(1-a)^\alpha-(1-b)^\alpha.
\]
For the distance term, the integrand \(d_f(s,t)\) is the integral over \(h>0\) of
\(\sum_I(1_{\{s\in I,t\notin I\}}+1_{\{t\in I,s\notin I\}})\).
In fact the count is zero when neither endpoint is above the level or when both are in the same component; one when exactly one endpoint is above, and two when the endpoints are in distinct components. This agrees with the layer representation of \(f(s)+f(t)-2m(f;s,t)\), including boundary heights up to null sets. The cross integral for a fixed component \(I\) counts unordered pairs with exactly one endpoint in \(I\); by symmetry of \(|t-s|^{\alpha-2}\), this is represented once by a variable \(t\in I\), another variable \(s\in[0,1]\setminus I\).

Integrating the kernel on the left gives
\[
\begin{split}
 \alpha(1-\alpha)\int_a^b\int_0^a (t-s)^{\alpha-2}\,ds\,dt
 &=\alpha\int_a^b[(t-a)^{\alpha-1}-t^{\alpha-1}]\,dt\\
 &=\ell^\alpha-(b^\alpha-a^\alpha).
\end{split}
\]
On the right the reflected computation gives \(\ell^\alpha-[(1-a)^\alpha-(1-b)^\alpha]\). These formulas hold at \(a=0\) or \(b=1\) too, with the corresponding outside integral zero. Both kernel cross integrals are finite because \(\alpha>0\). Adding the two expressions to \(B_I\) yields exactly \(2\ell^\alpha\). No rearrangement of conditionally convergent terms is involved: the original terms, each layer count, and all cross integrals are nonnegative, so Tonelli applies including countably many components. Consequently
\[
 \Phi_\alpha(f)=2\int_0^\infty\sum_{I\in\mathcal I_f(h)}\ell_I(h)^\alpha\,dh.
\]
This is also the mass-of-component representation studied in related later work by Delmas–Dhersin–Sciauveau (see priority below); the present cancellation directly connects it to the original Eq. (9).

Now \(w(s)=s^\alpha\) has superadditive primitive \(G(x)=x^{2\alpha+1}/(2\alpha+1)\), since \((a+b)^r\geq a^r+b^r\) for \(a,b\geq0\), \(r=2\alpha+1>1\) (differentiate in \(a\), for example). Apply the shared inequality to generic polygonal approximations \(f_n\in\mathcal K\). It yields \(\Phi_\alpha(f_n)\leq1/\sqrt{2\alpha+1}\). The first term converges by uniform convergence and integrable weights. The second converges by dominated convergence: \(d_{f_n}(s,t)\to d_f(s,t)\) at each pair, while \(d_{f_n}(s,t)\leq2\sqrt{t-s}\) uniformly in \(n\). The preceding integrability estimate applies. Thus the bound holds on the full class.

For equality take
\[
 f_\alpha(t)=\frac{\sqrt{2\alpha+1}}{2(\alpha+1)}
             \bigl(1-|1-2t|^{\alpha+1}\bigr).
\]
It is nonnegative, has zero endpoints, and its derivative is \(\sqrt{2\alpha+1}(1-2t)^\alpha\) for \(t<1/2\) and the negative reflection afterwards. Its squared derivative integral equals \((2\alpha+1)\int_0^1 s^{2\alpha}ds=1\). At level \(h=f_\alpha(t)\), \(0<t<1/2\), its single superlevel component has length \(1-2t\). Hence
\[
 \Phi_\alpha(f_\alpha)=2\sqrt{2\alpha+1}\int_0^{1/2}(1-2t)^{2\alpha}\,dt
 =1/\sqrt{2\alpha+1}.
\]
This verifies the exact global maximum and the source tail theorem gives the claimed exponent. No finer prefactor, uniqueness of maximizer, or unrelated subtree-power problem is claimed.

## Related Work and scope

The historical questions are two explicitly distinct requests in arXiv:math/0701259v1, printed/PDF pp. 9 and 11. Janson (2003) previously identified the Wiener limit as an excursion functional; Janson–Chassaing (2004) obtained logarithmic tail order by another method. Fill–Janson's own Theorems 2.1 and 2.4 establish the probabilistic tail principle and their Examples 4.4 and 4.6 know the lower bounds attained by the symmetric unimodal profiles above. These ingredients are not claimed anew.

The component-mass representation has prior antecedents in Delmas–Dhersin–Sciauveau (2018), Eqs. (14)–(15) and Cor. 3.2, and Fill–Janson's 2021 preprint arXiv:2104.02715v1 Remark 1.26 specifically identifies the equivalent representation for \(\alpha>1/2\), with the real-tree formulation of Abraham–Delmas–Nassif, Theorem 1.1. Integrating over the time points inside each component converts the mass representation into the level-set sum with the corresponding exponent. The new contribution is a direct proof of the two sharp unrestricted deterministic maxima by the superadditive squared-weight primitive; we do not claim the component-mass representation or Brownian large-deviation theorem as new. The 2021 preprint was inspected, but the final 2022 publisher PDF was inaccessible to the priority check. No earlier exact global variational extrema were identified in the sources checked; this is a scoped conclusion, not an absolute firstness claim. The α≥1 case and finer tail prefactors are not claimed.

- [Fill–Janson (2007 preprint; 2009 journal)](https://arxiv.org/abs/math/0701259).
- [Janson, Wiener index limit (2003)](https://doi.org/10.1002/rsa.10074).
- [Janson–Chassaing, ISE center of mass and Wiener index (2004)](https://doi.org/10.1214/ECP.v9-1088).
- [Delmas–Dhersin–Sciauveau, component-mass formulation (2018)](https://arxiv.org/abs/1605.04245).
- [Fill–Janson, subtree powers, 2021 preprint (2022 journal)](https://arxiv.org/abs/2104.02715v1).
- [Abraham–Delmas–Nassif, real-tree formulation](https://arxiv.org/abs/2009.08185).

## AI Usage and Reviewers

OpenAI Dot developed the level-set bound, its two applications and the manuscript. A separate OpenAI Dot mathematical research agent independently checked both proofs, the exact 2007 problem formulations and related work. No formal proof-assistant verification or human review is claimed.
