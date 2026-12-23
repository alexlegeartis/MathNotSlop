# Question and answer

Feo, Posteraro and Roberto (Feo, Posteraro, and Roberto 2014, 897, after Proposition 5.2) ask for

> *the extremal functions, if any, in the weak Cheeger inequality above*

and single out their distribution $m_\alpha$. In their class $\mathcal F$, $\mu=f\,dx$ is a symmetric, full-support probability law on $\mathbb R$; $f$ is positive, and is strictly log-convex on either half-line. For a bounded smooth $u$ with median zero, the question concerns $$\int |u|\,d\mu\ \le\ \beta_*(s)\int |u'|\,d\mu+s\,\operatorname{osc}u .$$ Here $\beta_*(s)$ is the least nonnegative coefficient, and oscillation means essential supremum minus essential infimum. Use $V(u)=\int f\,d|Du|$ for the bounded-variation relaxation.

Let $E_p=\{|x|>R_p\}$ have mass $p$ and write $C_p=E_p^c$. Set $J=f\circ F^{-1}$, with $F$ the distribution function. For $0<s<1/2$ define $$I(p)=2J(p/2),\qquad \beta_*(s)=\max_{s\le p\le1/2}\frac{p-s}{I(p)} .$$



**Theorem 1**. *The maximum occurs at a unique $p_s>s$. With equality understood up to null sets, all bounded-variation extremizers of median zero are as follows:*

- *If $p_s<1/2$, then $u=c\mathbf{1}_{E_{p_s}}$, $c\in\mathbb R$.*

- *If $p_s=1/2$, then $u=\pm(a\mathbf{1}_{E_{1/2}}-b\mathbf{1}_{C_{1/2}})$, $a,b\ge0$.*

*No nonzero smooth function attains equality. Every sequence of smooth median-zero functions of oscillation one whose deficit tends to zero approaches the listed family in $L^1(\mu)$. Conversely each listed function is a limit of smooth functions with vanishing deficit.*



For the requested model $dm_\alpha=\alpha[2(1+|x|)^{1+\alpha}]^{-1}dx$, one has $R_p=p^{-1/\alpha}-1$ and $I(p)=\alpha p^{1+1/\alpha}$. Maximizing the quotient gives $$p_s=\min\{(\alpha+1)s,1/2\},\qquad
 \beta_*(s)=\frac{p_s-s}{\alpha p_s^{1+1/\alpha}} .$$ Thus the two-amplitude case begins at $s=1/[2(\alpha+1)]$.

# Equality from one contact mass

The one-dimensional isoperimetric result of Bobkov and Houdré (Bobkov and Houdré 1997) in the sharp equality form of (Feo, Posteraro, and Roberto 2014, Theorem 3.13 and Remark 3.15) gives the profile $I$ above for $p\le1/2$. Only $E_p$ minimizes perimeter when $0<p<1/2$; at half mass precisely $E_{1/2}$ and $C_{1/2}$ minimize. The function $I$ is strictly convex by (Feo, Posteraro, and Roberto 2014, Proposition 2.2). The line $p\mapsto(p-s)/\beta_*(s)$ lies below $I$. It touches at a maximizer, and cannot touch twice by strict convexity. Positivity of the maximum gives $p_s>s$.

Write $M_\pm=\operatorname{ess\,sup}u_\pm$, $E_t^\pm=\{u_\pm>t\}$, $p_t^\pm=\mu(E_t^\pm)$, and $P(E)=V(\mathbf{1}_E)$. Median zero gives $p_t^\pm\le1/2$ and $\operatorname{osc}u=M_++M_-$. Weighted coarea and layer cake give the exact identity $$\beta_* V(u)+s\operatorname{osc}u-\int|u|\,d\mu
 =\sum_{\pm}\int_0^{M_\pm}\!\big[\beta_* P(E_t^\pm)+s-p_t^\pm\big]\,dt .$$ Each integrand is nonnegative. At equality almost every active level is isoperimetric and has mass $p_s$. Nested levels of equal mass agree modulo null sets, so each sign part is a constant times one indicator. Below half mass both signs would have to occupy the same $E_{p_s}$, which is impossible unless one is absent. At half mass two active signs must occupy complementary minimizers. This proves the list and its converse. Each nonzero member jumps at the two boundary points and has no continuous representative.

At $s=1/2$ the optimal coefficient is zero. Equality permits the same two amplitudes, now on *any* measurable half-mass set and its complement: each active level must have mass $1/2$, without any perimeter restriction. For $s>1/2$ only zero attains equality. Thus no positive value of $s$ admits a nonzero smooth extremizer in the strict class.

# What approaching equality means

Let $0<s<1/2$ be fixed. If $\operatorname{osc}u_j=1$, the median condition gives $|u_j|\le1$. Vanishing deficit bounds $V(u_j)$ because $\beta_*(s)>0$. On compact intervals $f$ is bounded below, so local BV compactness, a diagonal subsequence, and tightness of $\mu$ give $u_j\to v$ in $L^1(\mu)$ along a subsequence. Almost-everywhere convergence preserves median zero; a subsequence of both endpoints of the ranges shows that $\operatorname{osc}v\le1$. Lower semicontinuity of weighted variation and the inequality already proved yield $$\beta_* V(v)+s\ \le\ \int|v|\,d\mu
 \ \le\ \beta_* V(v)+s\operatorname{osc}v
 \ \le\ \beta_* V(v)+s .$$ Hence $v$ is a listed extremizer with oscillation one and $V(u_j)\to V(v)$ along that subsequence. Every subsequence has such a further subsequence, proving the distance assertion.

Conversely, smooth a one-sign indicator monotonically just inside its support near the two endpoints, so zero remains a median. For the two-sign case interpolate monotonically across each original boundary, crossing zero exactly there; choose smooth half-transitions flat at zero. The positive and negative supports still have half mass. As the collars shrink, oscillation is unchanged and the two variation contributions converge to the jumps times their respective densities. This proves the smooth sharpness assertion and justifies optimality of the displayed coefficient even in the original function class.

# If strict log-convexity is dropped

For a positive continuous symmetric density log-convex on the half-lines and of full support, the formula for $I$ still holds, with $E_p$ minimizing. For instance, multiply $f$ by $(1+|x|)^{-\varepsilon}$ and normalize. The new densities have strict log-convexity and converge locally uniformly to $f$, with a common constant multiple of $f$ as majorant. The quantiles converge locally uniformly on $(0,1)$, hence so do the profiles. For sets of finite weighted perimeter, dominated convergence of mass and perimeter transfers the inequality (using profile symmetry above half mass). Evaluation on $E_p$ gives equality.

For $0<s<1/2$, let $K_s=\{p\in[s,1/2]:\beta_*(s)I(p)=p-s\}$. This is a point or a compact interval by convexity. A nonzero smooth extremizer exists *if and only if $K_s$ has positive length*. Necessity follows from coarea: almost all active masses must belong to $K_s$, whereas the superlevel mass of a continuous nonconstant sign part is strictly decreasing between zero and its supremum. Indeed every intermediate open value interval has a nonempty open preimage and $\mu$ has full support. For sufficiency choose $p<q$ in $K_s$ and a smooth radial function increasing from zero on $|x|\le R_q$ to one on $|x|\ge R_p$. Every active level is a centered two-tail set of mass in $[p,q]$, and zero is a median. This proves the criterion without asserting uniqueness of minimizers for non-strict densities.

# Related work

The isoperimetric profile, minimizers, and sharp-coefficient duality are prior results (Bobkov and Houdré 1997; Bobkov 2007; Feo, Posteraro, and Roberto 2014). The new contact-mass argument gives the full sign classification, smooth nonattainment, and compactness of normalized near-extremizers.

# AI Usage

OpenAI Dot developed the contact-mass and coarea argument, the compactness proof and the criterion without strictness.

# AI Reviewers

An independent OpenAI Dot review checked the original question, the equality and coarea arguments, compactness, and non-strict extension. No formal or human verification is claimed.





Bobkov, Sergey G. 2007. “Large Deviations and Isoperimetry over Convex Probability Measures with Heavy Tails.” *Electronic Journal of Probability* 12: 1072–1100.





Bobkov, Sergey G., and Christian Houdré. 1997. “Some Connections Between Isoperimetric and Sobolev-Type Inequalities.” *Memoirs of the American Mathematical Society* 129 (616): viii+111.





Feo, Filomena, Maria Rosaria Posteraro, and Cyril Roberto. 2014. “Quantitative Isoperimetric Inequalities for Log-Convex Probability Measures on the Line.” *Journal of Mathematical Analysis and Applications* 420: 879–907. <https://doi.org/10.1016/j.jmaa.2014.05.005>.




