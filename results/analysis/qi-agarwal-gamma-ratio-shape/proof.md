# The question

Qi and Agarwal (Qi and Agarwal 2019, sec. 12.3, p. 37) ask for the monotonicity and convexity on $x>-\min(s,t)$ of $$f_{p,q;s,t}(x)=
   \left[\frac{\Gamma(x+t)}{\Gamma(x+s)}\right]^{p/(t-s)}-qx,
   \qquad 0<|t-s|\ne1,\quad p\ne0,\quad q\in\mathbb R.$$ Write $d=|t-s|$, $y=x+\min(s,t)$, and $g(y)=d^{-1}\log[\Gamma(y+d)/\Gamma(y)]$. Swapping $s,t$ leaves the expression unchanged, so up to an additive constant we study $F(y)=e^{p g(y)}-qy$ on $y>0$.

# Strict curvature ratio

The digamma integral gives $g'=\mathcal L[a]$, with $a(u)=(1-e^{-du})/[d(1-e^{-u})]$, where $\mathcal L$ is the Laplace transform with kernel $e^{-yu}$. This is continuous and positive, bounded above and below by positive constants, with $a(0+)=1$ and $a(\infty)=1/d$. Differentiating and convolving, $$R(y):=-\frac{g''(y)}{g'(y)^2}
 =\frac{\int_0^\infty e^{-yu}u\,a(u)\,du}
 {\int_0^\infty e^{-yu}(a*a)(u)\,du}
 =\mathbb E_y b(U),$$ $$b(u)=\left[\int_0^1\frac{a(ru)a((1-r)u)}{a(u)}\,dr\right]^{-1}.$$ Here the probability density of $U$ is proportional to $e^{-yu}(a*a)(u)$. No endpoint singularity occurs in these integrals.

Write $L=\log a$. For $u>0$, $$L''(u)=\frac{1}{4\sinh^2(u/2)}-\frac{d^2}{4\sinh^2(du/2)}.$$ Since $v\mapsto\sinh(v)/v$ is strictly increasing on $v>0$, $L''$ is positive for $d>1$ and negative for $d<1$. For $0<r<1$ the derivative of $L(ru)+L((1-r)u)-L(u)$ is $$rL'(ru)+(1-r)L'((1-r)u)-L'(u),$$ negative for $d>1$ and positive for $d<1$. Thus $b$ is strictly increasing for $d>1$, strictly decreasing for $d<1$. The ratio satisfies $R'=-\operatorname{Cov}_y(U,b(U))$ by dominated differentiation. The covariance has strict sign by the independent-copy formula $\frac12\mathbb E[(U-U')(b(U)-b(U'))]$, since the density is strictly positive on $(0,\infty)$. Hence $R$ strictly decreases for $d>1$, strictly increases for $d<1$. Its limits are $R(0+)=d,\ R(\infty)=1$: in the ratio of integrals rescale $u=v/y$; the boundedness of $a$ and formula $(a*a)(u)/u=\int_0^1a(ru)a((1-r)u)dr$ allow dominated convergence using the two limits of $a$.

# Exact curvature and monotonicity

Set $V(y)=p e^{p g(y)}g'(y)$, so $F'=V-q$ and $$F''=V'=p e^{p g(y)}g'(y)^2\,[p-R(y)].$$ For $p<0$, $F$ is strictly convex. For $p>0$ it is strictly concave if $p\le\min(1,d)$, strictly convex if $p\ge\max(1,d)$, and otherwise has exactly one inflection $y_*$ determined by $R(y_*)=p$. If $d>1$ the latter shape is concave then convex, and $V$ has a strict minimum; if $d<1$ it is convex then concave, and $V$ has a strict maximum. Strict signs include endpoint parameter values because the limits of $R$ are not attained.

For all cases define the two extended-real endpoint slopes $$E_0=\lim_{y\downarrow0}V(y)=
 \begin{cases}-\infty&p<0,\\+\infty&0<p<d,\\
 \Gamma(d)&p=d,\\0&p>d,\end{cases}
 \quad
 E_\infty=\lim_{y\to\infty}V(y)=
 \begin{cases}0&p<1,\\1&p=1,\\+\infty&p>1.\end{cases}$$ Indeed $\Gamma(y+d)/\Gamma(y)\sim\Gamma(d)y$ at zero and $\sim y^d$ at infinity, while $g'\sim1/(dy)$ and $\sim1/y$ respectively (also by the Laplace rescaling argument). Thus the endpoint asymptotics for $V$ and its finite values are exact.

Let $S=\{E_0,E_\infty\}$, including $V(y_*)$ in $S$ if there is an interior inflection. Then **$F$ is strictly increasing iff $q\le\min S$ and strictly decreasing iff $q\ge\max S$**. These characterize nondecreasing/nonincreasing too, since the nonconstant analytic $V$ cannot be identically $q$ on an interval. If neither condition holds, all stationary and monotonicity intervals are given without ambiguity as follows. On each monotone branch of $V$ with endpoint values $a_0,a_1$ (using $V(y_*)$ if present), there is exactly one root $F'=0$ iff $q$ is strictly between them. The sign of $F'$ is the sign of $V-q$, with crossing order dictated by that branch’s increasing/decreasing direction. If $q=V(y_*)$, then $y_*$ itself is stationary with no sign change. Endpoint limits equal to $q$ give no interior roots on that branch. In the mixed $d>1$ case both endpoint slopes are $+\infty$, so below the threshold every $F$ increases, above it there are two turning points with pattern increasing–decreasing–increasing, and at threshold the sole stationary point has no sign switch. For mixed $d<1$ both endpoints are zero: $q\le0$ implies everywhere increasing, $0<q<V(y_*)$ gives decreasing–increasing–decreasing, and $q\ge V(y_*)$ implies everywhere decreasing (one nonturning stationary point only at equality). Together these rules cover every original real parameter.

# Related work

The $p=1$ difference of gamma ratios and classical divided-difference inequalities are reviewed in (Qi and Agarwal 2019, secs. 2, 4 and 11). We make no novelty claim for fixed-sign parameter ranges that follow from those endpoint inequalities. The strictly monotone curvature ratio gives the unique inflection in the mixed range and determines the exact slope thresholds for every $q$.

# AI Usage

A research agent located the primary question and derived the Laplace-average curvature ratio, its strict monotonicity, and the complete parameter classification.

# AI Reviewers

A separate reviewing agent checked the original normalization, the log-curvature sign, the covariance argument, both endpoint limits, and the mixed-case turning points.





Qi, Feng, and Ravi P. Agarwal. 2019. “On Complete Monotonicity for Several Classes of Functions Related to Ratios of Gamma Functions.” *Journal of Inequalities and Applications*, 36. <https://doi.org/10.1186/s13660-019-1976-z>.




