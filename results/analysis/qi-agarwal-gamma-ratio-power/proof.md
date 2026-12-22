# Original question

In Section 12.3 of (Qi and Agarwal 2019, 37), Qi and Agarwal ask about the monotonicity and convexity of $$f_{p,q;s,t}(x)=
 \left[\frac{\Gamma(x+t)}{\Gamma(x+s)}\right]^{p/(t-s)}-qx,
 \qquad x>-\min\{s,t\},$$ where $p\ne0$, $q\in\mathbb R$, $0<|t-s|\ne1$. This is their third open problem.

# Classification

Put $d=|t-s|$, $y=x+\min\{s,t\}$, and $$\begin{aligned}
 G(y)&=\left(\frac{\Gamma(y+d)}{\Gamma(y)}\right)^{1/d},\qquad
 a(y)=(\log G)'(y),\\
 R(y)&=-a'(y)/a(y)^2,\qquad V(y)=pG(y)^p a(y).
\end{aligned}$$ The problem reduces to $G(y)^p-qy$ on $y>0$. The function $R$ is strictly monotone from $d$ at zero to $1$ at infinity.

If $p<0$, $f$ is strictly convex, and it is strictly decreasing exactly when $q\ge0$. Otherwise it has a unique strict minimum.

For $p>0$, $f$ is convex exactly when $p\ge\max\{1,d\}$, and concave exactly when $p\le\min\{1,d\}$, with strict curvature including those threshold parameters. Between the thresholds it has one inflection, at the unique solution $y_*$ of $R(y_*)=p$: it is convex then concave if $d<1$, and concave then convex if $d>1$.

To determine monotonicity for $p>0$, define $$V_0=\begin{cases}
 +\infty&p<d,\\ \Gamma(d)&p=d,\\0&p>d,
 \end{cases}
 \qquad
 V_\infty=\begin{cases}
 0&p<1,\\1&p=1,\\+\infty&p>1.
 \end{cases}$$ Let $m$ and $M$ be the minimum and maximum of these two numbers, including $V(y_*)$ as a third number only when $\min\{1,d\}<p<\max\{1,d\}$. Then $f$ is strictly increasing exactly when $q\le m$, strictly decreasing exactly when $q\ge M$, and neither otherwise. In the intermediate range the only additional scalar evaluation is at the unique solution of the monotone equation $R(y)=p$.

# Proof

Subtracting the digamma integrals gives $$a(y)=\int_0^\infty e^{-yt}b(t)\,\mathrm dt,\qquad
 b(t)=\frac{1-e^{-dt}}{d(1-e^{-t})}.$$ Thus $a^2$ is the Laplace transform of $b*b$, and $-a'$ that of $t b(t)$. The logarithm $L=\log b$ has $$L''(t)=\frac{1}{4\sinh^2(t/2)}
        -\frac{d^2}{4\sinh^2(dt/2)},$$ of the strict sign of $d-1$, since $\sinh z/z$ increases strictly for $z>0$. For each $s\in(0,1)$, the logarithmic derivative of $b(st)b((1-s)t)/b(t)$ is $$sL'(st)+(1-s)L'((1-s)t)-L'(t).$$ It has the opposite strict sign. Integrating the ratio over $s$ gives $(b*b)(t)/(t b(t))$, of the same strict monotonicity in $t$. Hence its reciprocal $J(t)=t b(t)/(b*b)(t)$ increases strictly when $d>1$ and decreases strictly when $d<1$.

For each $y>0$ let $T$ have density proportional to $e^{-yt}(b*b)(t)$. Then $R(y)=\mathbb E_y J(T)$, with $R'(y)=-\operatorname{Cov}_y(T,J(T))$. The independent-copy formula for covariance makes its sign strict. All differentiations follow by exponential domination, since $b$ is bounded above and bounded away from zero. The change of variable $v=yt$ in $a$ and $-a'$, followed by dominated convergence using $b(0+)=1$ and $b(\infty)=1/d$, proves $R(\infty)=1$ and $R(0+)=d$.

Now $f'(x)=V(y)-q$ and $$V'(y)=pG(y)^p a(y)^2\,[p-R(y)].$$ This proves the curvature statements and shows that $V$ is strictly monotone except when there is the single interior extremum $y_*$. The endpoint expansions are $G(y)\sim\Gamma(d)^{1/d}y^{1/d}$, $a(y)\sim 1/(dy)$ at zero, and $G(y)\sim y$, $a(y)\sim1/y$ at infinity. These give the stated limits of $V$, including $-\infty$ and 0 for negative $p$. Taking the range of $V$ proves the exact slope tests. Even at an equality threshold the derivative cannot vanish on an interval, so the claimed monotonicity is strict.

# Related Work

The $p=1$ curvature case is classical (Elezović, Giordano, and Pečarić 2000). Qi and Guo (Qi and Guo 2016) give sharp complete-monotonicity thresholds for a divided-difference family that imply bounds on $R$. Strict monotonicity of $R$ supplies the intermediate-power turning point and the exact slope thresholds here.

# AI Usage

OpenAI Dot developed the convolution-kernel comparison, used it to prove strict monotonicity of the Laplace quotient, and worked out the complete power and slope classification.

# AI Reviewers

An independent OpenAI Dot reviewer checked the Laplace comparison, endpoint limits, and all parameter regimes of the classification.





Elezović, Neven, Carla Giordano, and Josip Pečarić. 2000. “The Best Bounds in Gautschi’s Inequality.” *Mathematical Inequalities & Applications* 3 (2): 239–52. <https://files.ele-math.com/articles/mia-03-26.pdf>.





Qi, Feng, and Ravi P. Agarwal. 2019. “On Complete Monotonicity for Several Classes of Functions Related to Ratios of Gamma Functions.” *Journal of Inequalities and Applications* 2019: 36. <https://doi.org/10.1186/s13660-019-1976-z>.





Qi, Feng, and Bai-Ni Guo. 2016. “Complete Monotonicity of Divided Differences of the Di- and Tri-Gamma Functions with Applications.” *Georgian Mathematical Journal* 23 (2): 279–91. <https://doi.org/10.1515/gmj-2016-0004>.




