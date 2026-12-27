::: slopquestion
Does the proposed two-sided Schoenberg estimate with the minimum of the two global second moduli hold? Do rational B-splines reproduce affine functions only when all positive weights coincide?
:::

# The strong converse

Use the positive affine-reproducing Schoenberg operator $S_{n,k}$ with equidistant knots $j/n$. At each $x$ it averages a random Greville point $Y$ with mean $x$ and variance bounded by [@t07 Theorem 4] $$V(x)\le \frac{\min\{2x(1-x),k/n\}}{n+k-1}.$$ The proposed lower estimate is $\|S_{n,k}f-f\|_\infty\ge c\Omega(f;n,k)$ with $c>0$ independent of $f,n,k$, where $\varphi(x)=\sqrt{x(1-x)}$ and $$\Omega=\min\left\{\omega_2^\varphi\left(f;\frac1{\sqrt{n+k-1}}\right),
\omega_2\left(f;\sqrt{\frac{k}{n(n+k-1)}}\right)\right\}.$$ Here the moduli take centered second differences over steps fitting the interval, of lengths $h\varphi(x)$ and $h$, respectively.

::: theorem
**Theorem 1**. *The lower estimate is false, even on smooth convex functions and on convex polynomials.*
:::

Let $n=m^3$, $k=m^2$, $\delta=m/(4n)$, $\eta=1/(4\sqrt n)$. Choose a smooth nonnegative bump $\rho$ supported in $(1/2,3/2)$ and positive near 1. Let $G(u)=\int_u^2(v-u)\rho(v)\,dv$ for $u\le2$, zero otherwise. Then $G$ is convex, bounded on $u\ge0$, with $G''=\rho$. Choose another smooth convex $H$ with bounded nonnegative second derivative supported in $(-1,1)$, positive near zero. Put $$f_m(x)=G(x/\delta)+H((x-1/2)/\eta).$$ The ordinary centered second difference at $x=\delta$ with step $\delta/2$, and the weighted one at $x=1/2$ with step $\eta$ (that is, $h=2\eta$), are each bounded below by a fixed positive number. These steps fit the stipulated scales since $n+k-1\le2n$; the other summand contributes nonnegatively by convexity. Thus $\Omega$ is bounded below. For the interior summand, Taylor's theorem and the zero first centered moment bound the error by $C V(x)/\eta^2\le C k/(n+k-1)=O(m^{-1})$. For the endpoint summand with $x\le4\delta$, Taylor gives error at most $C V(x)/\delta^2\le C/(n\delta)$. For $x>4\delta$, the endpoint summand vanishes at $x$, and its expected value is at most $$C\Pr(Y\le2\delta)\le \frac{C V(x)}{(x-2\delta)^2}\le\frac{C'}{n\delta}.$$ Both errors tend to zero uniformly. Convex polynomial approximations via Bernstein polynomials preserve the contradiction: approximation within $m^{-1}$ changes the error by at most $2m^{-1}$ and either modulus by at most $4m^{-1}$.

# Linear precision of rational splines

For a strictly increasing partition $0=x_0<\cdots<x_n=1$, clamp the ends with repetitions. Let $N_{j,k}$ be the degree-$k$ B-splines and $\xi_j=(x_{j+1}+\cdots+x_{j+k})/k$ the Greville points. For strictly positive $w_j$ define $$Rf(x)=\frac{\sum_{j=-k}^{n-1} w_jf(\xi_j)N_{j,k}(x)}{\sum_{j=-k}^{n-1}w_jN_{j,k}(x)}.$$

::: theorem
**Theorem 2**. *For every $n,k\ge1$, $R$ reproduces all affine functions if and only if all weights coincide.*
:::

Equal weights suffice by the ordinary Schoenberg identities. For necessity subtract $w_{-k}$ times the unweighted affine reproduction identity from the weighted one. With $b_j=w_j-w_{-k}$ this gives $\sum_j b_j(\xi_j-x)N_{j,k}(x)=0$ and $b_{-k}=0$. On the first open interval $(0,x_1)$ the nonzero basis indices are $-k,\ldots,0$. By the Cox--de Boor recurrence, $$N_{j,k}(x)=c_j x^{j+k}+O(x^{j+k+1}),\qquad c_j>0.$$ Indeed at degree zero the only active index is zero. At degree $d$ the leftmost active index $-d$ gets a nonzero constant times the leftmost degree-$d-1$ basis; all other active indices get a positive leading term from the first recurrence term (a factor proportional to $x$), and any second term has the same order and nonnegative coefficient. The convention for zero knot denominators is that the corresponding term vanishes. If some $b_j\ne0$ in this first interval, take the least such $j>-k$. Since $\xi_j>0$, the lowest nonzero power has coefficient $b_j\xi_jc_j$, contradiction. On each later interval $(x_l,x_{l+1})$ the only active indices range from $l-k$ to $l$. If all earlier coefficients vanish, then $b_l(\xi_l-x)N_{l,k}(x)=0$. Both last factors are positive there since $\xi_l\ge x_{l+1}$. Thus $b_l=0$, completing induction. The earlier cases $n=1$ or $k\le2$ and the degree-three equidistant case were known [@t06; @t07; @p07]. Piţul's thesis records unpublished progress by M. Woźniczka; we make no assertion about that unavailable proof. The first conjecture concerns precisely the minimum of global moduli, not every possible converse estimate.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the two-scale convex counterexample and the vanishing-order proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact variance and modulus scales, uniform endpoint errors, and the basis induction for arbitrary simple knots.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
