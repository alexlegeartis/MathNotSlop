# The question and the sharp restriction

Ushakov [Ushakov, 1999, Section 1.3, pp. 22--23](https://api.pageplace.de/preview/DT0400.9783110935981_A19958795/preview-9783110935981_A19958795.pdf#page=32) asks whether there is a characteristic function $\phi$ with 

$$
\limsup_{|t|\to\infty}\Re\phi(t)<\left|\liminf_{|t|\to\infty}\Re\phi(t)\right|,
 \qquad \liminf_{|t|\to\infty}\Re\phi(t)<0.
$$

 The preceding Theorem 1.3.15 establishes that the upper limit is nonnegative. We strengthen it.

**Theorem 1**. The possible pairs 

$$
(L,A)=\left(\liminf_{|t|\to\infty}\Re\phi(t),\ 
 \limsup_{|t|\to\infty}\Re\phi(t)\right)
$$

 are exactly 

$$
-1\le L\le A\le1,\qquad A\ge L^2\ \text{if }L\le0.
$$

 Every such pair is attained by a symmetric real law with all polynomial moments. For each $0<B<1$ the sharp boundary pair $(-B,B^2)$ can be attained by a nonatomic law.

#### Necessity.

The bounds $-1\le L\le A\le1$ are immediate. For $L=-B<0$, fix $\varepsilon\in(0,B)$ and choose an arbitrarily large collection of positive times $t_i$ with $\Re\phi(t_i)\le -B+\varepsilon$, whose pairwise differences exceed a threshold beyond which $\Re\phi\le A+\varepsilon$. This is possible since the real part is even. For $X$ with characteristic function $\phi$, Jensen's inequality gives 

$$
(B-\varepsilon)^2
 \le \mathbb E\left|\frac1N\sum_{i=1}^N e^{it_iX}\right|^2
 \le \frac1N+\left(1-\frac1N\right)(A+\varepsilon).
$$

 Letting $N\to\infty$ and then $\varepsilon\downarrow0$ yields $A\ge B^2$. The case $L=0$ follows from $A\ge L$.

# Construction on the circle

Fix $0<B<1$. Choose integers $L_j=j$ and positive frequencies $n_j$ growing so fast that 

$$
n_j>2\sum_{i<j} L_i n_i,\qquad
 n_j\ge j^2\prod_{i\le j}(2L_i+1).
$$

 Convolve the Poisson kernel of parameter $B$, centered at $\pi$, with the Fejér kernel of degree $L_j$ on the circle, normalized with Haar probability measure. The resulting nonnegative trigonometric polynomial $Q_j$ has coefficients 

$$
a_{j,k}=\left(1-\frac{|k|}{L_j+1}\right)(-B)^{|k|}
 \quad(|k|\le L_j),
$$

 and zero coefficients beyond this range. Consider the classical Riesz-product construction using the density $\prod_{j=1}^N Q_j(n_jx)$ relative to Haar measure. Its integral is one: the only representation of zero as $\sum_{j=1}^N k_jn_j$, $|k_j|\le L_j$, has all digits zero by dominance of the largest frequency. In fact all these finite representations are unique, since the difference between two digit vectors is bounded by $2L_j$ in each position.

An integer represented with largest index $j$ has magnitude at least $n_j-\sum_{i<j}L_i n_i>n_j/2$, so each Fourier coefficient stabilizes as $N\to\infty$. Weak compactness of circle probability measures and uniqueness of Fourier coefficients yield a symmetric probability measure $\mu$ with coefficients $\widehat\mu(n)=\prod_j a_{j,k_j}$ for representable $n$, zero otherwise. For any nonzero represented $n$, the total digit degree $D=\sum_j |k_j|\ge1$ gives sign $(-1)^D$ and magnitude at most $B^D$. Thus 

$$
-B\le\widehat\mu(n)\le B^2\quad(n\ne0).
$$

 Moreover $\widehat\mu(n_j)\to -B$ and $\widehat\mu(n_j+n_{j+1})\to B^2$. These are the exact asymptotic extremes along integer frequencies.

The measure is nonatomic. For $T$ between consecutive lower bounds $n_j-\sum_{i<j}L_i n_i$ and $n_{j+1}-\sum_{i\le j}L_i n_i$, representable $|n|\le T$ number at most $\prod_{i\le j}(2L_i+1)$, hence have relative density tending to zero. Consequently the mean of $|\widehat\mu(n)|^2$ over symmetric integer intervals tends to zero. Wiener's atom test also follows directly by integrating $|N^{-1}\sum_{k=0}^{N-1}e^{ik(x-y)}|^2$ against $\mu(dx)\mu(dy)$: the integral tends to the sum of squared atom masses by dominated convergence, and is bounded by a constant times the mean of the squared coefficients. There are no atoms.

# A real-line lift with all moments

Choose a nonzero, even, nonnegative $C^\infty$ function $g$ compactly supported in $(-1/2,1/2)$ and set 

$$
F(x)=\int g(s)e^{isx}\,ds,\quad
 w(x)=\frac{|F(x)|^2}{\int g^2},\quad
 \Lambda(t)=\frac{\int g(s)g(s+t)\,ds}{\int g^2}.
$$

 Plancherel gives $(2\pi)^{-1}\int w(x)e^{itx}dx=\Lambda(t)$. The function $w$ is nonnegative, even and Schwartz, and $\Lambda\ge0$, $\Lambda(0)=1$, with $\Lambda(t)=0$ for $|t|\ge1$.

For real $t$ the uniformly convergent periodization 

$$
W_t(x)=\sum_{k\in\mathbb Z} w(x+2\pi k)e^{it(x+2\pi k)}
$$

 has Fourier coefficients $\Lambda(t-n)$ at integers $n$, by integrating over one period. Only finitely many are nonzero. Therefore $W_0\equiv1$. Lift the circle law to $\mathbb R$ by 

$$
\int H\,d\nu=\int_{[-\pi,\pi)}\sum_k
 w(x+2\pi k)H(x+2\pi k)\,d\mu(x)
$$

 for bounded measurable $H$. This is a probability law by the periodization identity; it is symmetric and nonatomic, and uniform Schwartz tails imply finiteness of every absolute polynomial moment. Its characteristic function is 

$$
\phi(t)=\int W_t\,d\mu=\sum_{n\in\mathbb Z}\Lambda(t-n)\widehat\mu(n).
$$

 Thus $\phi(n)=\widehat\mu(n)$ at integer $n$. Also 

$$
\sum_n \Lambda(t-n)=
 \frac{\langle g_{\rm per},g_{\rm per}(\cdot+t)\rangle_{L^2(\mathbb R/\mathbb Z)}}{\int g^2}\le1,
$$

 where $g_{\rm per}$ is the period-one extension obtained by summing integer translates. The equality follows by expanding the periodization and the inequality by Cauchy--Schwarz, since the translates have disjoint interiors and the squared norm equals $\int g^2$. For $|t|>1$, all contributing integers are nonzero, and the nonnegative weights sum to at most one. Hence $-B\le\phi(t)\le B^2$. Integer frequencies attain the exact asymptotic limits, proving sharpness with the asserted moment and nonatomic properties.

# Every feasible pair

For $L=-B\le0$ and $B^2\le A\le1$, put 

$$
b=\frac{A+B}{1+B},\qquad c=\frac{b-B}{1+b}.
$$

 Then $B\le b\le1$ and $c\ge0$. Use the above sharp-boundary law with parameter $b$ when $0<b<1$, the symmetric two-point law with characteristic function $\cos t$ when $b=1$, and a centered Gaussian when $b=0$. Mixing with the atom at zero of weight $c$ changes the extremes $(-b,b^2)$ to 

$$
c-(1-c)b=-B,\qquad c+(1-c)b^2=A.
$$

 All moments remain finite. For $0<L<1$ and $L\le A\le1$, mix an atom at zero of mass $L$ with a law having extrema $(0,(A-L)/(1-L))$, just constructed. For $L=A=1$ the atom at zero suffices. This proves the theorem.

In particular choosing any $0<B<1$ and $A=B^2<B$ answers the original question affirmatively. The ingredients of Riesz products, Poisson/Fejér smoothing and periodization are classical. The new conclusion is the full sharp region of possible asymptotic extremes. Gneiting [Gneiting, 2001](https://doi.org/10.1016/S0723-0869(01)80020-7) and Norvidas [Norvidas, 2017](https://doi.org/10.15388/NA.2017.3.9) address other questions about characteristic functions posed by Ushakov (coincidence sets and uniqueness); they are distinct from the present asymptotic question. No exhaustive priority claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the sharp inequality, Riesz-product construction and real-line lift, and inspected the original question and related work.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the source question, digit uniqueness, limiting Fourier coefficients, lift normalization, and boundary cases. No external or formal verification is claimed.
