> For the number $d_k(n)$ of $k$-divisors defined digitwise in base $k+1$, prove that $\sum_{n\le x}d_k(n)=c_kx\log x+(2\gamma_k-c_k)x+o(x^{1/2+\varepsilon})$ for every $\varepsilon>0$, with $c_k\to1$ and $\gamma_k\to\gamma$.
>
> [Original question](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/INTEGERS/papers/h33/h33.pdf#page=33)

# The convolution

Write $B=k+1\ge2$ and let $f_B(e)=d_k(p^e)$. If $e=\sum_j e_jB^j$ with $0\le e_j<B$, the permitted divisor exponents have digits independently in $[0,e_j]$. Hence $$f_B(e)=\prod_j(e_j+1)\le e+1,\qquad
 f_B(e)=e+1\quad(0\le e<B).$$ The count is multiplicative. Define $$D_B(z)=\sum_{e\ge0}f_B(e)z^e,\qquad Q_B(z)=(1-z)^2D_B(z).$$ Both power series converge absolutely on $|z|<1$. The constant coefficient of $Q_B$ is one, its coefficients of degrees $1,\ldots,B-1$ vanish, and all its remaining coefficients have absolute values at most $4(e+1)$ at degree $e$, by taking second differences of $f_B$. For $0<z<1$, $0<Q_B(z)\le1$.

Let $h_B$ be multiplicative, with $h_B(p^e)=[z^e]Q_B(z)$ and $h_B(1)=1$. Local generating functions give the exact Dirichlet convolution $d_k=\tau*h_B$, where $\tau$ is the usual divisor count. The series $$H_B(s)=\sum_{m\ge1}h_B(m)m^{-s}=\prod_p Q_B(p^{-s})$$ converges absolutely for $\Re s>1/B$: the local nonconstant absolute sum at $\sigma>1/B$ is $O_{B,\sigma}(p^{-B\sigma})$. Moreover, for every $\sigma>1/2$, $$\sup_{B\ge2}\sum_{m\ge1}|h_B(m)|m^{-\sigma}<\infty,$$ by using the same universal coefficient majorant beginning at degree two. Reducing $\sigma$ slightly also bounds termwise differentiated series on compact sub-halfplanes. The positive factors and their summable deviations from one give $H_B(1)>0$.

# The mean value

The classical estimate $T(y)=\sum_{n\le y}\tau(n)=y\log y+(2\gamma-1)y+O(\sqrt y)$, inserted into the convolution, gives $$\sum_{n\le x}d_k(n)=
 x(\log x+2\gamma-1)\sum_{m\le x}\frac{h_B(m)}m
 -x\sum_{m\le x}\frac{h_B(m)\log m}m
 +O\!\left(\sqrt x\sum_{m\le x}\frac{|h_B(m)|}{\sqrt m}\right).$$ Choose $1/2<\sigma<\min(1,1/2+\varepsilon)$. The error is $O_\sigma(x^\sigma)$ uniformly in $B$. In extending the main sums to infinity, their combined tail has absolute value at most $$x\sum_{m>x}\frac{|h_B(m)|}{m}
 \left|\log(x/m)+2\gamma-1\right|
 \ll_\sigma x^\sigma\sum_{m>x}|h_B(m)|m^{-\sigma},$$ because $t^{-(1-\sigma)}(1+\log t)$ is bounded for $t\ge1$. Consequently $$\sum_{n\le x}d_k(n)
 =c_kx\log x+(2\gamma_k-c_k)x+O_\sigma(x^\sigma),
 \quad
 c_k=H_B(1),\quad
 \gamma_k=\gamma H_B(1)+\tfrac12H_B'(1).$$ This proves the requested little-$o$ remainder, uniformly in $k$. More generally any classical divisor estimate with error $O_\delta(y^{\theta+\delta})$ for every $\delta>0$ transfers to $O_{k,\varepsilon}(x^{\max(\theta,1/B)+\varepsilon})$ by choosing a convergence exponent above both $\theta$ and $1/B$ and allowing a slightly smaller error tolerance. For fixed $m>1$, $h_B(m)=0$ once $B$ exceeds its largest prime exponent. The universal coefficient majorant and dominated convergence at $s=1$, also after differentiation, give $c_k\to1$ and $\gamma_k\to\gamma$.

# Rates for the limiting constants

In fact, $$1-c_k\sim\frac B2\,2^{-B},
 \qquad
 \gamma_k-\gamma\sim\frac{B^2\log2}{4}\,2^{-B}
 \quad(B=k+1\to\infty).$$ The digit recursion is $D_B(z)=S_B(z)D_B(z^B)$, where $$S_B(z)=\sum_{d=0}^{B-1}(d+1)z^d
 =\frac{1-(B+1)z^B+Bz^{B+1}}{(1-z)^2}.$$ For $0<z\le1/2$, the bound $f_B(e)\le e+1$ gives $D_B(w)=1+2w+O(w^2)$ and derivative $2+O(w)$ at $w=z^B$, uniformly in $B$. Multiplying the recursion yields $$Q_B(z)=1-\{B(1-z)-1\}z^B+E_B(z),\qquad
 |E_B(z)|\ll Bz^{2B},\quad |zE_B'(z)|\ll B^2z^{2B}.$$ At $z=1/2$ the loss is $(B/2-1)2^{-B}+O(B4^{-B})$. Summing the losses over $p\ge3$ contributes $O(B3^{-B})$, by comparison with the corresponding integer sum. The factors lie in $(0,1]$, so the product differs from one to first order by their summed losses; this proves the first asymptotic.

The derivative of the factor with respect to $s$ at $s=1$, with $z=1/p$, is $$-(\log p)zQ_B'(z)
 =(\log p)B[(B-1)-(B+1)z]z^B
 +O(B^2(\log p)z^{2B}).$$ Its $p=2$ term is $(\log2)B(B-3)2^{-B}/2+O(B^24^{-B})$; the remaining terms total $O(B^23^{-B})$. Since all factors are $1+O(B2^{-B})$ uniformly for large $B$, logarithmic differentiation gives $H_B'(1)\sim (\log2)B^22^{-B}/2$. Substituting into $\gamma_k-\gamma=\gamma(c_k-1)+H_B'(1)/2$ proves the second asymptotic.

For $B=2$, the digit product telescopes: $$Q_2(z)=\prod_{j\ge0}
 \frac{(1-z^{2^j})^2(1+2z^{2^j})}{(1-z^{2^{j+1}})^2}
 =\prod_{j\ge0}\left(1-\frac{z^{2^{j+1}}}{(1+z^{2^j})^2}\right).$$ This recovers the binary Euler product of Cohen and Hagis. The general-base coefficients and limits resolve the stated question; no claim is made of a new bound for the ordinary divisor problem.

# Related Work

Litsyn and Shevelev (Litsyn and Shevelev 2007), Section 12, state the mean-value conjecture and credit Cohen and Hagis (Cohen and Hagis 1993), Theorem 17, for the binary case. We use the classical Dirichlet divisor estimate; the contribution is the general-base formula, uniform remainder, and quantitative rates of convergence. Recursive $k$-ary divisors are a different notion. Searches of later literature and public problem archives did not locate the same general-base result; this is not an absolute priority claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the argument and checked the primary question and literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot reviewer checked the source, convolution, uniform estimates, combined tails, and coefficient rates.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-cohen1993 .csl-entry}
Cohen, Graeme L., and Peter Hagis Jr. 1993. "Arithmetic Functions Associated with Infinitary Divisors of an Integer." *International Journal of Mathematics and Mathematical Sciences* 16 (2): 373--84. <https://doi.org/10.1155/S0161171293000456>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-litsyn2007 .csl-entry}
Litsyn, Simon, and Vladimir Shevelev. 2007. "On Factorization of Integers with Restrictions on the Exponents." *Integers* 7: A33. <https://doi.org/10.5281/zenodo.8288749>.
:::
:::
