## The question

For integer spin $n$, let $t^n_{ji}$ denote the matrix coefficients of the irreducible representation of $SU(2)$ in its orthonormal weight basis $v_i$, $-n\le i,j\le n$. Dooley and Gupta (Dooley and Gupta 1996, sec. 3) attribute to Roberts's 1982 thesis the following conjecture, published explicitly in 1996:

> $$A_n=n^{-1/8}\!\!\sup_{\substack{z\in\mathbb C^{2n+1}\\\sum_i|z_i|=1}}
>  \frac{\|\sum_i z_i t^n_{0i}\|_4}{\|\sum_i z_i t^n_{ni}\|_4}.$$ *"Then $A_n\to0$ as $n\to\infty$."* *[Original published formulation, 1996, p. 494](https://msp.org/pjm/1996/175-2/pjm-v175-n2-p09-p.pdf#page=5)*

::: theorem
**Theorem 1**. *The above conjecture holds for the entire complex coefficient supremum.*
:::

## Coherent states and spherical harmonics

Use normalized Haar and spherical area probability. By homogeneity take $v=\sum_m z_m v_m$ of norm one and put $d_n=2n+1$. On $S^2$ with $x=g^{-1}e_3$, define $$F_v(x)=\sqrt{d_n}\langle\pi_n(g)v,v_0\rangle,\qquad
 Q_v(x)=d_n|\langle\pi_n(g)v,v_n\rangle|^2.$$ The first descends because $v_0$ is fixed by the axial stabilizer; the second descends since $v_n$ is transformed by a phase. $F_v$ is a degree-$n$ spherical harmonic. Schur orthogonality gives $\|F_v\|_2=1$, $\int Q_v=1$. Their ratio is $\|F_v\|_4/\|Q_v\|_2^{1/2}$, and $\|Q_v\|_2\ge1$. Rotating $v$ rotates both functions, so estimates in the vertical direction hold about every axis.

Put $s=x_3$, $U=(1+s)/2$. The homogeneous polynomial representation of degree $2n$ gives highest-row coefficient squared $\binom{2n}{n+m}U^{n+m}(1-U)^{n-m}$ for weight $m$. Integrating longitude removes cross terms. Thus the latitude law under $Q_v$ is the mixture $$\sum_{m=-n}^n |z_m|^2\operatorname{Beta}(n+m+1,n-m+1).$$ Indeed $U$ is uniform under spherical area, and the beta normalizing multiplier is $d_n\binom{2n}{n+m}$. The conditional mean of $s$ is $m/(n+1)$ and variance at most $1/(2n+3)$. Fix $0<\delta<1/4$. For $|m|>(1-\delta)n$, Chebyshev gives probability $1-O_\delta(n^{-1})$ of $|s|>1-2\delta$. The area of these caps is $2\delta$, so $$\sum_{|m|>(1-\delta)n}|z_m|^2
 \le (1+o_\delta(1))\|Q_v\|_2\sqrt{2\delta}.$$ The bound is uniform in the rotated weight basis.

## Interior weights and tube concentration

Let $Y_{\ell,m}=F_{v_m}$ at degree $\ell$, with consistent phases. The normalized associated Legendre recurrence is $$sY_{\ell,m}=a_{\ell,m}Y_{\ell+1,m}
              +a_{\ell-1,m}Y_{\ell-1,m},\qquad
 a_{\ell,m}=\sqrt{\frac{(\ell+1)^2-m^2}{(2\ell+1)(2\ell+3)}} .$$ For $m/n\to b$ with $|b|<1$, the latitude law $\mu_{n,m}$ of $|Y_{n,m}|^2$ converges weakly to the law of $\sqrt{1-b^2}\cos\Theta$, $\Theta$ uniform on $[0,2\pi]$. Indeed the $k$th moment is obtained by expanding $k$ nearest-neighbor recurrence steps and retaining closed walks in degree. For fixed step count and displacement $j$, $a_{n+j,m}\to\sqrt{1-b^2}/2$. Odd moments vanish and moments of order $2k$ tend to $\binom{2k}{k}(\sqrt{1-b^2}/2)^{2k}$, those of the asserted arcsine law. Polynomial density on $[-1,1]$ gives convergence. For fixed $\delta>0$ and $r>0$ this implies $$\limsup_n\sup_{|m|\le(1-\delta)n}\mu_{n,m}([-r,r])
 \le\frac2\pi\arcsin\!\min\!\left(1,
                     \frac{r}{\sqrt{2\delta-\delta^2}}\right).$$ Otherwise take a violating subsequence and then a subsequence with $m/n$ converging inside $[-1+\delta,1-\delta]$; the limiting arcsine law gives the bound, since the band endpoints have zero mass.

Suppose $\|Q_{v_n}\|_2\le M$. Distinct weights are orthogonal on each equatorial band about an axis $e$, so the band mass of $|F_{v_n}|^2$ is the weighted sum of the appropriate latitude laws. Combining the extreme and interior weight bounds gives $$\begin{aligned}
 \limsup_{n\to\infty}\sup_e
 \int_{|x\cdot e|\le r}|F_{v_n}(x)|^2\,d\sigma(x)
 &\le M\sqrt{2\delta}\\
 &\quad+\frac2\pi\arcsin\!\min\left(1,
                   \frac{r}{\sqrt{2\delta-\delta^2}}\right).
\end{aligned}$$ Let $r\downarrow0$ and then $\delta\downarrow0$. Every geodesic tube of radius $\lambda_n^{-1/2}$, where $\lambda_n=\sqrt{n(n+1)}$, is contained in one of these equatorial bands of width tending to zero. Its mass therefore vanishes uniformly.

## Conclusion

Sogge's spectral-cluster bound is $\|F_v\|_4\le C\lambda_n^{1/8}$, and his Kakeya--Nikodym criterion (Sogge 2011, Corollary 1.2) makes vanishing maximal tube mass equivalent to $\lambda_n^{-1/8}\|F_{v_n}\|_4\to0$. For complex eigenfunctions apply it to real and imaginary parts, normalizing any part whose $L^2$ norm stays bounded below and using the ordinary spectral bound for a part whose norm tends to zero. If the conjecture failed, some sequence $v_n$ would have $n^{-1/8}\|F_{v_n}\|_4/\|Q_{v_n}\|_2^{1/2}\ge\epsilon>0$. The ordinary bound would force bounded $\|Q_{v_n}\|_2$, while $\|Q_{v_n}\|_2\ge1$ forces the normalized fourth norms to stay positive. The preceding tube argument contradicts this.

## Related Work

The 1982 thesis of Roberts is cited by (Dooley and Gupta 1996); its full text was not accessed. The exact 1996 formulation and partial Theorem 3.2 were checked. The larger Herz conjecture motivating this problem was solved by Dooley, Gupta and Ricci (Dooley, Gupta, and Ricci 2000) by a different route; it is not claimed here. The full 2000 paper was not accessible. The input from Sogge is expressly credited. Later literature and recent AI-assisted collections yielded no matching answer to the exact ratio conjecture; no absolute firstness is asserted.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including weight conventions, beta mixtures, Legendre recurrence, uniform tube bounds and Sogge's criterion. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-dg .csl-entry}
Dooley, Anthony H., and Sanjiv K. Gupta. 1996. "[On norms of trigonometric polynomials on SU(2)]{.nocase}." *Pacific Journal of Mathematics* 175: 491--505. <https://doi.org/10.2140/PJM.1996.175.491>.
:::

::: {#ref-dgr .csl-entry}
Dooley, Anthony H., Sanjiv K. Gupta, and Fulvio Ricci. 2000. "[Asymmetry of Convolution Norms on Lie Groups]{.nocase}." *Journal of Functional Analysis* 174: 399--416. <https://doi.org/10.1006/jfan.2000.3573>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-sogge .csl-entry}
Sogge, Christopher D. 2011. "[Kakeya--Nikodym averages and Lp-norms of eigenfunctions]{.nocase}." *Tohoku Mathematical Journal* 63: 519--38. <https://doi.org/10.2748/tmj/1325886279>.
:::
:::
