# The question

In Remark (d) following Corollary 1.3 of (Lubinsky 2006), in the author’s 2005 manuscript, Lubinsky proposes the estimate $$E_n(f)_W\le\eta_n\|f'W\|_p+
 \|fW\|_{L^p(\{|x|\ge\xi_n\})},$$ where $E_n(f)_W=\inf_{\deg P\le n}\|(f-P)W\|_p$, the polynomial space is dense, $\eta_n\to0$ and $\xi_n\to\infty$. We disprove it for $p=2$.



**Theorem 1**. *There is a smooth strictly positive even weight $W\le e^{-x^2}$, equal to $e^{-x^2}$ on $[-1,1]$, with polynomials dense in $L^2(W^2dx)$, such that for every integer $d\ge0$ and every $R>0$, $$\sup_{f\in C_c^\infty(\mathbb R),\, f'\ne0}
 \frac{E_d(f)_W-\|fW\|_{L^2(\{|x|\ge R\})}}{\|f'W\|_2}=\infty.$$*



# Construction

Start with the Gaussian weight. At stage $j\ge1$, choose a finite sequence of $m+1$ disjoint compact transition intervals to the right of $j,1$ and all previously used support, where $m=\lfloor j/2\rfloor+1$. The intervals separate $m$ positive-length intervening blocks. Construct smooth nonnegative functions $\chi_0,\ldots,\chi_m$ on the positive axis, with $\chi_0=1$ from zero up to the first transition and zero after it, and $\chi_i=1$ on intervening block $i$ and zero outside that block and its two adjacent transition intervals. Each derivative is supported strictly in one or two transition interiors. Reflect evenly, so all functions are smooth and compactly supported.

Multiply the current weight by a smooth factor equal to $\epsilon$ on every transition core containing the derivatives and equal to $1$ on the intervening blocks and outside a disjoint union of slightly larger intervals. Choose the factor so that as $\epsilon\downarrow0$ the limiting weight vanishes on any overlap of adjacent $\chi_i$ supports (use a core containing the entire smooth transition). In particular, the supports of $\chi_1,\ldots,\chi_m$ where the limiting weight is nonzero are ordered and disjoint, and each contains an interval of positive weight. Denote the resulting weight at this stage by $W_\epsilon$.

Choose $c_1,\ldots,c_m$ so that the even smooth function $f_j=\chi_0+\sum_{i=1}^m c_i\chi_i$ satisfies $$\int_0^\infty x^{2k}f_j(x)W_\epsilon(x)^2\,dx=0,
 \qquad 0\le k<m.$$ The matrix of this system has entries $\int_0^\infty x^{2k}\chi_i W_\epsilon^2\,dx$. At $\epsilon=0$ its determinant is positive: expand the determinant by multilinearity as an integral over the ordered supports; the integrand is the Vandermonde $\prod_{i<l}(x_l^2-x_i^2)>0$ times the nonnegative product weights. Thus its inverse is bounded for sufficiently small $\epsilon>0$. The right-hand side is bounded, so the coefficients and $\|f_jW_\epsilon\|_2$ have a finite uniform upper bound $C_j$ for such $\epsilon$.

By construction $f_j=1$ on $[-1,1]$ and $f_j'$ is supported where $W_\epsilon=\epsilon e^{-x^2}$, so $\|f_j'W_\epsilon\|_2=O_j(\epsilon)$. Choose $\epsilon_j>0$ small enough that this norm is at most $b_1/(2jC_j)$, where $b_r=\int_{-r}^r e^{-2x^2}dx$. Freeze this stage. The next stage is strictly outside the support of this $f_j$, so the constraints and all these norms remain unchanged.

The resulting weight is positive smooth, equal to the Gaussian off the locally finite collection of valleys, and dominated by it. Orthogonality to all polynomials of degree at most $j$ follows from the even moment constraints and symmetry.

# Failure of the estimate and polynomial density

For $j\ge d$, orthogonality gives $E_d(f_j)_W=\|f_jW\|_2$. Writing $r=\min(1,R)$, one has $$E_d(f_j)_W-\|f_jW\|_{|x|\ge R,2}
 \ge \frac{b_r}{2C_j}.$$ Divide by the selected derivative bound; the ratio is at least $j b_r/b_1\to\infty$.

For density, suppose $g\in L^2(W^2dx)$ is orthogonal to every monomial. The finite complex measure $gW^2dx$ has all exponential moments by Cauchy–Schwarz and $W\le e^{-x^2}$. Its Fourier transform extends to an entire function all of whose derivatives at zero vanish. Hence it vanishes identically, and uniqueness implies $g=0$. This proves density.

# A sufficient extra condition

For comparison, let $1\le p\le\infty$ and assume polynomial density in the relevant weighted space and a bounded anchored Hardy inequality $\|(f-f(0))W\|_p\le C\|f'W\|_p$. Then the modified estimate does hold. Normalize $\|f'W\|_p\le1$. If the tail norm beyond $R$ exceeds $C$, the constant polynomial $f(0)$ suffices. Otherwise $|f(0)|$ is bounded uniformly for this fixed $R$, by restricting $f(0)W=fW-(f-f(0))W$ to the tail. Choose a compactly supported smooth cutoff $\chi$ equal to one on $[-R,R]$ and between zero and one. The family $\chi f$ is precompact in weighted $L^p$: on its fixed compact support the weight is bounded above and below, the functions have bounded values at zero and bounded local derivative; use equicontinuity for $p>1$ and $L^1$ compactness for bounded variation when $p=1$. Density and a finite net imply the uniform approximation error of $\chi f$ tends to zero. Since $\|(1-\chi)fW\|_p$ is bounded by the tail norm, a diagonal choice of $R=\xi_n\to\infty$ proves the desired form. No necessity claim is made for this extra condition.

# AI Usage

OpenAI Dot located the question and designed the separated-valley moment construction, density argument and sufficient Hardy condition.

# AI Reviewers

An independent OpenAI Dot review checked the original conjecture, ordered determinant, frozen support, quantitative tail gap and polynomial density. No formal proof assistant was used.





Lubinsky, Doron S. 2006. “Which Weights on $\mathbb R$ Admit Jackson Theorems?” *Israel Journal of Mathematics* 155: 253–80. <https://doi.org/10.1007/BF02773956>.




