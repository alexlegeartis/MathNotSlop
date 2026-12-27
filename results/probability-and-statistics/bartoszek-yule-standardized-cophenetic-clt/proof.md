::: slopquestion
Does the standardized sum in Remark 3.12, Eq. (17), converge to a distribution of mean zero and variance one half? Does its conditional variance concentrate?
:::

# Exact moments and decomposition

Take the rate-one Yule tree stopped at $n$ tips, as in [@bart]. At stage $i$, let the $i$ ancestral blocks have sizes $N_{i,a}$ in the final tree, and set $$A_i=\sum_{a=1}^i\binom{N_{i,a}}2,\qquad
 V_i=\frac{A_i}{i\binom n2}.$$ The waiting times scaled by their rates give independent $Z_i\sim\mathrm{Exp}(1)$, independent also of topology. Write $m_i=\mathbb EV_i$, $s_i^2=\operatorname{Var}V_i$, $r_i=m_i/s_i$, and $W_i=(V_i-m_i)/s_i$. All sums below run from $i=2$ to $n-2$ unless stated otherwise. The source's standardized statistic is $$S_n=\frac1n\sum_i\frac{V_iZ_i-m_i}{s_i}.$$ The exact moment formulas in [@bart v3, Theorems 6.5--6.7] give $$\begin{gathered}
 m_i=\frac{2(n-i)}{(n-1)i(i+1)},\qquad
 s_i^2=\frac{4(n+1)(n-i)(n-i-1)(i-1)}
 {n(n-1)^2i^2(i+1)^2(i+2)(i+3)},\\
 r_i^2=\frac n{n+1}\frac{n-i}{n-i-1}
       \frac{(i+2)(i+3)}{i-1}.
\end{gathered}$$ Thus $r_i^2\le Cn$, and $r_i^2/n\to x$ uniformly when $i/n\to x$ in compact subintervals of $(0,1)$. In particular $D_n=n^{-2}\sum_i r_i^2\to1/2$.

For $i<j$ the standardized covariance is $$K_n(i,j)=\left[
 \frac{(i-1)(i+2)(i+3)(n-j)(n-j-1)}
 {(j-1)(j+2)(j+3)(n-i)(n-i-1)}
 \right]^{1/2}.$$ The diagonal equals one and all covariances lie in $[0,1]$. On the compact interior the limiting symmetric kernel for $0<x\le y<1$ is $$K(x,y)=(x/y)^{3/2}\frac{1-y}{1-x}.$$ Decompose $S_n=T_n+B_n+R_n$, where $$T_n=\frac1n\sum_i r_i(Z_i-1),\qquad
 B_n=\frac1n\sum_i W_i,\qquad
 R_n=\frac1n\sum_i W_i(Z_i-1).$$ The first two terms are independent, and all three are uncorrelated. The remainder has $\mathbb ER_n^2=(n-3)/n^2$. The independent-array Lyapunov theorem gives $T_n\Rightarrow N(0,1/2)$ from the bounded $r_i^2/n$ and finite fourth moments of the exponential variables. It remains to identify the topology limit $B_n$.

# A backward topology martingale

With uniform final leaf labels, the ranked Yule topology is equivalently generated backwards by merging a uniformly chosen unordered pair of current clusters. To verify this, orient each forward branch. The $(n-1)!$ sequences of forward leaf choices and $n!$ label assignments are equiprobable. Each nonplane ranked labeled tree has $2^{n-1}$ orientations, and the backwards merger process assigns probability $\prod_{j=2}^n\binom j2^{-1}$ to each such tree, the same constant.

At stage $j$ the ordered descendant sizes form a uniform positive composition of $n$ into $j$ parts: the subsequent forward split choices evolve their counts as a Pólya urn with $j$ initial ones. For a uniformly chosen block $U$ the exact tail is $$\mathbb P(U\ge k)=\frac{\binom{n-k}{j-1}}{\binom{n-1}{j-1}}
 \le\left(\frac{n-j}{n-1}\right)^{k-1}.$$ In particular $\mathbb E U^p\le C_p(n/j)^p$ for each fixed $p\ge1$. If $j\ge n/2$, the same geometric bound gives $\mathbb E[U^p\mathbf1_{U\ge2}]\le C_p(n-j)/n$.

Let $\mathcal F_j$ reveal mergers down to $j$ clusters and $\Delta_j=A_{j-1}-A_j$ be the merger increment, the product of the two merging block sizes. Write $M_p=\sum_aN_{j,a}^p$. Uniform pair selection gives $$\mathbb E[\Delta_j\mid\mathcal F_j]=\frac{n^2-M_2}{j(j-1)},
 \qquad \mathbb E[\Delta_j^2\mid\mathcal F_j]
       =\frac{M_2^2-M_4}{j(j-1)},$$ where $M_2=n+2A_j$. Set $\xi_j=\Delta_j-\mathbb E[\Delta_j\mid\mathcal F_j]$ and $X_i=A_i-\mathbb EA_i$. In backward chronological order the $\xi_j$ are martingale differences and $$X_{j-1}=\alpha_jX_j+\xi_j,\qquad
 \alpha_j=1-\frac2{j(j-1)},\quad
 X_i=\sum_{j>i}p_{ij}\xi_j,$$ where $p_{ij}=\prod_{l=i+1}^{j-1}\alpha_l\in[0,1]$. Let $t_i^2=\operatorname{Var}A_i$, so $W_i=X_i/t_i$. The exact variance above yields $$t_i^2=\frac{n(n+1)(n-i)(n-i-1)(i-1)}
 {(i+1)^2(i+2)(i+3)}.$$ The affine recursion also recovers the covariance formula.

For every fixed $\epsilon>0$, uniformly over $j\ge\epsilon n$ with $x=j/n$, the moment formulas give $\mathbb EM_2/n\to(2-x)/x$ and $\operatorname{Var}(M_2/n)=O_\epsilon(1/n)$. Hence its square converges to the square of this limit in $L^1$, and $\mathbb E M_4/n^2=O_\epsilon(1/n)$ by the size moment estimate. Substituting into the conditional moments shows $$\sup_{j\ge\epsilon n}\mathbb E\left|
 \mathbb E[\xi_j^2\mid\mathcal F_j]-\frac{(1-x)(3-x)}{x^4}
 \right|\longrightarrow0.$$ Also $\mathbb E\xi_j^4\le C_\epsilon$ there, by conditional Jensen and the eighth moment of a uniformly chosen block.

# The Gaussian limit

For a bounded deterministic weight array $w_{n,i}$ converging uniformly on compact interiors to a bounded continuous $w(i/n)$, define $B_n(w)=n^{-1}\sum_iw_{n,i}W_i$. Then $$B_n(w)\Rightarrow N(0,J(w)),\qquad
 J(w)=\int_0^1\!\int_0^1 w(x)w(y)K(x,y)\,dx\,dy.$$ Indeed, first restrict $i$ to $I_n=\{\epsilon n\le i\le(1-\epsilon)n\}$. The omitted $L^2$ norm is at most $(2\epsilon+O(1/n))\sup|w_{n,i}|$. On this interior $t_i\ge c_\epsilon\sqrt n$, so the truncated sum is $\sum_j c_{n,j}\xi_j$ with $$c_{n,j}=\sum_{\substack{i\in I_n\\i<j}}\frac{w_{n,i}p_{ij}}{nt_i},
 \qquad \max_j|c_{n,j}|=O_\epsilon(n^{-1/2}),\quad
 \sum_jc_{n,j}^2=O_\epsilon(1).$$ Its variance tends to the corresponding truncated kernel integral by Riemann sums. The predictable bracket differs from that variance by $o_{L^1}(1)$ by the uniform conditional variance calculation, and the sum of fourth moments of the increments is $O_\epsilon(1/n)$. The martingale triangular-array CLT [@hh] applies (Chebyshev if the limiting variance is zero). Finally let $\epsilon\downarrow0$, using the omitted $L^2$ bound and bounded covariance kernel. The variance itself converges to $J(w)$ by Riemann sums.

For $w=1$, expansion of $(1-x)^{-1}$ in a nonnegative geometric series and integration give $$J(1)=2\sum_{k\ge0}\frac1{(k+5/2)(k+2)(k+3)}
     =\frac{34}3-16\log2 .$$ The last equality follows by partial fractions and harmonic sums. Therefore independence of $T_n,B_n$ and the negligible $R_n$ give $$\boxed{S_n\Rightarrow N(0,71/6-16\log2).}$$ The variance of $S_n$ converges to the same constant, strictly exceeding $1/2$ by positivity of the integral $J(1)$.

# Conditional variance

Conditioning on topology, the variance is $$C_n=\frac1{n^2}\sum_i(r_i+W_i)^2
    =D_n+\frac2{n^2}\sum_i r_iW_i+\frac1{n^2}\sum_iW_i^2.$$ The middle term is $O_{L^2}(n^{-1/2})$ by the triangle inequality. To bound the last term, the size moment bounds imply $\mathbb E\xi_j^4\le C(n/j)^8$ in general, and $\mathbb E\xi_j^4\le C(n-j)/n$ for $j\ge n/2$. For the latter, $\Delta_j-1$ vanishes unless at least one merging size exceeds one, and $(\Delta_j-1)^4\le U^8\mathbf1_{U\ge2}+V^8\mathbf1_{V\ge2}$; then use conditional Jensen. The fourth-moment martingale inequality gives $$\mathbb E X_i^4\le C\left(\sum_{j>i}(\mathbb E\xi_j^4)^{1/2}\right)^2 .$$ The exact $t_i^2$ then gives $\mathbb EW_i^4\le C$ for $i\le n/2$, and $\mathbb EW_i^4\le Cn/(n-i)$ for $i>n/2$. Summing their square roots shows the last correction in $C_n$ is $O_{L^2}(1/n)$. Hence $C_n\to1/2$ in $L^2$ and $\operatorname{Var}(C_n)=O(1/n)$.

This verifies the proposed concentration of conditional variance, but the random conditional mean $B_n$ remains of order one with its own nondegenerate Gaussian fluctuation. Branch lengths and topology together determine the marginal limit. We do not address the separate unstandardized cophenetic index limit.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the backward-merger martingale, conditional bracket concentration and limiting variance evaluation. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source statistic and exact moments, Yule merger representation, martingale CLT, integral evaluations and conditional variance.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
