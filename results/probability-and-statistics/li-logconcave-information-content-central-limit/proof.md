# The conjectures

For a density $f$ and $X\sim f$, write $I=-\log f(X)$, $V=\mathop{\mathrm{Var}}(I)$, and $I^\circ=(I-\mathbb EI)/\sqrt V$. Li’s Conjecture 8 (Li 2023, 75–76) predicts a bound $d_{\mathrm{K}}(I^\circ,Z)\le C(\beta)/\sqrt n$ in dimension $n$ for log-concave $f$ with $V=\beta n>0$, where $Z$ is standard normal and $d_{\mathrm{K}}$ is Kolmogorov distance. Conjecture 9 asks about the finite-dimensional marginals of a *single* log-concave probability law on $\mathbb R^{\mathbb N}$.

> *Li (2023), Conjecture 9, in equivalent notation.* If every initial marginal has a density and $V_n/n\to\beta>0$, must $I_n^\circ$ converge in law to $Z$?



**Theorem 1**. *For every $0<\beta<1$, both conjectures fail. In Conjecture 8 one may require $V=\beta n$ exactly and keep $d_{\mathrm{K}}(I^\circ,Z)$ bounded away from zero. In Conjecture 9 there is a log-concave process with $V_n/n\to\beta$ whose standardized information has a nonnormal subsequential limit.*



# A block with a truncated normal limit

Let $T$ be the sum of $m$ independent rate-one exponentials, $Z_m=(T-m)/\sqrt m$, and $A_m(a)=\{Z_m\le a\}$. Conditioning on $A_m(a)$ gives a log-concave density proportional to $e^{-\sum x_i}$ on a simplex: its information is $T$ plus a constant. The central limit theorem and $\mathbb EZ_m^4=3+6/m$ show, for any $a_m\to a\in\mathbb R$, that $Z_m$ conditioned on $A_m(a_m)$ converges in law and in its first two moments to $Y_a$, a standard normal conditioned to be at most $a$. Indeed, the conditioning probabilities converge to $\Phi(a)>0$, and bounded fourth moments give uniform integrability of the squares.

Set $b(a)=\mathop{\mathrm{Var}}(Y_a)$. This is continuous, tends to $1$ as $a\to\infty$ and to $0$ as $a\to-\infty$. For the last limit, the density of $s(-s-Y_{-s})$ is proportional to $\exp(-w-w^2/(2s^2))$ on $w\ge0$. Its second moment stays bounded as $s\to\infty$. With $\lambda=\phi(a)/\Phi(a)$, integration by parts gives $b(a)=1-\lambda(a+\lambda)<1$, since $\mathbb EY_a=-\lambda<a$.

For prescribed $\beta$, bracket it strictly by $b(a_-),b(a_+)$ with fixed $a_-<a_+$. Continuity of the finite conditional variance in the cutoff and convergence at the endpoints give $a_m\in[a_-,a_+]$ with $\mathop{\mathrm{Var}}(T\mid A_m(a_m))=\beta m$ for every sufficiently large $m$. Under this law $Z_m\le a_+$, and $|\mathbb E[Z_m\mid A_m(a_m)]|\le 1/\mathbb P(A_m(a_-))$ by $\mathbb E|Z_m|\le1$. Thus $I^\circ$ is bounded above by a finite number independent of $m$, unlike $Z$. This proves the first assertion.

# Information in a partially observed block

Now fix $a$. Put $b=b(a)$ and $d=1-b$. Given $A_m=A_m(a)$, write $V_{m,j}$ for the information variance of the first $j$ coordinates and $S_j$ for their sum.



**Lemma 1**. *There exist $\epsilon_m\to0$ and $C<\infty$ such that, for $1\le j\le m$, $$\big|V_{m,j}-h_m(j)\big|\le\epsilon_m j+C\sqrt j+C,
 \qquad h_m(j)=j-dj^2/m.$$*





*Proof.* Before conditioning, $S_j$ and $T-S_j$ are independent gammas. The change of variables to $(T,S_j/T)$ makes the ratio independent of $T$, with the $\mathrm{Beta}(j,m-j)$ law. Conditioning on $T$ lying below the cutoff does not change this fact. Writing $\mathbb E_A,\mathop{\mathrm{Var}}_A$ for conditional moments gives $$\mathop{\mathrm{Var}}_A(S_j)=\frac{j(m-j)}{m^2(m+1)}\,\mathbb E_A T^2+
             \frac{j^2}{m^2}\,\mathop{\mathrm{Var}}_A T;$$ for $j=m$ the same identity holds directly. Since $\mathbb E_A T^2/[m(m+1)]\to1$ and $\mathop{\mathrm{Var}}_A(T)/m\to b$, the error from $h_m(j)$ is at most $\epsilon_m j$, uniformly in $j$.

The conditional marginal density equals the original marginal density times $W_j/\mathbb P(A_m)$, where $W_j$ is the unconditioned probability of $A_m$ given the first $j$ coordinates. Hence the marginal information is $S_j+D_j+\mathrm{const}$, $D_j=-\log W_j$. For $s\ge0$, $$\mathbb P_A(D_j>s)=\mathbb E[W_j\,{\mathbf{1}}_{W_j< e^{-s}}]/\mathbb P(A_m)
       \le e^{-s}/\mathbb P(A_m).$$ Thus $\mathbb E_A D_j^2$ is uniformly bounded because $\mathbb P(A_m)\to\Phi(a)>0$. The variance formula and Cauchy–Schwarz give the claimed error. ◻



# One process at prescribed rate

Fix $a$ so large that $2d<1-\beta$. Within a block of $m$ active coordinates put the $j$th at position $k_m(j)=\lfloor h_m(j)/\beta\rfloor$, with $k_m(0)=0$. These positions increase strictly and have bounded gaps: every increment of $h_m$ lies between $1-2d$ and $1$. Put independent uniform $[0,1]$ coordinates in all unoccupied positions. They contribute zero information. For a prefix of length $\ell\le K_m=k_m(m)$ with $j$ active coordinates, we have $j\le\ell$ and $|\beta\ell-h_m(j)|=O_\beta(1)$.

Concatenate independent blocks of sizes $m_r=2^{2^r}$, and write $L_r=\sum_{i\le r}K_{m_i}$. Then $L_{r-1}=o(m_r)$. All finite-coordinate projections have log-concave densities by products and marginalization. The process law itself is log-concave: embed its log-concave prefix laws in the product space with zero tails and take their weak limit (log-concavity is preserved). Equivalently a probability law on this countable product is log-concave precisely when its finite projections are.

At block endpoints the independent variances add. Each full block contributes $\beta K_m+o(m)$, whence $V_{L_r}=\beta L_r+o(L_r)$. For an intermediate prefix $n=L_{r-1}+\ell$ the absolute error from $\beta n$ is bounded by $$o(L_{r-1})+\epsilon_{m_r}j+C\sqrt j+C .$$ Dividing by $n$ gives $o(1)$ uniformly: $\sqrt j/(L+j)\le1/(2\sqrt L)$. Thus $V_n/n\to\beta$ through *all* prefixes. At the ends of the blocks the centered earlier information has variance $O(L_{r-1})=o(m_r)$. The final block, by contrast, has information $T+\mathrm{const}$ with variance asymptotic to $bm_r$. Slutsky’s theorem gives the non-Gaussian limit $(Y_a-\mathbb EY_a)/\sqrt b$ along these endpoints.

# Related Work

Fradelizi, Madiman and Wang (Fradelizi, Madiman, and Wang 2016) proved the sharp varentropy bound $V\le n$ and concentration bounds. Neither implies Gaussian fluctuations. Li gave positive results for specific log-concave densities and noted a fixed-variance obstruction (Li 2023); our constructions retain a positive variance per dimension. The process is not asserted stationary, and the [companion note](https://mathnotslop.github.io/notes/li-varentropy-equality-gamma-contraction/) proves convergence at the endpoint $\beta=1$.

# AI Usage

OpenAI Dot constructed the truncated exponential example and the variance-adjusted process, proved the uniform prefix estimate, and compared the statements with their source.

# AI Reviewers

A second OpenAI Dot agent independently checked the original quantifiers, the conditional gamma moments, the prefix likelihood bound, and the variance and limiting distribution of the single infinite process. No human or proof-assistant verification is claimed.





Fradelizi, Matthieu, Mokshay Madiman, and Liyao Wang. 2016. “Optimal Concentration of Information Content for Log-Concave Densities.” In *High Dimensional Probability VII*. Springer. <https://doi.org/10.1007/978-3-319-40519-3_3>.





Li, Dongbin. 2023. “A Study of Information Content in Linear and Metric Spaces.” PhD thesis, University of Delaware. <https://udspace.udel.edu/handle/19716/32747>.




