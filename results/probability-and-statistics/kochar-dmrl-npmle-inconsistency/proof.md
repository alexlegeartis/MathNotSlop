## The question

Kochar, Mukerjee and Samaniego (Kochar, Mukerjee, and Samaniego 2000, sec. 6) consider the decreasing mean residual life (DMRL) function of a lifetime law. Their NPMLE fixes its initial value to the empirical mean and allows a terminal atom at the largest observation. The density at an observation is evaluated using the larger available one-sided derivative of the mean residual life (MRL). Section 7 states:

> *"We conjecture that the NPMLE also is asymptotically root-$n$ equivalent in probability to the empirical."* *[Original question, 2000, p. 919](https://web.pdx.edu/~kochar/Papers/d_papers/AS_2000.pdf#page=16)*

They also ask for an effective computational scheme. We use their explicit pointwise likelihood convention, not arbitrary density representatives. Their projection estimator is a different estimator.

::: theorem
**Theorem 1**. *Let $X_i$ be iid with survival $S_0(x)=(1-x)^2$ on $[0,1]$, true MRL $m(x)=(1-x)/3$, and $I=[1/4,3/4]$. For the likelihood of Section 6 of (Kochar, Mukerjee, and Samaniego 2000), there is $\epsilon_0>0$ such that with probability tending to one no candidate with likelihood gap $o(n)$ in log scale from the supremum has $\|M-m\|_{L^\infty(I)}\le\epsilon_0$. More precisely this holds for any deterministic $o(n)$ tolerance, and consequently for random $o_P(n)$ gaps. In particular any NPMLE, if attained, is not root-$n$ equivalent to the empirical MRL.*
:::

## A local likelihood gain

Write $T=\max_i X_i$, and $M$ for a positive, nonincreasing, $1$-Lipschitz candidate MRL on $[0,T)$, with $M(0)=\bar X$ and $M(T)=0$. Equation (6.2) of (Kochar, Mukerjee, and Samaniego 2000) gives $$S_M(x)=\frac{M(0)}{M(x)}
          \exp\!\left(-\int_0^x\frac{du}{M(u)}\right),\qquad
 f_M(x)=\frac{S_M(x)}{M(x)}(1+M'(x)).$$ Using their derivative convention $f_M\le S_M/M$ at observations. At $T$ the contribution is the terminal mass $S_M(T-)$. Positive finite-likelihood candidates exist: prescribe node values $M(x_i)=\bar X(1-x_i/T)$ and on each inter-observation interval use the largest nonincreasing $1$-Lipschitz interpolant, flat then slope $-1$. It has a positive flat part at every nonterminal observation and positive terminal mass.

Fix $a=1/4,b=3/4$, put $\psi(x)=(x-a)(b-x)$ and $m_\delta(x)=m(x)-\psi(x)/10$. Its derivative is strictly between $-1$ and zero, and $m_\delta(x)>(1-x)/4$ on $I$. For a candidate $M$ uniformly close to $m$ on $I$, let $$g(x)=m_\delta(x)+\frac{b-x}{b-a}(M(a)-m(a))
                     +\frac{x-a}{b-a}(M(b)-m(b)).$$ This is positive with derivative strictly between $-1$ and zero when closeness is small. Partition $I$ at $a,b$ and every observation therein. Replace $M$ by $N$ on $I$, using the upper envelope between successive values of $g$: $N(x)=\min(g(u),g(v)+v-x)$ on each $[u,v]$. Both flat and slope-$-1$ parts have positive length. Endpoints agree with $M$, and $N'_+(x_i)=0$ at observations inside $I$. The interpolation differs from $g$ by at most the mesh length, which tends to zero almost surely since the density is positive on $I$. This is a valid MRL after the replacement: set $A_N=M(0)\exp(-\int_0^x 1/N)$ and $S_N=A_N/N$. $S_N$ is nonincreasing because $S_N'=-(1+N')S_N/N\le0$ a.e., $S_N(0)=1$, and after $b$ both $A_N,S_N$ are fixed positive multiples of their original counterparts. Consequently $A_N(T-)=0$ and $A_N'=-S_N$ give $A_N(x)=\int_x^T S_N$. The support endpoint and mean are unchanged.

Write $\ell$ for log likelihood, $F_n$ for the empirical CDF and $\bar F_n(u)=n^{-1}\sum_i{\bf1}_{X_i\ge u}$. On $I$, $f_N=S_N/N$, whereas $f_M\le S_M/M$. Beyond $I$ the survival, density and terminal mass are multiplied by $\exp(-\int_I(1/N-1/M))$. Summing over observations, including the terminal mass, yields the exact lower bound $$\frac{\ell(N)-\ell(M)}n
 \ge -2\int_I\log(N/M)\,dF_n
       -\int_I\bar F_n(u)(1/N(u)-1/M(u))\,du.$$ If $M\to m$ uniformly, then $N\to m_\delta$ uniformly. Uniform empirical-CDF convergence and bounded log and reciprocal derivatives on the positive value range show convergence of the right side to $$D_*=\int_a^b
 [-2f_0(x)\log(m_\delta(x)/m(x))
        -S_0(x)(1/m_\delta(x)-1/m(x))]\,dx.$$ For fixed $x$, the derivative of $-2f_0(x)\log z-S_0(x)/z$ is negative for $z>S_0(x)/(2f_0(x))=(1-x)/4$. Since $m_\delta<m$ on $(a,b)$ and both exceed this threshold, $D_*>0$. In fact the same estimates are uniform over all $M$ within $\epsilon_0$ of $m$: the errors in the two integrals are bounded by $C(\epsilon_0+\mathrm{mesh})+o_P(1)$ for one deterministic $C$. Choose $\epsilon_0$ sufficiently small. With probability tending to one every such candidate admits a gain at least $n D_*/2$, proving the theorem. The empirical MRL is uniformly consistent on $[0,3/4]$ by the uniform law of large numbers for survival and its integral. The true $m'=-1/3$ and $m''=0$ satisfy the source's regularity assumptions.

## Computing the likelihood supremum

Rescale the largest observation to $1$ (only a log-likelihood constant changes). Let the distinct ordered nodes be $0=x_0<x_1<\dots<x_N=1$ with observation multiplicities $w_i$. Set $R_i=\sum_{j=i}^N w_j$, $\Delta_i=x_i-x_{i-1}$, $r=\bar X$ after scaling. Feasible node values $m_0=r,m_N=0$ satisfy $0<m_i\le m_{i-1}$ for $i<N$ and $0\le m_{i-1}-m_i\le\Delta_i$. The upper-envelope argument of Proposition 6.1 in (Kochar, Mukerjee, and Samaniego 2000) increases survival for given nodes, with flat length $\Delta_i-m_{i-1}+m_i$ at level $m_{i-1}$ and then constant survival on the slope-$-1$ segment. Thus the objective $$L(m)=-\sum_{i<N}w_i\log m_i
   -\sum_{i=1}^N R_i\,\frac{\Delta_i-m_{i-1}+m_i}{m_{i-1}}$$ upper-bounds the log likelihood. For strict difference constraints it is exactly achieved by the envelope, including positive terminal mass. The interior vector $m^0_i=r(1-x_i)$ is strictly feasible for $N\ge2$. Mixing any feasible vector with $m^0$ restores strict constraints with objective converging to its value, so the supremum equals the relaxed maximum below.

For $z=m_{N-1}$, $$L(m)\le (n-w_N)\log(1/z)+w_N-w_N\Delta_N/z=:U(z).$$ This tends to $-\infty$ as $z\downarrow0$ and is increasing for sufficiently small $z$. By halving find a positive cutoff $z_*\le m^0_{N-1}$ with $z_*\le w_N\Delta_N/(2\max(1,n-w_N))$ and $U(z_*)<L(m^0)-1$. No maximizer is lost by restricting to $m_i\ge z_*$, giving a compact feasible set and continuous $L$.

Let $z_{\rm low}=\min(z_*,m^0_{N-1})/2$ and $\eta=\min(r,1-r)\min_i\Delta_i>0$. On the box $z_{\rm low}\le m_i\le1$ for nonterminal nodes a sup-norm Lipschitz constant is $C=n/z_{\rm low}+nN(1/z_{\rm low}+2/z_{\rm low}^2)$, by differentiating every log and transition. For tolerance $\epsilon>0$, mix a relaxed maximizer with $m^0$ by weight $\lambda=\min(1/2,\epsilon/(8C))$. This loses at most $\epsilon/8$ and gives difference margins at least $\lambda\eta$. Round internal nodes to a rational grid with spacing $h<\min(\lambda\eta/4,z_{\rm low}/2,
\epsilon/(8C))$, leaving endpoints fixed. The resulting strictly feasible grid vector loses at most another $\epsilon/8$. The final envelope achieves its true log likelihood.

A layered dynamic program maximizes $L$ on this grid: a transition from $u$ to $v$ is allowed iff $0<u-v<\Delta_i$, and has weight $-R_i(\Delta_i-u+v)/u-w_i\log v$ for $i<N$. The final edge has weight $-R_N(\Delta_N-u)/u$. With $M_g=O(1/h)$ states per layer this costs $O(NM_g^2)$ arithmetic and $O(NM_g)$ predecessor storage. For rational data, use exact comparisons for feasibility and edge-weight approximations within $\epsilon/(16N)$. The selected path loses at most $\epsilon/8$ compared to the best grid path, hence less than $\epsilon$ overall. No symbolic exact attainment or uniformly bit-polynomial complexity for ill-conditioned gaps is claimed. This is an effective certified additive log-likelihood scheme for the source's computational question, not a consistency repair.

## Related Work

The density inversion and envelope are credited to (Kochar, Mukerjee, and Samaniego 2000), whose Theorem 4.1 concerns a different projection estimator, not the NPMLE. Their Section 7 conjectures the NPMLE shares its root-$n$ behavior. Related work on uniformly stochastically ordered likelihood and projection asymptotics addresses different estimators; in particular (Lorenzo and Mukerjee 2014) is a projection-method refinement. Later literature and recent AI-assisted collections yielded no exact matching DMRL NPMLE inconsistency argument. Our conclusion applies to the explicit density convention of the source, not an arbitrary version of a Lebesgue density.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including density convention, endpoint mass, local likelihood perturbation, uniform limits, compact cutoff and grid dynamic program. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-kms .csl-entry}
Kochar, Subhash C., Hari Mukerjee, and Francisco J. Samaniego. 2000. "[Estimation of a Monotone Mean Residual Life]{.nocase}." *Annals of Statistics* 28: 905--21. <https://doi.org/10.1214/aos/1015952004>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-lm .csl-entry}
Lorenzo, Edgardo, and Hari Mukerjee. 2014. "[Improved asymptotics of a decreasing mean residual life estimator]{.nocase}." *Communications in Statistics--Theory and Methods* 43: 4514--18. <https://doi.org/10.1080/03610926.2012.714038>.
:::
:::
