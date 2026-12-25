# Sharp Exponential Protection Rates in Random Search Trees (2016)

[Full typeset proof and bibliography](note.pdf) · [Source](note.tex) · [References](refs.bib)

## Original problem and theorem
In the January 2016 preprint (HJ2016, p. 60, Section 10.1), after Theorem 10.7, and in the final survey (HJ2017, p. 116), Holmgren and Janson write:
> We conjecture that this holds for $m\ge3$ too, but leave that as an open problem.
>
> [Holmgren and Janson (2016), p. 60](https://arxiv.org/pdf/1601.03691v1#page=60)
The antecedent is exponential decay of $P_k(2)$, where $P_k(m)$ is their limiting fraction of internal nodes at distance at least $k$ from a nearest leaf (equation (10.11)). Empty children are not internal nodes.

**Theorem.**
For every fixed integer $m\ge2$, let
$$
 \phi_m(\theta)=\prod_{i=1}^{m-1}\frac{i}{i-\theta},\qquad
 v_m=\min_{0<\theta<1}\frac{\log m+\log\phi_m(\theta)}{\theta}.
$$
The minimum is attained at a unique $\theta_m\in(0,1)$. For every $k\ge1$,
$$
 P_k(m)\ge \frac{\theta_m}{1+\theta_m}e^{-v_m k},
 \qquad
 \lim_{k\to\infty}\frac{-\log P_k(m)}k=v_m.
$$

The uniqueness follows by differentiating: the numerator of the derivative of the displayed ratio has positive derivative $\theta(\log\phi_m)''(\theta)$, is negative at zero, and tends to $+\infty$ at one. Thus this gives a sharp exponential base, not a multiplicative equivalent. For orientation, $v_2\approx2.67835$, $v_3\approx3.90227$, and $v_4\approx4.69393$.

## Proof
### Internal tree and mixing.
Use the Crump–Mode–Jagers construction of (HJ2017, Section 7.2), starting with one internal key at the root at time zero. Independently at each vertex $u$, let $S_u$ be a sum of independent exponentials of rates $2,\ldots,m-1$ (zero for $m=2$), and let $E_{u,1},\ldots,E_{u,m}$ be independent rate-one exponentials, also independent of $S_u$. Child $j$ becomes internal at parent age $L_{u,j}=S_u+E_{u,j}$. Sibling delays share $S_u$; only the life histories at different vertices are independent. In the complete potential tree define $B_\varnothing=0$ and $B_{uj}=B_u+L_{u,j}$. Vertex $u$ is a leaf on the interval $[B_u,B_u+D_u)$, where $D_u=\min_j L_{u,j}$. Every potential birth time is finite.

Write $q_k(t)$ for protection of this internal root at time $t$, and $h_k(t)$ for the probability of being internal and $k$-protected when the initial root is empty. The initial first-key wait is an independent rate-one exponential. Thus
$$
 h_k(t)=\int_0^t e^{-s}q_k(t-s)\,ds,\qquad
 P_k(m)=2\int_0^\infty e^{-t}h_k(t)\,dt
       =\int_0^\infty e^{-t}q_k(t)\,dt.
$$
In particular, $P_k$ is the protection probability of the internal root stopped at an independent rate-one exponential time. The first equality for $P_k$ is the source's (10.11), and the last follows by Tonelli. The source's recurrence (10.7)–(10.8) is
$$
 h_j(t)=\int_0^t f_m(s)\bigl[(h_{j-1}(t-s)+e^{-(t-s)})^m
                     -e^{-m(t-s)}\bigr]\,ds,
$$
where $h_0(t)=1-e^{-t}$ and $f_m$ is the density of a sum of exponentials of rates $1,\ldots,m-1$. Indeed, after the initial root receives $m-1$ keys, all $m$ children are independently evolving empty roots; each must either be empty or $(j-1)$-protected, but not all may be empty.

### The last birth in a generation.
Set $M_r=\max_{|u|=r} B_u$, and $M_0=0$. Along each fixed labelled path the delays are independent with law $L$ of moment generating function $\phi_m$. The union bound yields
$$
 \Pr(M_r>x)\le m^r\phi_m(\theta)^r e^{-\theta x}.
$$
At the minimizer, $\Pr(M_r>v_mr+x)\le e^{-\theta_m x}$ for $x\ge0$, so $\mathbb E M_r\le v_mr+1/\theta_m$.

For the matching lower speed fix $c<v_m$ and choose $b\in(\max(c,\mathbb E L),v_m)$. Such a $b$ exists since $\log\phi_m(\theta)\ge\theta\mathbb E L$ and the minimum is interior. The Cramer rate $I(b)=\sup_{0\le\theta<1}(\theta b-\log\phi_m(\theta))$ is strictly below $\log m$: the supremum is attained at an interior positive $\theta$, since $b>\mathbb E L$ and $\log\phi_m$ diverges at one, and $\theta b-\log\phi_m(\theta)\le\log m-\theta(v_m-b)$. Cramer's theorem gives
$$
 m^\ell\Pr(L_1+\cdots+L_\ell\ge b\ell)>1
$$
for a sufficiently large integer $\ell$. From each block-start vertex retain its depth-$\ell$ descendants delayed by at least $b\ell$. The reproduction counts form a supercritical Galton–Watson process: all life histories used to choose the next generation precede its vertices, so different block-start vertices have independent reproduction. Its survival probability is $p>0$. In the $m^{r_0}$ subtrees at any fixed depth $r_0$, these processes are independent. With probability at least $1-(1-p)^{m^{r_0}}$, some surviving path through complete blocks gives
$$
 M_r\ge b\ell\left\lfloor\frac{r-r_0}{\ell}\right\rfloor\ge cr
$$
for all sufficiently large $r$; remaining edges can only increase the birth time. First $r\to\infty$, then $r_0\to\infty$, shows $M_r/r\to v_m$ in probability. Together with the upper mean bound this gives $\mathbb E M_r/r\to v_m$.

### Lower bound.
If the independent stopping time exceeds $M_k$, every vertex at depth less than $k$ has all its children already internal. Hence $P_k\ge \mathbb E e^{-M_k}$. Integrating the preceding exponential tail bound,
$$
 \mathbb E e^{-M_k}
 \ge \int_{v_mk}^{\infty} e^{-t}
       (1-e^{-\theta_m(t-v_mk)})\,dt
 =\frac{\theta_m}{1+\theta_m}e^{-v_mk}.
$$

### Shallow leaves below the front.
Fix $0<c<v_m$. Choose $\ell$ so that $\mu=\mathbb E M_\ell>c\ell$. Starting at the internal root, repeatedly select the latest-born depth-$\ell$ descendant of the current vertex. Let $T_j$ be the birth time of the $j$-th selected vertex, of depth $j\ell$, with $T_0=0$. If its first-child delay is $D_j$, the pairs $(T_{j+1}-T_j,D_j)$ are i.i.d. with law $(M_\ell,D)$: selecting the endpoint has not used its own life history. We have $0<D_j\le T_{j+1}-T_j$. Therefore the intervals $[T_j,T_j+D_j)$ are disjoint actual leaf intervals. Their coverage probability is
$$
 R(t)=\sum_{j\ge0}\mathbb E[{\bf1}_{\{T_j\le t\}}\Pr(D>t-T_j)].
$$
The increment $M_\ell$ has a continuous distribution (a maximum of finitely many continuous path times) and finite mean. The integrand $\Pr(D>x)$ is decreasing and integrable. The key renewal theorem gives $R(t)\to\mathbb E D/\mu>0$. Thus $R(t)\ge\delta_1>0$ for $t\ge T_*$ sufficiently large.

Put $N_k=\lceil k/\ell\rceil$. The strong law and $\mu>c\ell$ imply $\Pr(T_{N_k}\le ck)\to0$. On $T_{N_k}>t$, any covering leaf interval comes from a vertex at depth less than $k$. Consequently for $T_*\le t\le ck$ and large $k$, the probability of a leaf at depth less than $k$ is at least $\delta_1/2$. For $t\le T_*$, follow the first-born child at every vertex; its successive delays are i.i.d. with law $D$, stochastically no smaller than a rate-$m$ exponential. Protection requires $k$ such edges to have been born. Therefore for any fixed $A>0$
$$
 \sup_{0\le t\le A}q_k(t)
 \le \Pr(\Gamma(k,\text{rate }m)\le A)\le (mA)^k/k!.
$$
Combining, there is a $\delta>0$ with $\sup_{t\le ck}q_k(t)\le1-\delta$ for all large $k$.

### Independent amplification.
Take $c<c'<v_m$ and use the preceding bound at $c'$. For any $\varepsilon>0$, fix $r$ large enough that $(1-\delta)^{m^r}<\varepsilon$ and then $A$ large enough that $\Pr(M_r>A)<\varepsilon$. For $A\le t\le ck$, on $M_r\le A$ all depth-$r$ vertices are internal. Conditional on the life histories of their strict ancestors, their independent subtrees have ages in $[0,ck]\subset[0,c'(k-r)]$ for large $k$. Root protection requires each of their roots to be $(k-r)$-protected. The conditional probability is at most $(1-\delta)^{m^r}$. Thus $q_k(t)\le2\varepsilon$ uniformly in this interval; for $t\le A$ the factorial estimate applies. We obtain
$$
 \sup_{0\le t\le ck}q_k(t)\longrightarrow0
 \quad\text{and}\quad
 \sup_{0\le t\le ck}h_k(t)\longrightarrow0
$$
for every $c<v_m$, the latter by the initial exponential convolution. Neither claim requires monotonicity of rank in time.

### Nonlinear bootstrapping.
Fix $c<c'<v_m$ and $0<\eta<1-c/c'$. Set $r=\lfloor\eta k\rfloor$, $j_0=k-r$. Then $ck\le c'j_0$. Given arbitrarily small $\delta>0$, for large $k$, $h_j(u)\le\delta$ for all $j_0\le j\le k$, $u\le ck$. Fix $T$ so that $e^{-T}\le\delta$, and write $H_j=\sup_{u\le ck}h_j(u)$. The recurrence's bracket is bounded by
$$
 (h+e^{-u})^m-e^{-mu}\le m(h+e^{-u})^{m-1}h.
$$
For $T\le u\le ck$ this is at most $a h$, $a=m(2\delta)^{m-1}$. For $u<T$, the two probabilities $h_{j-1}(u)$ and $e^{-u}$ concern disjoint events, so the bracket is at most $m h_{j-1}(u)$, bounded by $m(mT)^{j-1}/(j-1)!$ through the initial convolution and factorial estimate. Since $f_m$ integrates to one,
$$
 H_j\le aH_{j-1}+m(mT)^{j-1}/(j-1)!,\qquad j_0<j\le k.
$$
Choose $\delta$ with $a<1$. The factorial terms are uniformly $\exp(-(1-\eta+o(1))k\log k)$; hence $H_k\le a^r+o(e^{-Bk})$ for every fixed $B$. Since $a$ can be made arbitrarily small before letting $k\to\infty$, $H_k$ decays superexponentially. Finally
$$
 P_k\le 2H_k+2e^{-ck}.
$$
Thus $\liminf -k^{-1}\log P_k\ge c$ for every $c<v_m$. The earlier lower bound gives the opposite inequality, proving the theorem. $\square$

## Related Work and scope
Bona and Pittel (BP2017, Theorems 3.1–3.2 and equation (34)) established the binary exponential decay, with upper bound $(6k+7)3^{-k}/3$ and lower bound $\gamma\exp(-k/\alpha_0)$ for $P_{k+1}(2)$, where $\alpha_0\approx0.373$ solves $\alpha_0+\alpha_0\log(2/\alpha_0)-1=0$. Thus $v_2=1/\alpha_0$ was already a binary lower exponent. The reciprocal saturation constant $v_m$ is also classical (see (HJ2016, Theorem 13.25 and Example 13.35)); the convergence of generation birth times is included for clarity. It does not by itself establish the protection estimate: a non-full vertex may have a child, and so need not be a leaf. The uniform renewal obstruction and nonlinear early-tail bound bridge precisely this gap. Later normal limit laws for counts of protected nodes (HJS2017) concern the tree-size limit rather than the tail in protection depth $k$. Our result establishes the complete stated conjecture as well as a sharp logarithmic rate. It does not assert a multiplicative equivalent for $P_k$ or a maximum-rank result for trees of finite size.

## AI Usage
OpenAI Dot developed the proof, checked the original definition and conjecture, and investigated prior work. The regenerative argument and proof were prepared with an AI research agent.

## AI Reviewers
A separate root agent independently checked the primary statement, the internal first-key conditioning, sibling dependence, the branching and renewal arguments, the uniform estimates, and the final recurrence iteration. This is an AI review, not independent human peer review or a formal verification.
