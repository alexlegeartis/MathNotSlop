# Equidiffuse sequences without uniformly integrable decompositions (2008)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Question

The fixed-measure decomposition theorems of [Boccardo–Gallouët–Orsina (1996), Theorem 2.1](https://doi.org/10.1016/S0294-1449(16)30113-5) and [Baras–Pierre (1984), Theorem 4.1 and the remark on p. 200](https://doi.org/10.5802/aif.956) characterize diffuse measures. [Orsina–Ponce (2008), §3, Open Problem 1, p. 7 of the manuscript](https://perso.uclouvain.be/augusto.ponce/24.pdf#page=7) ask whether every equidiffuse weakly* convergent sequence admits a decomposition

$$
\mu_k=f_k-\Delta u_k
$$

with $f_k$ strongly convergent in $L^1$ and $u_k$ bounded in $H_0^1$. [Marcus–Ponce (2010), §15, Open Problems 2–3, pp. 42–43 of the manuscript](https://perso.uclouvain.be/augusto.ponce/26.pdf#page=42) ask the equivalent first-order question and its second-order counterpart for $N\ge3$, $N/(N-2)\le q<\infty$: a decomposition $\mu_k=f_k+S_k$ with $f_k$ strongly convergent in $L^1$, $S_k$ bounded in $W^{-2,q}$, and the original sequence equidiffuse for the $W^{2,q'}$ capacity.

The following counterexample covers both cases.

**Theorem.** Let $\Omega$ be any nonempty bounded smooth open subset of $\mathbb R^N$. Let $m\in\{1,2\}$, $1<p<\infty$, $mp\le N$. Thus $m<N$. Then there is a sequence of nonnegative $C_c^\infty(\Omega)$ probability densities $\mu_k$ converging weakly$^*$ in $\mathcal M(\Omega)$ to normalized Lebesgue measure on a fixed cube $Q\Subset\Omega$, equidiffuse with respect to the relative $W_0^{m,p}$ capacity, for which there do not exist sequences $f_k\in L^1(\Omega)$, $S_k\in W^{-m,p'}(\Omega)=(W_0^{m,p}(\Omega))^*$ satisfying
$$
\begin{gathered}
\mu_k=f_k+S_k\quad\text{in distributions},\\
(f_k)\text{ uniformly integrable},\qquad
\sup_k\|S_k\|_{W^{-m,p'}}<\infty .
\end{gathered}
$$

Strong convergence in $L^1$ implies uniform integrability. We only use the vanishing of $\sup_k\int_E|f_k|$ as $|E|\to0$.

## Capacity convention
We use the capacity
$$
\operatorname{Cap}_{m,p}(K)=\inf_{\substack{\psi\in C_c^\infty(\Omega)\\ \psi\ge1\text{ near }K}}
 \|\psi\|_{W^{m,p}(\Omega)}^p
$$
for compact $K\subset\Omega$, with the usual outer extension. A sequence is equidiffuse if it has bounded total variation and for each $\epsilon>0$ there is $\delta>0$ such that $\operatorname{Cap}_{m,p}(E)<\delta$ implies $|\mu_k|(E)<\epsilon$ for every Borel $E$ and every $k$; see [Orsina–Ponce (2008), Definition 3.1](https://perso.uclouvain.be/augusto.ponce/24.pdf#page=6) and [Marcus–Ponce (2010), p. 4](https://perso.uclouvain.be/augusto.ponce/26.pdf#page=4). For $C_c^\infty(\Omega)$, the full norm and the top-derivative seminorm are equivalent by Poincaré's inequality applied successively to lower derivatives. For the global full-norm Sobolev capacity, fix $\chi\in C_c^\infty(\Omega)$ equal to one on a neighborhood of the interior cube $Q$. Multiplying global tests by $\chi$ costs at most a fixed factor in the Sobolev norm and makes relative tests admissible on subsets of $Q$. All our measures are supported in $Q$; to test a Borel set $E$ for global capacity, replace it by $E\cap Q$ and use the comparison there, together with monotonicity. Thus the construction also gives equidiffuseness for the global full-norm convention, including the Newtonian $H^1$ capacity of the first question. Absolute integral estimates below avoid taking the absolute value of an order-two Sobolev test function inside its Sobolev norm.

By a fixed translation and rescaling we may take $Q=[0,1]^N\Subset\Omega$. Such a transformation changes the relevant norms by fixed factors only.

## Local cell estimate

Split $Q$ into $k^N$ cubes $C_\ell$ of side $h=1/k$ with centers $x_\ell$. Fix a nonnegative $C_c^\infty(B_1(0))$ function $\rho$ of integral 1. For $0<r\le h/8$, set
$$
 \nu_{k,r}(x)=k^{-N}\sum_{\ell=1}^{k^N} r^{-N}\rho((x-x_\ell)/r).
$$
This has mass 1 and is supported on the union of $B_r(x_\ell)$. We use the same symbol for a density and its corresponding measure. For each $j$ the radii selected below depend on $k$, but all centers are the same across $j$. We claim that, for all $\psi\in C_c^\infty(\Omega)$,
$$
 \int_\Omega|\psi|\,\nu_{k,r}\,dx
 \le C\{1+h^{N/p}B(h,r)\}\|\psi\|_{W^{m,p}(\Omega)},                         \tag{1}
$$
where
$$
 B(h,r)=
 \begin{cases}
 r^{m-N/p},&mp<N,\\
 (1+\log(h/r))^{1/p'},&mp=N .
 \end{cases}                                                               \tag{2}
$$
Here and below $C$ depends only on $N,m,p,\rho,\Omega,Q$, not on $k,r$ or the capacity parameters (including $c,j$).

We prove (1) directly. For $x,z$ in one cube, Taylor's formula of order $m-1$ along the segment gives
$$
\begin{aligned}
|\psi(x)|\le{}& C\sum_{a=0}^{m-1}h^a |D^a\psi(z)|\\
    &+C|x-z|^m\int_0^1(1-t)^{m-1}|D^m\psi(z+t(x-z))|\,dt .
\end{aligned}
$$
Here $|D^a\psi|$ denotes the sum of absolute values of all derivatives of order $a$, including $|\psi|$ for $a=0$. Average $z$ uniformly over $C_\ell$. The first terms are bounded by
$$
 C h^{-N/p}\sum_{a=0}^{m-1}h^a\|D^a\psi\|_{L^p(C_\ell)}.
$$
For the remainder put $s=1-t$, $y=x+s(z-x)$. The cube is convex, so $y\in C_\ell$; the substitution contributes $s^{-N}$ in volume and $|x-z|^m=s^{-m}|x-y|^m$. At a given $y\ne x$ admissible $s$'s obey $s\ge |x-y|/(\sqrt N h)$. Hence the coefficient of $|D^m\psi(y)|$ in the averaged remainder is bounded by
$$
 C h^{-N}|x-y|^m\int_{|x-y|/(\sqrt N h)}^1s^{-N-1}\,ds
 \le C|x-y|^{m-N}.
$$
This is integrable in $y$ near $x$, and Tonelli's theorem justifies this nonnegative bound. Now average in $x$ against the nonnegative normalized bump $r^{-N}\rho((x-x_\ell)/r)$. For $y\in C_\ell$ the averaged potential kernel is bounded by
$$
 Cr^{-N}\int_{B_r(x_\ell)}|x-y|^{m-N}\,dx
 \le C\big(\max\{r,|y-x_\ell|\}\big)^{m-N}.
$$
Indeed, for $|y-x_\ell|\ge2r$, use distance at least half that value; for smaller distance, integrate the kernel over $B_{3r}(y)$. Its $L^{p'}(C_\ell)$ norm is bounded by $CB(h,r)$. In polar coordinates the $p'$-th power contributes at most a constant times
$$
 r^{(m-N)p'+N}+\int_r^{\sqrt N h}t^{(m-N)p'+N-1}\,dt .
$$
The exponent $(m-N)p'+N=p'(m-N/p)$ is negative if $mp<N$, and zero if $mp=N$, giving exactly (2). Hölder in the cell therefore gives the claimed cell-average estimate with the remainder $CB(h,r)\|D^m\psi\|_{L^p(C_\ell)}$. Multiply by $k^{-N}=h^N$ and sum all cells; discrete Hölder bounds the sum of their $L^p$ norms by $k^{N/p'}$ times the $L^p(Q)$ norm. The polynomial coefficient $h^N h^{-N/p}k^{N/p'}=1$, and the remainder coefficient $h^N k^{N/p'}B=h^{N/p}B$. Since $h\le1$, this proves (1).

## One fixed capacity budget

Let $0<c<1$ be arbitrary. We produce radii $r=r_{k,c}$, bump probabilities $\nu_{k,c}=\nu_{k,r_{k,c}}$, and cutoff functions $\phi_{k,c}\in C_c^\infty(\Omega)$, with
$$
\begin{aligned}
 &0\le\phi_{k,c}\le1,\quad
 \phi_{k,c}=1\ \text{on supp}\,\nu_{k,c},\\
 &|\operatorname{supp}\phi_{k,c}|\longrightarrow0 \quad(k\to\infty),\\
 &\|\phi_{k,c}\|_{W^{m,p}}\le C c^{1/p},\qquad
 \int |\psi|\,\nu_{k,c}\,dx\le C c^{-1/p}\|\psi\|_{W^{m,p}}.        \end{aligned}\tag{3}
$$
Both constants are uniform also in $c$. For each fixed $c$, $\nu_{k,c}\rightharpoonup^*\mathbf{1}_Q\,dx$, because the bump centers form Riemann sums and $r_{k,c}\le h/8\to0$.

If $mp<N$, take
$$
 r_{k,c}=\frac18(c/k^N)^{1/(N-mp)}\le h/8 .
$$
The last bound in (3) follows from (1): $h^{N/p}r_{k,c}^{m-N/p}=8^{N/p-m}c^{-1/p}$. Take a fixed smooth compactly supported cutoff on $B_2$, equal to one on $B_1$, between zero and one, and scale it by $r_{k,c}$ around every cell center. Sum all $k^N$ disjoint cutoffs. The sum has support volume at most $C k^N r_{k,c}^N\to0$ at fixed $c$, and the $p$-th power of its $W^{m,p}$ norm is bounded by $C k^N r_{k,c}^{N-mp}\le Cc$, since all lower derivatives have at most the same bound for $r_{k,c}\le1$.

If $mp=N$, put
$$
 R_k=h^2/8,\qquad L_{k,c}=(k^N/c)^{1/(p-1)},\qquad
 r_{k,c}=R_k e^{-L_{k,c}} .
$$
Then $r_{k,c}\le h/8$ and
$$
 1+\log(h/r_{k,c})=1+\log(8/h)+L_{k,c}\le C L_{k,c},
$$
with constant independent of $k,c$, since $L_{k,c}\ge k^{N/(p-1)}\ge1$. Formula (1) gives $h^{N/p}(1+\log(h/r_{k,c}))^{1/p'}\le Cc^{-1/p}$, as required.

For the critical cutoff, fix a smooth nondecreasing $\eta:\mathbb R\to[0,1]$ equal to 0 on $(-\infty,0]$ and 1 on $[1,\infty)$. Around a center $x_\ell$ use
$$
 \chi(x)=\eta\!\left(\frac{\log(R_k/|x-x_\ell|)}{L_{k,c}}\right),
$$
taking its constant value 1 at the center. This is smooth everywhere, constant 1 on the closed inner ball of radius $r_{k,c}$, zero at and outside radius $R_k$. The constancy at both ends also ensures smoothness across the inner and outer spheres. Write $s=|x-x_\ell|$, $L=L_{k,c}$, $R=R_k$, $r=r_{k,c}$. For $r<s<R$,
$$
 |\nabla\log(R/s)|\le C/s,\qquad |D^2\log(R/s)|\le C/s^2,
$$
so the chain rule, bounded $\eta',\eta''$, and $L\ge1$ give
$$
 |D^a\chi(x)|\le C/(L s^a)\qquad (a=1,\dots,m).
$$
In particular, since $mp=N$,
$$
 \int |D^m\chi|^p\le C L^{-p}\int_r^R s^{-1}\,ds=C L^{1-p}.
$$
For $1\le a<m$ the integral is at most $C L^{-p}R^{N-ap}\le C L^{1-p}$. For order zero, $\eta(t)\le C t$ on $[0,1]$; using $u=\log(R/s)$,
$$
 \int|\chi|^p\le C r^N+
 C R^N L^{-p}\int_0^{L}u^p e^{-Nu}\,du
 \le C L^{1-p}.
$$
The last bound follows since $r^N=R^N e^{-NL}$, $R\le1$, $L\ge1$. Sum over the disjoint outer balls (radii $R_k\le h/8$). The $p$-th power of the full norm is at most $C k^N L_{k,c}^{1-p}=Cc$, and the support volume is at most $Ck^N R_k^N=Ck^{-N}\to0$. This proves (3) also at every critical exponent, including $H_0^1$ in dimension 2 and $W_0^{2,N/2}$ in dimensions $N\ge3$.

## Mixtures and the obstruction

Choose $w_j=2^{-j}$ and $c_j=2^{-2jp}$ for $j\ge1$, so
$$
 \sum_j w_j=1,\qquad w_j/c_j^{1/p}=2^j\to+\infty .
$$
Let $\nu_* \in C_c^\infty(\Omega)$ be any nonnegative probability density supported in $Q^\circ$. Define
$$
 \mu_k=\sum_{j=1}^k w_j \nu_{k,c_j}+2^{-k}\nu_* .                         \tag{4}
$$
Every $\mu_k$ is a nonnegative smooth compactly supported probability density, because the sum is finite. For each fixed $j$, the sequence $\nu_{k,c_j}$ weakly$^*$ tends to $\mathbf{1}_Q\,dx$. A finite partial sum argument and the uniform bound of the remaining mass by a geometric tail imply $\mu_k\rightharpoonup^*\mathbf{1}_Q\,dx$.

To prove equidiffuseness, take a compact $E\Subset\Omega$. The last estimate (3), applied to every smooth test $\psi\ge1$ near $E$, gives
$$
 \nu_{k,c_j}(E)\le C c_j^{-1/p}\mathrm{Cap}_{m,p}(E)^{1/p}.
$$
The use of $\int|\psi|$ in (1) is valid without making $|\psi|$ an order-two test. By inner regularity of the finite Borel measures and monotonicity of the outer capacity, the bound extends to every Borel $E\subset\Omega$. The same bound with a fixed constant holds for $\nu_*$ by Hölder, since its smooth bounded density is in $L^{p'}(\Omega)$. Given $\epsilon>0$, choose $J$ with $\sum_{j>J} w_j<\epsilon/2$. Uniformly in all $k$, including $k<J$,
$$
 \mu_k(E)\le C_J\mathrm{Cap}_{m,p}(E)^{1/p}+\epsilon/2,\qquad
 C_J=C\sum_{j\le J}w_j c_j^{-1/p}+C_*<\infty .
$$
Taking the capacity sufficiently small proves precisely the equidiffuse property. Each $\mu_k$ is itself diffuse since it has a smooth density.

Suppose there were a decomposition with $\{f_k\}$ uniformly integrable and $\|S_k\|_{W^{-m,p'}}\le M$. For every fixed $j$, when $k\ge j$, (4), positivity, and the special test in (3) yield
$$
\begin{aligned}
 w_j&\le\int\phi_{k,c_j}\,\mu_k\,dx\\
  &=\int\phi_{k,c_j} f_k\,dx + \langle S_k,\phi_{k,c_j}\rangle\\
  &\le \int_{\operatorname{supp}\phi_{k,c_j}}|f_k|\,dx+MCc_j^{1/p}.
\end{aligned}
$$
By (3) the supports have vanishing Lebesgue measure as $k\to\infty$ for this fixed $j$. Uniform integrability makes the first term on the right tend to zero. Thus $w_j\le MC c_j^{1/p}$ for every $j$, contradicting $w_j/c_j^{1/p}=2^j\to\infty$. This proves the theorem. $\square$

## Answers to the original questions

In Orsina–Ponce (2008), set $m=1,p=2$ for all $N\ge2$; if $\mu_k=f_k-\Delta u_k$ with $u_k$ bounded in $H_0^1$, then $-\Delta u_k$ is bounded in $H^{-1}$ by the weak integration-by-parts definition, while strong $L^1$ convergence implies uniform integrability. This is impossible by the theorem. Conversely the $-\Delta:H_0^1\to H^{-1}$ identification follows from Lax–Milgram, so the first and Marcus–Ponce OP2 are exactly equivalent, not merely analogous. For $N=2$ our critical proof applies.

In Marcus–Ponce OP3, $m=2$ and $p=q'$, with $N\ge3,\ N/(N-2)\le q<\infty$. Then $1<p\le N/2$, so $2p\le N$, including equality for $q=N/(N-2)$. The theorem proves the requested negative statement for every finite source exponent, including the critical case.

For each individual $k$, $\mu_k\in C_c^\infty$ and can be decomposed, so there is no contradiction with the prior single-measure theorems. The obstruction is the simultaneous uniform residual bound and equi-integrable correction. The sequence has a bounded weak$^*$ limit density, and each finite family of component sequences admits uniform dual bounds. Equidiffuseness alone does not force the proposed uniform decomposition.

## Related work

Each individual measure of the constructed sequence is smooth, so the example does not contradict the fixed-measure decomposition results of Boccardo–Gallouët–Orsina and Baras–Pierre.

[Marcus–Ponce (2010), Lemmas 9.1–9.3 and equations (9.15)–(9.17), (9.15'), pp. 23–27](https://perso.uclouvain.be/augusto.ponce/26.pdf#page=23) already use an equally weighted grid of shrinking smooth bumps $H_k$, and a datum of the form $\gamma_N H_k+(GH_k)^q$, where $G$ is the Newtonian potential. Their Theorem 9.2 constructs a sequence bounded in $W^{-2,q}$ whose reduced limit differs from its weak* limit, and they explicitly note on [p. 43](https://perso.uclouvain.be/augusto.ponce/26.pdf#page=43), using Theorems 9.2 and 12.1, that requiring strong convergence of $S_k$ in the dual space in Open Problem 3 gives a false statement. Their bounded-dual example itself satisfies the decomposition with zero $L^1$ part when only boundedness is required. Here the different fixed capacity scales in one positive mixture retain equidiffuseness by their small tail masses, while their increasing mass-to-test-norm ratios rule out any uniform dual bound after a uniformly integrable correction. This is not a new fixed-scale grid or reduced-limit claim.

[Petitta–Ponce–Porretta (2011), Proposition 3.2](https://arxiv.org/pdf/2508.06384#page=13) establish equidiffuseness of mollification sequences for a fixed parabolic measure. [Ponce's lecture notes, Lemma 10.10](https://arxiv.org/pdf/1204.0668v3#page=120) discuss a biting decomposition of a pointwise convergent $L^1$ sequence into an equi-integrable and a concentrating part. This differs from a bounded Sobolev-dual residual in arbitrary elliptic equidiffuse sequences.

No assertion is made about Marcus–Ponce's distinct Open Problems 1 or 4 concerning reduced limits, or about $q=\infty$.

## AI Usage

OpenAI Dot led the research, including the construction, proof, literature search and preparation of this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source statements, mathematical argument and related literature. This is not a claim of formal verification or exhaustive priority clearance.
