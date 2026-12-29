# The stationary law for arbitrary beta movement in a bounded Markov chain (2009)

**Abstract.** Pacheco-González asked for the limiting distribution of a centre-attracted Markov chain when its movement proportion has an arbitrary beta distribution. We represent the stationary random variable by coloring an explicit random tree and summing the weights of one color. This also gives finite integrals for a density approximation with a certified geometric error in $L^1$, including singular beta densities. The stationary law is itself beta exactly when the first shape parameter equals one. The representation applies to all positive shape parameters; an elementary closed-form density is not asserted.

## The question

Let $a,b>0$, and write $\mathrm B(a,b)=\int_0^1 u^{a-1}(1-u)^{b-1}\,du$ for the beta integral. For independent movement proportions $\xi_n\sim\mathrm{Beta}(a,b)$, the Markov chain studied in ([Pacheco-González (2009)](https://doi.org/10.1016/j.spl.2009.07.013)) moves from $x\in[0,1]$ to $x(1-\xi_n)$ with probability $x$, and to $x+(1-x)\xi_n$ with probability $1-x$; the movement proportion is independent of the direction choice conditional on $x$. The source establishes ergodicity and gives the stationary law $\mathrm{Beta}(b,b)$ when $a=1$. Its final section asks:
> “An open question is to find such a distribution, which apparently is not always Beta, for arbitrary $\xi\sim\beta(a,b)$.”
See ([Pacheco-González (2009)](https://doi.org/10.1016/j.spl.2009.07.013), Section 5) and the [author manuscript, pp. 10–11](https://www.math.cinvestav.mx/sites/default/files/BMC.pdf#page=10). The question concerns the same centre-attracted chain, not arbitrary direction probabilities.

We give an independent-variable representation of the distribution, followed by explicit finite integrals for its density and a quantitative approximation guarantee.

## An ancestral-tree distribution

Let $(\xi_i)_{i\ge1}$ be independent $\mathrm{Beta}(a,b)$ variables, and put

$$
 R_0=1,\quad R_k=\prod_{j=1}^k(1-\xi_j),
 \qquad W_k=\xi_k R_{k-1}.
$$

The nonnegative decreasing sequence $R_k$ tends to zero almost surely since $\mathbb E R_k=(b/(a+b))^k$. Hence $\sum_{k\ge1}W_k=1$ and $\sum_{j>i}W_j=R_i>0$ almost surely. Independently take mutually independent uniform variables $U_{ij}$ on $[0,1]$, for all integers $1\le i<j$. Define the parent of $i$ to be

$$
 J_i=\min\{j>i:U_{ij}\le \xi_j\}.
$$

Conditionally on the entire sequence $(\xi_i)$, the parents are independent, with

$$
 \Pr(J_i=j\mid(\xi_\ell))=
 \xi_j\prod_{i<\ell<j}(1-\xi_\ell)=W_j/R_i.
$$

These probabilities sum to one, so all parents are finite almost surely.

Draw an edge from each $i$ to its parent $J_i$. There is no undirected cycle, since the least vertex in such a cycle would have two edges to larger indices, contrary to its unique parent. To prove connectedness, consider the two ancestral lines from $i<j$. Expose all movement variables and uniforms column by column in increasing order of the second index. Until the lines meet, at a column $k>j$ each has a different latest vertex with an unresolved parent search. These vertices are determined by columns before $k$. At column $k$ both searches succeed with conditional probability

$$
 \lambda=\mathbb E \xi_k^2
 =\frac{a(a+1)}{(a+b)(a+b+1)}>0.
$$

In this event both lines reach $k$ and merge. Otherwise there are still two unresolved distinct latest vertices. Thus the probability that the lines have not met by $N\ge j$ is at most $(1-\lambda)^{N-j}$. All pairs of lines meet almost surely by a countable union. The undirected graph is a tree, and its restriction to every tail $\{i\ge k\}$ is also connected because both ancestral paths stay in that tail.

Give vertex 1 a fair independent sign and assign signs $S_i\in\{-1,1\}$ to all vertices so that adjacent signs are opposite. The unique tree path from 1 to each $i$ determines its sign by the parity of the path length. Write $C_i=(1+S_i)/2$.

**Theorem.** The limiting law of the centre-attracted chain for arbitrary $a,b>0$ is the law of

$$
 X=\sum_{i\ge1} W_i C_i.
 \tag{1}
$$



To verify the claim, remove vertex 1 and set

$$
 Y=\sum_{i\ge2}\frac{W_i}{R_1} C_i.
$$

The shifted tail variables have the same law as the initial variables. Conditional on the entire movement and uniform environment, the sign $S_2$ is a deterministic multiple of the independent fair sign $S_1$; it is thus fair and independent of that environment. Because the tail tree is connected, its signs can equivalently be determined by its own edges and the fair anchor $S_2$. This shows that $Y$ has the law of $X$, and that the tail data (weights, edges and signs) are independent of $\xi_1$. Moreover the uniforms $U_{1j}$ are independent of the tail signs and edges, conditionally on the tail movement variables. Consequently, $J_1$ selects a tail vertex $j$ with probability $W_j/R_1$, and $C_1=1-C_{J_1}$ satisfies

$$
 \Pr(C_1=1\mid\text{tail data})=1-Y.
$$

The variable $\xi_1$ is independent of the tail data and this parent choice, and

$$
 X=(1-\xi_1)Y+\xi_1 C_1.
$$

This is the original transition applied to a state $Y$ already having the law of $X$. Both signs occur in the tree and all weights are positive, so $0<X<1$ almost surely. Ergodicity gives uniqueness and attraction of this invariant law. In particular, the conditions of ([McKinlay–Borovkov (2016)](https://arxiv.org/abs/1412.1278v1), Lemma 1) hold for the left and right proportions $\mathrm{Beta}(a,b)$: for example choose their common $\delta=1/8$ and $s=1/3,t=2/3$, and use positivity and continuity of the beta density on the compact interior intervals in their condition (E3).

## Finite integrals

For integers $N\ge K\ge1$, keep vertices $1,\ldots,N$, treating any $i$ whose parent exceeds $N$ as a root. Denote the resulting finite forest by $F$. Give each root an independent fair sign and use alternating signs along its component, with colors $C_i^{(N)}\in\{0,1\}$. Define

$$
 X_{K,N}=\sum_{i=1}^{K}W_i C_i^{(N)}.
$$

Here is a finite formula for its law. Enumerate all maps $j_i\in\{i+1,\ldots,N,\infty\}$ for $1\le i\le N$, with $\infty$ meaning a root of its own component. For each such forest define

$$
 d_j=\#\{i<j:j_i=j\},\qquad
 e_j=\#\{i<j:j_i>j\}.
$$

Conditionally on $(\xi_i)$, its probability is $\prod_{j=1}^N \xi_j^{d_j}(1-\xi_j)^{e_j}$, counting successful and unsuccessful parent searches at each column. Its unconditional probability is therefore

$$
 p_F=\prod_{j=1}^N\frac{\mathrm B(a+d_j,b+e_j)}{\mathrm B(a,b)}.
 \tag{2}
$$

Given $F$, the $\xi_j$ are independent $\mathrm{Beta}(a+d_j,b+e_j)$ variables, by factorization of their conditional density. Given the forest and these variables, the root signs are independent and fair. Thus every expectation involving $X_{K,N}$ is a finite sum of beta integrals and does not depend on unknown stationary quantities.

Couple the finite forest to the first $N$ vertices of the infinite tree. Give the finite component containing vertex 1 the same root sign as in the infinite tree, and give the other roots fresh independent fair signs. This has the stated finite law because, even conditional on the entire infinite environment, the first root sign is fair and independent of the fresh signs. If all $1,\ldots,K$ belong to the same finite component, their colors match the infinite coloring. The previous pairwise coalescence bound and a union bound give

$$
 \Pr(\text{some color of the first $K$ differs})
 \le(K-1)(1-\lambda)^{N-K}.
$$

On the complementary event, $0\le X-X_{K,N}\le R_K$. For $0<\eta\le1$, set $q_\eta=\mathrm B(a,b+\eta)/\mathrm B(a,b)<1$. Since both variables are in $[0,1]$,

$$
 \mathbb E|X-X_{K,N}|^\eta
 \le q_\eta^K+(K-1)(1-\lambda)^{N-K}.
 \tag{3}
$$


## The density and its error bound

Write $V=1-\xi$ for the complementary movement proportion, with density

$$
 g(v)=\frac{v^{b-1}(1-v)^{a-1}}{\mathrm B(a,b)}
 \quad(0<v<1),
$$

and $g=0$ outside that interval. Let $P_x$ denote the one-step distribution from $x$. It has a Lebesgue density

$$
 k(x,y)=
 \begin{cases}
  g(y/x),&0<y<x,\\
  g((1-y)/(1-x)),&x<y<1,\\
  0,&\text{otherwise}.
 \end{cases}
 \tag{4}
$$

Indeed the respective direction probabilities $x,1-x$ cancel the dilation factors in the densities. At $x=0$ or $x=1$ only the nonempty branch is used. Values at $y=x$ are immaterial.

Set

$$
 \rho_{K,N}(y)=\mathbb E k(X_{K,N},y).
 \tag{5}
$$

More explicitly, let $r(F)$ be the number of roots of $F$. For each forest and each of its $2^{r(F)}$ root colorings, let $c_1,\ldots,c_K$ be the induced colors. Multiply the integral

$$
 \int_{(0,1)^N}
 k\left(\sum_{i=1}^K c_i u_i\prod_{j<i}(1-u_j),y\right)
 \prod_{j=1}^N
 \frac{u_j^{a+d_j-1}(1-u_j)^{b+e_j-1}}
      {\mathrm B(a+d_j,b+e_j)}\,du_1\cdots du_N
$$

by $p_F/2^{r(F)}$ and sum over all forests and root colorings. This is formula (5). Tonelli's theorem gives integral one for each such density, allowing singularities at sets of measure zero.

**Theorem.** The invariant law (1) has a Lebesgue density $\rho$. For $\eta=\min(1,a,b)$, define

$$
 C=\frac{2^{(1-a)_+}\max(1,1/b)+
           2^{(1-b)_+}\max(1,1/a)}{\mathrm B(a,b)}
$$

where $t_+=\max(t,0)$. Then

$$
 \|\rho-\rho_{K,N}\|_{L^1(0,1)}
 \le 2(2C+1)\bigl[q_\eta^K+(K-1)(1-\lambda)^{N-K}\bigr].
 \tag{6}
$$

In particular, choosing $K=\lfloor N/2\rfloor$ for $N\ge2$ yields geometrically convergent finite-integral approximations.


First we bound the change in the law of $V$ under dilations. For $0<r<1$, the ratio of the density of $rV$ to that of $V$, on $0<v<r$, is

$$
 r^{-b}\left(\frac{1-v/r}{1-v}\right)^{a-1}.
$$

If $a>1$, this decreases from $r^{-b}>1$ to zero. If $a=1$ the ratio is constant greater than one; if $a<1$ it stays greater than one. Outside $(0,r)$ the density of $rV$ is zero. In all cases the density difference is positive before a single crossing and negative after it. Thus total variation, defined as the supremum of probability differences on measurable events, equals

$$
 \sup_v [F_V(v/r)-F_V(v)],
$$

where $F_V$ is the distribution function extended by zero or one outside $[0,1]$. This is bounded by the maximum beta mass of an interval of length $1-r$: for $0\le v\le r$, the interval $[v,v/r]$ has that maximum length, and for $r\le v\le1$ the interval is $[v,1]$.

For any interval of length $\delta\le1$ in $(0,1/2)$, the factor $(1-v)^{a-1}$ is at most $2^{(1-a)_+}$, while the integral of $v^{b-1}$ is at most $\max(1,1/b)\delta^{\min(1,b)}$. For $b<1$ this follows by placing the interval next to zero; for $b\ge1$ the integrand is at most one. Reflecting gives the corresponding bound in $(1/2,1)$. Combining the halves proves, also at $r=1$,

$$
 \operatorname{TV}(\mathcal L(V),\mathcal L(rV))\le C(1-r)^\eta.
 \tag{7}
$$


For $0\le x\le z\le1$, let $Q_s$ and $H_s$ be the laws of $sV$ and $1-(1-s)V$, respectively. These may be point masses at the endpoints. Put $h=z-x$. The transition mixture gives

$$
 P_x-P_z=x(Q_x-Q_z)+(1-z)(H_x-H_z)+h(H_x-Q_z).
$$

If $x>0$, the first term has total variation at most $xC(h/z)^\eta\le Ch^\eta$, by (7); if $x=0$ it vanishes. The reflected estimate gives the same bound on the second term, which vanishes when $z=1$. The last term has total variation at most $h\le h^\eta$. Therefore

$$
 \operatorname{TV}(P_x,P_z)\le(2C+1)|x-z|^\eta.
$$

By invariance, $\rho(y)=\mathbb E k(X,y)$ is a density of $X$. Mixtures of $P_X,P_{X_{K,N}}$ under the coupling satisfy the same expected total variation bound, by taking the supremum over measurable events after expectation. Total variation between densities is half their $L^1$ distance, so (3) proves (6).

## When is the stationary law beta?

Global sign reversal preserves the tree law, so $X$ is symmetric about $1/2$. A beta stationary law must consequently have the form $\mathrm{Beta}(c,c)$. Let $T=2X-1$, with $m_2=\mathbb E T^2$, $m_4=\mathbb E T^4$. The transformed transition is $T'=(1-\xi)T+\xi S$ where $S\in\{-1,1\}$, $\mathbb E[S\mid T]=-T$, and $\xi$ is independent of $T,S$. The second moment equation is

$$
 m_2=\bigl(\mathbb E(1-\xi)^2-2\mathbb E[\xi(1-\xi)]\bigr)m_2+\mathbb E\xi^2.
$$

Writing $(s)_k=s(s+1)\cdots(s+k-1)$ with $(s)_0=1$, beta moments satisfy $\mathbb E[\xi^i(1-\xi)^j]=(a)_i(b)_j/(a+b)_{i+j}$. Hence $m_2=(a+1)/(a+4b+1)$, as also follows from ([Pacheco-González (2009)](https://doi.org/10.1016/j.spl.2009.07.013), Eq. (5) of the author manuscript). For a symmetric beta law, $m_2=1/(2c+1)$, forcing $c=2b/(a+1)$, the shape proposed for moment matching in the source. Its fourth centered moment would be

$$
 t_4=\frac3{(2c+1)(2c+3)}
 =\frac{3(a+1)^2}{(a+4b+1)(3a+4b+3)}.
$$

Expanding $\mathbb E (T')^4$ and using $S^2=1$ gives

$$
 Dm_4=B_4m_2+(a)_4,
 \quad D=(a+b)_4-(b)_4+4a(b)_3,\quad
 B_4=6(a)_2(b)_2-4(a)_3 b.
$$

Substitution and expansion give

$$
 B_4m_2+(a)_4-Dt_4=
 -\frac{8ab(a-1)(a+1)(a^2+a+2b)}
 {(a+4b+1)(3a+4b+3)}.
$$

For $a,b>0$, the right side vanishes exactly at $a=1$. Since $D>0$, this excludes every other beta shape. When $a=1$, the source's Proposition 7 proves $\mathrm{Beta}(b,b)$, so the characterization is exact.

## Related Work

Pacheco-González ([Pacheco-González (2009)](https://doi.org/10.1016/j.spl.2009.07.013)) already obtained all moment recursions, the first two moments, ergodicity and the beta law at $a=1$. McKinlay and Borovkov ([McKinlay–Borovkov (2016)](https://arxiv.org/abs/1412.1278v1)) prove ergodicity for broader left and right movement distributions. Their Theorem 2 gives closed-form stationary densities when the first beta shape is one, and their introduction (p. 2 of [arXiv:1412.1278v1](https://arxiv.org/abs/1412.1278v1)) describes numerical computation for positive integer first shape parameters via a two-point boundary value problem. This addresses an important part of the 2009 question and is not new here. Their formulas and the uniform-movement density of Ramli and Leng ([Ramli–Leng (2010)](https://doi.org/10.1239/aap/1293113147)) do not give the present independent-variable representation for arbitrary shape parameters. McKinlay ([McKinlay (2017)](https://arxiv.org/abs/1508.00600v1)) considers iterated affine random maps independent of the state, and Nguyen and Volkov ([Nguyen–Volkov (2020)](https://arxiv.org/abs/1709.00174v3)) study related simplex walks and special Dirichlet laws. Neither is the arbitrary-beta chain treated here. Backward ancestry and alternating colors have classical precedents in graphical antivoter duality ([Aldous–Fill (2002)](https://www.stat.berkeley.edu/~aldous/RWG/book.html), Chapter 14.4).

The specific beta-weight tree construction and certified finite-integral density above are the contribution of this note. A literature and public-catalogue search including work from 2025 onward found no exact prior for this representation. McKinlay's 2015 thesis was identified but its full text was not recovered; no absolute priority claim is made. The result is a constructive analytic description of the distribution, not an elementary closed-form density. No other question in Section 5 is claimed.

## AI Usage
OpenAI Dot developed the ancestral-tree representation, convergence estimate and beta-law characterization, and prepared the exposition.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematical proof, the exact primary question and the scoped priority comparison. No human peer review or proof-assistant verification is claimed.
