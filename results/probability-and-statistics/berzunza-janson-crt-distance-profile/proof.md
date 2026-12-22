# Original questions

Let $\Lambda_e(x)$ be the conditional density of the distance between two independent mass-sampled points in the tree coded by the standard Brownian excursion $e$. Berzunza Ojeda and Janson established Hölder regularity below order one and an almost-everywhere derivative (Berzunza Ojeda and Janson 2020, 2022). They asked:

> Is $\Lambda_e$ Lipschitz, with a right derivative at zero and a continuous derivative on $[0,\infty)$? Is its derivative Hölder continuous of every order less than $1/2$? What is the law of $\Lambda_e(x)$ for fixed $x>0$? *[Berzunza Ojeda and Janson, Problem 15.12 (2020)](https://arxiv.org/pdf/2009.00572v1#page=40); [Problem 1.6](https://arxiv.org/pdf/2009.00572v1#page=3)*

The answers to all the regularity questions are affirmative. The law at a fixed point is specified by the entire transform below, not by an elementary density.

# Paired lengths in the reduced tree

Work first in Aldous’s metric coded by $2e$ and denote the profile by $F$, so $\Lambda_e(x)=2F(2x)$. For $k\ge2$ take $2k$ independent mass-sampled leaves, paired $(1,2),\ldots,(2k-1,2k)$. Aldous’s reduced-tree law (Aldous 1993, (34)) gives, for each unrooted binary labeled shape $\tau$, edge-length density $\psi(s)=s e^{-s^2/2}$, where $s$ is their sum. The density includes the probability of the shape; no uniform-shape multiplier is needed.

Write $\ell$ for the $2k-3$ internal lengths and $S=\sum\ell$. Let $d_i=d_i(\ell)$ be the length of the internal path between the two branchpoints adjacent to the pendant leaves of pair $i$; it is zero when those branchpoints coincide. Each distance is $d_i+a_i+b_i$, with $a_i,b_i$ its own pendant lengths. Integrating them with $a_i+b_i=x_i-d_i$ gives the length factor $r_i=(x_i-d_i)_+$ and unit Jacobian. Thus the joint moment formula is $$
 M_k(\mathbf x):=\mathbb E\prod_{i=1}^k F(x_i)
    =\sum_\tau\int_{\ell\ge0}
       \left(\prod_i r_i\right)\psi(S+\sum_i r_i)\,d\ell .$$ For $k=1$, $M_1(x)=x e^{-x^2/2}$. To justify the pointwise identity, first apply the joint density calculation to interval averages of $F$, using independence conditional on the tree. The right side of (1) is continuous and bounded on compact boxes by Gaussian domination. The interval averages converge almost surely, by the known continuity of $F$; applying the bounded joint density formula for $2k$ pairs to their squared products gives uniform integrability.

# Regularity from the internal paths

Let $G_k=\partial_{x_1}\cdots\partial_{x_k}M_k$, in the sense that integration over a box gives the rectangular increment of $M_k$. It has a continuous version on $[0,\infty)^k$: $$\begin{aligned}
 G_k(\mathbf x)
  &=\sum_\tau\int_{\ell\ge0}
     \left(\prod_{i=1}^k 1_{\{x_i\ge d_i\}}\right)
     U(\mathbf x,\ell)\,d\ell, \\
 U(\mathbf x,\ell)
  &=\sum_{A\subseteq[k]}\psi^{(|A|)}(L)
                       \prod_{i\in A}(x_i-d_i),
       \qquad L=S+\sum_i(x_i-d_i). 
\end{aligned}$$ Indeed, in each $x_i$ the first derivative either acts on $r_i$ or on $\psi$. Each variable is differentiated once, so no derivative of its own indicator is taken. Applying the one-variable fundamental theorem repeatedly gives the box identity. On the allowed region $L\ge S$, all the needed derivatives of $\psi$ are bounded by constants times $e^{-S^2/4}$. A nonempty internal path has a zero-measure level set $d_i=x_i$ in $\ell$, while $d_i=0$ gives an indicator identically one on the half-line. Dominated convergence therefore gives continuity up to the boundary.

We claim that rectangular differences of $G_k$ over intervals $[x_i,x_i+h]\subset[0,R]$ of common length $h\le1$ satisfy $$
        |\Delta_1\cdots\Delta_kG_k|\le C_{k,R}h^{k/2}.$$ In (2) use the discrete product rule $$\Delta_i(I_i U)
      = (\Delta_i I_i) U|_{x_i+h}+I_i|_{x_i}\,\Delta_i U .$$ For a set $J$ of crossed indicators this gives simultaneous slabs $x_i<d_i\le x_i+h$, $i\in J$, and the other $k-|J|$ differences give $h^{k-|J|}$ by smoothness. The upper evaluation in a crossed coordinate, and the lower indicator in each smooth coordinate, keep all interpolated points in the allowed region $x_i\ge d_i$. Thus the smooth bound includes the integrable factor $C_{k,R}e^{-S^2/4}$.

The incidence matrix of the internal paths indexed by $J$ has rank at least $|J|/2$. Over $\mathbb F_2$, the edge boundary map sends each row to the two endpoints of its path. Every crossed path is nonempty. The corresponding endpoint multigraph has maximum degree two, because every endpoint uses a different pendant leaf and a branchpoint can meet at most two pendant leaves in a binary tree with at least four leaves. Its connected components are paths and cycles, including cycles of two parallel edges. A path with $b$ edges has incidence rank $b$; a cycle has rank $b-1\ge b/2$. Real rank is at least the binary rank, as a nonzero binary minor has odd integer determinant.

Selecting independent rows and pivot columns, the slab volume in those $r$ pivot coordinates is at most $h^r$ for fixed other lengths: the absolute determinant is at least one. Discarding the pivot lengths from $S$ gives an integrable Gaussian in the remaining lengths. Therefore each term is $O(h^{k-|J|+r})=O(h^{k/2})$, proving (3).

#### Identifying the derivative.

For $\delta>0$, put $D_\delta(x)=(F(x+\delta)-F(x))/\delta$. The box identity and continuity of $G_2$ show that $D_\delta(x)$ is Cauchy in $L^2$ as $\delta\downarrow0$. Let $D(x)$ be the limit. For $k=2m$, expand $(D_\delta(y)-D_\delta(x))^k$. Its expectation is an average of $\Delta_1\cdots\Delta_kG_k$ with intervals $[x+u_i,y+u_i]$, $0\le u_i\le\delta$. The uniform bound (3) and Fatou’s lemma give $\mathbb E|D(y)-D(x)|^{2m}\le C_{m,R}|y-x|^m$. Kolmogorov’s theorem with arbitrarily large $m$ gives a continuous, jointly measurable modification of $D$, locally Hölder of each order below $1/2$.

Dominated convergence in $\int_0^y\mathbb E|D_\delta(t)-D(t)|\,dt$ follows from the pointwise $L^2$ limits and the uniform compact $L^2$ bound supplied by $G_2$. Meanwhile, $$\int_0^y D_\delta(t)\,dt=
   \frac1\delta\int_y^{y+\delta}F(t)\,dt
   -\frac1\delta\int_0^\delta F(t)\,dt
      \longrightarrow F(y)-F(0)
 \quad\text{a.s.}$$ Hence $F(y)-F(0)=\int_0^y D(t)\,dt$, first simultaneously for rational $y$ then for all $y$ by continuity. Thus $D$ is the actual derivative, with the right interpretation at zero. It vanishes past the finite random diameter, so it is bounded and globally Hölder on the half-line, and $F$ is Lipschitz.

In the four-leaf case the split $(12)|(34)$ contributes $xy e^{-(x+y)^2/2}$ in (1); each of the other two splits contributes $$\int_0^{\min(x,y)}
        (x-z)(y-z)\psi(x+y-z)\,dz .$$ At $y=x\downarrow0$ the latter terms are $O(x^4)$. Together with $M_1$ this gives $\mathbb E[(F(x)/x-1)^2]=O(x^2)$; hence $D(0)=1$. Rescaling gives $\Lambda_e'(0+)=4$. The zero extension to negative $x$ still has no two-sided derivative.

# The one-point law

Formula (1) gives a finite integral for each moment. To bound it uniformly in $x_i$, eliminate just one pendant length per pair using its distance equation. The remaining $j=3k-3$ positive lengths are integrated over the region where each eliminated length is nonnegative. The total length is at least their sum $s$. Each shape’s integral is therefore bounded by $$C\int_{\mathbb R_+^j}e^{-s^2/4}\,d\ell
      =C\,\frac{2^{j-1}\Gamma(j/2)}{(j-1)!}.$$ There are $(4k-5)!!$ shapes, by adding the leaves one by one and subdividing an existing edge at each addition. Stirling’s formula gives $M_k(x,\ldots,x)\le(C\sqrt k)^k$. In particular, for $z\in\mathbb C$, $$
   \mathbb E e^{z\Lambda_e(x)}
       =\sum_{k\ge0}\frac{(2z)^k}{k!}\,M_k(2x,\ldots,2x),
       \qquad M_0=1 .$$ The series converges absolutely everywhere and uniquely specifies the law. It also recovers the CDF at atoms. For instance, let $Y=e^{-\Lambda_e(x)}$ and conditionally draw $B_m\sim\mathrm{Binomial}(m,Y)$. For $u\in[0,1]$, $\Pr(B_m\ge\lceil mu-m^{2/3}\rceil)\to\Pr(Y\ge u)$ by Chebyshev and dominated convergence. Each such probability is a finite linear combination of the moments of $Y$, obtained from (4) at the nonpositive integers.

# Related work and scope

Aldous’s reduced-tree density is the probabilistic input. Berzunza Ojeda and Janson identified the continuous profile and established the preceding weak-derivative and Hölder results (Berzunza Ojeda and Janson 2020, 2022). Here the paired pendant integrations isolate the nonsmooth factors, and the rank of the internal paths controls their simultaneous crossings. We make no claim at derivative Hölder order $1/2$ or about the finite-tree bounds posed separately in their paper.

# AI Usage

An OpenAI research agent derived the paired-distance integrals, the path-rank crossing estimate and the resulting derivative and moment-transform proofs. It also checked the cited source statements and prepared this note.

# AI Reviewers

An independent OpenAI research agent audited all four regularity answers and the one-point transform, including the reduced-tree normalization, slab rank, derivative identification and CDF formula.





Aldous, David. 1993. “The Continuum Random Tree III.” *The Annals of Probability* 21 (1): 248–89. <https://doi.org/10.1214/aop/1176989406>.





Berzunza Ojeda, Gabriel, and Svante Janson. 2020. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” <https://arxiv.org/abs/2009.00572v1>. <https://arxiv.org/abs/2009.00572v1>.





———. 2022. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” *Combinatorics, Probability and Computing* 31 (3): 368–410. <https://doi.org/10.1017/S0963548321000304>.




