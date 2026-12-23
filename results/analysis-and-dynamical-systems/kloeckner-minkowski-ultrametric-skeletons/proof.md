# The question

The nonlinear Dvoretzky theorem of Mendel and Naor finds, inside any compact metric space, a subset retaining a prescribed fraction of its Hausdorff dimension that embeds with controlled distortion in an ultrametric space (Mendel and Naor 2013, Theorem 1.4). In 2013, Kloeckner (Kloeckner 2015, end of §5.3 in v1; end of §7.2 in v2) wrote:

> *we do not know whether there is an Ultrametric Skeleton Theorem with respect to Minkowski dimension*

The question does not specify upper or lower Minkowski dimension. Both are defined by the growth exponent of the largest cardinality $P_r(E)$ of an $r$-separated subset: take the upper or lower limit, respectively, of $\log P_r(E)/\log(1/r)$ as $r\downarrow0$. This gives the usual box dimensions, denoted $\overline{\dim}_{B}$ and $\underline{\dim}_{B}$. Their common value when they agree is the box dimension.



**Theorem 1**. *Let $X$ be a nonempty compact metric space, and $0<\varepsilon<1$.*

1.  *Some countable compact $S\subset X$ has $\overline{\dim}_B S\ge(1-\varepsilon)\overline{\dim}_B X$ and admits a bi-Lipschitz embedding in an ultrametric space with distortion at most $C/\varepsilon$, for a universal $C$.*

2.  *There exists a compact Cantor metric space $X_0$ with $\underline{\dim}_B X_0=\overline{\dim}_B X_0=1$ such that every subset of $X_0$ bi-Lipschitz embeddable in an ultrametric space has lower box dimension zero.*



Thus the failure for lower dimension persists even when the box dimension of the original space exists. We do not address a classification for other notions of dimension.

# A countable skeleton for upper box dimension

Put $D=\overline{\dim}_BX$. If $D=0$, a point suffices. Normalize $\operatorname{diam}X\le1$. There is an $x\in X$ for which every neighbourhood has upper box dimension $D$: otherwise compactness gives a finite cover by neighbourhoods of smaller dimension, whereas the upper box dimension of a finite union is the maximum of the individual dimensions. The argument works also for $D=\infty$.

Choose $0<s_j<D$ tending increasingly to $D$. Given a ball $B(x,\delta_j)$, for arbitrarily small $r_j<2^{-j}$ it contains an $r_j$-separated set with at least $r_j^{-s_j}$ points. Discard points in $B(x,r_j/3)$, losing at most one. Among the $O(1+\log(1/r_j))$ dyadic shells needed for the remaining distances to $x$, one shell $[R_j,2R_j)$ contains $m_j$ points, where, taking $r_j$ sufficiently small, $$\log m_j\ \ge\ (s_j-1/j)\log(1/r_j).$$ The finite metric Ramsey theorem (Mendel and Naor 2013, Theorem 1.2) gives a subset $S_j$ of these points, of size at least $m_j^{1-\varepsilon}$, with an ultrametric $\sigma_j$ satisfying $d\le \sigma_j\le(C_0/\varepsilon)d$. Cap $\sigma_j$ at $4R_j$; it remains ultrametric and still dominates $d$ because $S_j$ has diameter at most $4R_j$. Repeat in a ball of radius $\delta_{j+1}<R_j/8$, so $R_{j+1}<R_j/8$.

Set $S=\{x\}\cup\bigcup_j S_j$. The finite blocks tend to $x$, so $S$ is countable and compact. On $S_j$ keep its capped ultrametric; declare the distance from any of its points to $x$ or any later block to be $4R_j$. This defines an ultrametric because the diameter of each block is at most its distance to the tail. The original distances across that cut lie in $[R_j-2R_{j+1},\,2R_j+2R_{j+1}]\subset [R_j/2,4R_j]$. Hence the distortion is at most $\max(8,C_0/\varepsilon)$. Finally $P_{r_j}(S)\ge |S_j|\ge m_j^{1-\varepsilon}$ proves the claimed dimension.

# A Cantor space with no positive lower-dimensional skeleton

Start with the ultrametric Cantor space $(K,u)$ of Kloeckner (Kloeckner 2015, Proposition 7.1). Its box dimension is one, and every proper closed subset has lower box dimension zero. The space itself is ultrametric, so one further step is essential. In Kloeckner’s breadth-first numbering of the branching vertices, we may normalize $u$ so that rays first separating at vertex $n$ are at distance $h_n=2^{1-n}$. That vertex has $1+2^{n-1}\ge n+1$ children.

Label the children of each vertex starting at zero. For a ray through $n$ whose child label there is $j$, let $g_n$ be $h_n\min(j,n)$; put $g_n=0$ on rays which miss $n$. Define a new metric on $K$ by $$d(x,y)=\max\{u(x,y),\ \sup_{n\ge1}|g_n(x)-g_n(y)|\}.$$ If $x,y$ separate at $i$, their coordinates before $i$ agree. Since $nh_n$ is nonincreasing, for $x\ne y$ we get $$u(x,y)\le d(x,y)\le i h_i=u(x,y)\big(1+\log_2(1/u(x,y))\big).$$ In particular $d\le C_\alpha u^\alpha$ for every $0<\alpha<1$. The metrics have the same topology. For either box dimension on any subset, covering at corresponding scales bounds its $d$-dimension below by its $u$-dimension and above by its $u$-dimension divided by $\alpha$. Letting $\alpha\uparrow1$ proves equality.

At vertex $n$ take one ray through each child $0,\ldots,n$, choosing only zero-labelled children afterwards. On these rays every coordinate except $g_n$ is constant. The distance between the rays with distinct labels $j,k$ is exactly $h_n|j-k|$. Any ultrametric dominating $d$ on these $n+1$ rays gives the two endpoints distance at least $nh_n$, yet their ultrametric distance is bounded by the largest successive distance. Its distortion is therefore at least $n$. Thus $(K,d)$ does not embed bi-Lipschitz in any ultrametric. If a subset $E$ does embed, its embedding extends with the same two-sided bounds to its closure and the completion of the target, which is still ultrametric. Its closure in $K$ is therefore proper. By the preceding dimension comparison and Kloeckner’s proposition, $\underline{\dim}_B E=0$.

# Related Work

Mendel and Naor (Mendel and Naor 2013, Question 1.11) ask the broader question of which dimension notions support nonlinear Dvoretzky theorems. Malý and Zindulka (Malý and Zindulka 2018) consider packing dimension. This cannot replace upper box dimension here: our positive skeleton is countable and hence has packing dimension zero. The negative construction preserves the box dimensions of the subsets of Kloeckner’s example while changing its ultrametric distortion from one to infinity. No assertion concerning the dimension of a Wasserstein space is needed.

# AI Usage

OpenAI Dot developed the shell construction and the logarithmic metric deformation, checked the original formulations and related work, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the localized covering argument, the shell-gluing constants, the inherited dimension bounds on every subset, and the obstruction from arbitrarily long isometric chains, including the passage to closures. No proof-assistant verification is claimed.





Kloeckner, Benoı̂t R. 2015. “A Geometric Study of Wasserstein Spaces: Ultrametrics.” *Mathematika* 61 (1). <https://doi.org/10.1112/S0025579314000059>.





Malý, Jan, and Ondřej Zindulka. 2018. “Mapping Analytic Sets onto Cubes by Little Lipschitz Functions.” arXiv:1802.08127.





Mendel, Manor, and Assaf Naor. 2013. “Ultrametric Subsets with Large Hausdorff Dimension.” *Inventiones Mathematicae* 192: 1–54. <https://doi.org/10.1007/s00222-012-0402-7>.




