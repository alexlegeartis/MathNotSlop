# Small-area Poisson–Voronoi cells and their extreme law (2013)

## Historical questions and notation

Let $X$ be a planar Poisson process of intensity one, $W_\rho=[0,\sqrt\rho]^2$, and $C_X(x)$ the Voronoi cell of $x$. Let $A,N$ denote the area and number of vertices of the typical Palm cell $C_{X\cup\{0\}}(0)$. For $k\ge3$, let $B_k$ be the ordered $k$-tuples of additional nuclei whose cell at zero is bounded, has $k$ vertices and area less than $1$; $I_k$ denotes its $2k$-dimensional Lebesgue measure. Question 1 of (Chenavier 2013, 112) asks

> *"Is it true that the integrals $I_k,k\ge4$ are finite?"*
>
> [Original question, 2013](https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf#page=112)

and whether $\sum I_k v^k$ converges for sufficiently small $v$. Conjecture 1 (p. 113) asserts the Weibull limit $$\Pr\{(I_3/6)^{1/3}\rho^{1/3}
            \min_{x\in X\cap W_\rho}|C_X(x)|\ge t\}\to e^{-t^3}$$ at fixed $t\ge0$, and that every minimizing cell is triangular with high probability. Here the displayed arrow in the source is read as $\rho\to\infty$, consistent with its normalization. Question 2 asks for a local-pair estimate with the small-cell threshold $v_\rho=(6/I_3)^{1/3}t\rho^{-1/3}$. The printed $+\tfrac13$ exponent contradicts the preceding extreme normalization; we address both readings below.

## A deterministic integral bound

A deterministic bounded $k$-vertex cell $K$ has the description $$K=\bigcap_{i=1}^k\{z:\langle z,y_i\rangle\le |y_i|^2/2\}.$$ All $k$ inequalities are active except a null set of degeneracies. Every active neighbor satisfies $|y_i|\le2R_{\max}$, where $R_{\max}=\max_{z\in K}|z|$, by equality at an edge point. Suppose $|K|<1$, $R\le R_{\max}<2R$, with $R\ge8$. Pick a farthest point $x$ of length $L$, and use coordinates $(s,u)$ parallel and perpendicular to $x$. The triangle with vertices $0,x,z$ shows that $|u(z)|\le 2/R=w$ for all $z\in K$. The opposite perpendicular rays through $x/2$ meet two distinct supporting neighbors $y_\pm$. Writing $d=|y|$ for either one, equality at the exit and feasibility of $x$ give $$d^2/2=(L/2)y_s+u y_u,\qquad Ly_s\le d^2/2.$$ Since $|u|\le w$, these imply $d\le4w$ and $|y_s|/d\le6w/L\le12/R^2$. Their perpendicular components have opposite signs. Thus the pair lies in disks of radius $8/R$, with angular difference from antipodality $O(R^{-2})$. For two fixed indices the Lebesgue volume of possibilities is $O(R^{-6})$. Fix coordinates $(s',u')$ with $u'$ parallel to the first chosen neighbor. The rotation of axes implies $|s'|\le2R,\ |u'|\le C_0/R=w'$ throughout $K$, for an absolute constant $C_0$. Consider another active neighbor of length $d$ in direction $\theta$, with $\sigma=\mathrm{sgn}(\cos\theta)\ne0$. Let $h_\sigma=\max_{z\in K}\sigma s'(z)$. Equality on its edge and inequality at an extreme point yield $$\left|\frac d{2|\cos\theta|}-h_\sigma\right|
 \le w'|\tan\theta|.$$ Both signs occur since $K$ is bounded. For each sign select an anchor with smallest $|\tan\theta|$, and let $a_\sigma$ be its length divided by $2|\cos\theta|$. Every other neighbor in the same sign then satisfies $$|d-2a_\sigma|\cos\theta||\le4w'|\sin\theta|.$$ This confines $d\in[0,4R]$ to an interval of length at most $8w'$, giving polar area $O(Rw')=O(1)$, uniformly in the two chosen anchors. Zero horizontal projections of the remaining neighbors form a null set conditional on the first neighbor. The two anchors may include a previously chosen near neighbor; at most two new free neighbors cost $O(R^4)$. Summing over at most $k^4$ choices of indices, the shell volume is bounded by $k^4C^k R^{-2}$. The bounded-radius part is contained in a Cartesian product of disks of radius $16$, and dyadic summation gives $$I_k\le k^4 C_1^k.$$ This proves both parts of Question 1. By the flower formula (Chenavier 2013, Eq. (4.1.2)), $$\Pr(A<v,N=k)=\frac{v^k}{k!}
      \int_{B_k}\exp(-v|\mathcal F(K)|)\,d\mathbf y .$$ The $k=3$ integral tends to $I_3$ by dominated convergence, and the sum for $k\ge4$ is $O(v^4)$ by our bound. Hence $\Pr(A<v)\sim I_3v^3/6$ and the conditional probability of a triangle tends to one. In particular $I_3>0$ by an open neighborhood of an equilateral triple yielding area below one.

## Uniform large-radius tail

If a Palm cell has area $<v$ and $R\le R_{\max}<2R$, then the same triangle bound gives width at most $4v/R$. The two opposite perpendicular rays now through the origin give two different active neighbors within radius $4v/R$. There is also a third active neighbor within $4R$. The expected ordered witness triples, by Mecke's formula, are at most $C(v/R)^4R^2=Cv^4/R^2$ for $R\ge\sqrt v$. Summing the dyadic shells starting at $K_0\sqrt v$ gives $$\Pr^0(A<v,R_{\max}\ge K_0\sqrt v)\le Cv^3/K_0^2
 \qquad(K_0\ge1).$$ In particular this controls all small cells in a region of area $M$ by $CMv^3/K_0^2$ in expected count.

## Poisson limit of rare quadruples

Fix $t>0$, $v=(6/I_3)^{1/3}t\rho^{-1/3}$ and $K_0\ge1$. Count triples of unordered neighbors of a distinguished nucleus $x\in X\cap W_\rho$ for which the cell defined by just those four points is triangular, of area $<v$ and radius $\le K_0\sqrt v$. Call this number $Z$. Define $I_{3,K_0}$ as $I_3$ restricted to radius at most $K_0$. Mecke and scaling give $\mathbb EZ=\rho v^3 I_{3,K_0}/6$. One four-point set can qualify for at most one center, since a bounded triangular cell requires the nucleus to be strictly inside the triangle of the other three. For factorial moment $\ell$, the disjoint-quadruple terms factor exactly as $(\mathbb EZ)^\ell$, by the Mecke formula, since the defining predicate only uses those four points. For an overlapping pattern, link quadruples sharing a point; if there are $c$ connected components and $m$ distinct points, then $m\ge4c+1$: a component with two different quadruples uses at least five points. In each component anchor a distinguished center in the window; all other coordinates are within $O_{\ell,K_0}(\sqrt v)$ of it. The integral is $O_{\ell,K_0}(\rho^c v^{m-c})=o(1)$. There are finitely many patterns at fixed $\ell$. Hence all factorial moments converge to those of $\mathrm{Poi}(t^3 I_{3,K_0}/I_3)$, proving convergence in law. With probability tending to one, no nucleus in the window has four or more other points within $2K_0\sqrt v$ (the expected count is $O_{K_0}(\rho v^4)=o(1)$). On this event all small actual cells of radius at most $K_0\sqrt v$ have exactly three active neighbors and are counted by $Z$. Conversely every witness triangle is the actual cell, since a point beyond $2K_0\sqrt v$ cannot cut the cell of radius at most $K_0\sqrt v$. By the tail bound the expected number missed by this cutoff is $O(t^3/K_0^2)$. Let $\rho\to\infty$, then $K_0\to\infty$, using $I_{3,K_0}\uparrow I_3$. The total count of cells of area $<v$ converges in law to $\mathrm{Poi}(t^3)$, giving the desired Weibull survival. The case $t=0$ is immediate (empty-window minimum is infinity). Taking first a large fixed $t$ and then a large $K_0$ shows that all sufficiently small cells in the window are triangular with high probability and at least one is below that threshold. Thus all minimizing cells in the window are triangular.

## Absence of area ties

Almost surely Poisson nuclei are in general position; all cells are bounded and their straight-line Delaunay graph is planar. Any two nuclei $x,y$ have an exclusive active neighbor among their two neighbor lists, other than $x,y$. Otherwise their remaining common neighbors form a set $S$ and $x,y$ are both interior points of $\operatorname{conv}(S\cup
\{x,y\})$, since each bounded cell surrounds its center. The convex hull has at least three vertices in $S$. But the embedded $K_{2,|S|}$ subgraph has all faces of length four by Euler's formula and bipartiteness, hence at most two vertices of $S$ on its outer face. This contradicts the hull vertices being on the outer face. Fix $x,y$ and other nuclei apart from an exclusive neighbor $z$ of $x$. At any nondegenerate configuration where $z$ is active for $x$ and not for $y$, varying $z$ radially from $x$ moves its supporting edge strictly, making the area of $x$'s cell locally strictly increasing with radius. The cell of $y$ does not change locally: the constraint is strictly redundant, as equality at a vertex would entail cocircularity. Thus equality of areas at such configurations is locally isolated on every ray. Polar Fubini and the three-point Mecke formula give zero probability of any such tie over all triples. This also establishes the source's literal global reading of the triangular-minimum assertion.

## Local pairs

Let $D=C_\rho$ be the source's local square of area $M=O(\log^2\rho)$. Put $L=\log^3\rho$ and $r_0=L\sqrt v$. We bound the expected ordered pair count of different nuclei in $D$ with both cells of area $<v$. If at least one cell has radius $\ge r_0$, use the dyadic three-neighbor witness above and count the second nucleus either among its three witnesses or as an additional point in $D$. Mecke gives total at most $CM(M+3)v^3/L^2$. If both radii are $<r_0$ and the centers are separated by more than $4r_0$, each needs three neighbors in disjoint balls of radius $2r_0$. Two-point Palm independence gives bound $CM^2r_0^{12}$. If the centers are within $4r_0$, both bounded cells are defined by neighbors in $B(x,6r_0)$. There must be at least three other points: with just two others both centers would be inside the convex hull of the other three of a common four-point set, which is impossible. The probability is $O(r_0^6)$ under two-point Palm, and the partner has area $O(r_0^2)$, giving $CMr_0^8$. Together the bounds are $$C\left(M(M+3)v^3/L^2+M^2L^{12}v^6+ML^8v^4\right).$$ Multiplication by $\rho/\log\rho$ sends every term to zero. This proves Question 2 with the intended negative exponent. With the literal positive exponent the threshold instead tends to infinity for fixed $t>0$; under two-point Palm, both cell areas are finite almost surely. Restrict pairs to displacements in a fixed annulus and centers away from the square boundary. Dominated convergence gives an expected pair count of order at least $M$, and the printed criterion diverges.

## Related work

Chenavier (Chenavier 2013) proves the triangular integral asymptotic and proposes using general extreme theory. The small-area Delaunay-triangle limit in (Chenavier 2014) is not the Voronoi-cell area question. Compound Poisson results for the distinct minimum-angle problem (Chenavier and Otto 2025) and later maximum-degree results are not claimed here. The active-neighbor bound and four-point rare-cluster argument establish the specified small-area questions without an aspect-ratio assumption. Mecke and Poisson moment identities are classical (Last and Penrose 2017). No closed form for $I_3$ or absolute priority is claimed.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including thin-cell geometry, radial bands, uniform dyadic tail, factorial-moment overlap, local-pair bounds and the no-ties argument. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-chen .csl-entry}
Chenavier, Nicolas. 2013. "[Valeurs extr[ê]{.nocase}mes de mosa[ı̈]{.nocase}ques al[é]{.nocase}atoires]{.nocase}." PhD thesis, Université de Rouen. <https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf>.
:::

::: {#ref-gen .csl-entry}
---------. 2014. "[A general study of extremes of stationary tessellations with applications]{.nocase}." *Stochastic Processes and Their Applications*. <https://arxiv.org/abs/1310.5675>.
:::

::: {#ref-co .csl-entry}
Chenavier, Nicolas, and Moritz Otto. 2025. "[Compound Poisson process approximation under beta-mixing and stabilization]{.nocase}." *Annals of Applied Probability* 35: 2544--69. <https://doi.org/10.1214/25-AAP2180>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-lp .csl-entry}
Last, Günter, and Mathew Penrose. 2017. *[Lectures on the Poisson Process]{.nocase}*. Cambridge University Press.
:::
:::
