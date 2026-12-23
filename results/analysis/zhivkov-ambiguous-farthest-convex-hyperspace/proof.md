# Question and related work

Let $\mathcal C(X)$ be the complete Hausdorff metric space of nonempty compact convex subsets of a real Banach space $X$, and let $$Q_K(x)=\operatorname*{arg\,max}_{y\in K}\|x-y\|,\qquad
 \mathcal D(X)=\{K:\{x:|Q_K(x)|\ge2\}\text{ is dense in }X\}.$$ Zhivkov (Zhivkov 1995, 3410) observed that the family in question is dense in the hyperspace of convex compacta, asking

> *but whether they form a $G_\delta$ set too is an open question.*

His theorem yields a dense $G_\delta$ of *unrestricted* compact sets simultaneously for all equivalent strictly convex norms. Convexification gives density in $\mathcal C(X)$: closed convex hulls of compact sets are compact in Banach spaces; convexification is Hausdorff nonexpansive; and each original maximizer remains one. This argument alone gives no $G_\delta$ description of the entire family. The prior category theorem of De Blasi and Myjak (De Blasi and Myjak 1995) concerns separable spaces. De Blasi and Zhivkov (De Blasi and Zhivkov 2005) investigate typical bounded closed convex sets and a prescribed separable set of Hilbert-space centers. Ivanov (Ivanov 2010) studies uniqueness of farthest points via Minkowski summands under other hypotheses.



**Theorem 1**. *Assume $\dim X\ge2$.*

1.  *For a fixed strictly convex norm on separable $X$, $\mathcal D(X)$ is dense $G_\delta$. For the inner-product norm the same holds on any Hilbert space.*

2.  *On a nonseparable Hilbert space an equivalent strictly convex norm exists for which $\mathcal D(X)$ is not $G_\delta$.*

3.  *In the plane the family with dense ambiguity for *every* equivalent strictly convex norm is dense and meager, and thus not $G_\delta$.*



Part 2 concerns the exact class, not whether it contains a dense $G_\delta$. It does not answer the separate question on p. 3410 about other nonseparable genericity theorems.

# Certificates for a ball of uniqueness

For $h>0$, call $y$ an inward certificate at $x$ if $y\in Q_K(z)$ where $z=(x+hy)/(1+h)$. Such a $y$ is uniquely farthest at $x$ in any strictly convex norm. Indeed $x-w=h(z-y)+(z-w)$ has norm at most $(1+h)\|z-y\|$ for $w\in K$. Equality requires that the two summands point in the same direction and $\|z-w\|=\|z-y\|$, hence $w=y$. If $z=y$, then $K$ is a singleton. Conversely suppose $Q_K$ is single-valued on an open ball $U$. It is continuous there by compactness of $K$. Fix a smaller closed ball $B_0$ with positive margin in $U$, and choose $s>0$ less than the margin. For each $x\in B_0$ the map $$z\longmapsto (x+hQ_K(z))/(1+h)$$ maps $\overline B(x,s)$ into itself for a single $h=1/k>0$ small enough, since both $B_0$ and $K$ are bounded. Its image is relatively compact, so the Schauder theorem gives a fixed point. Thus every $x\in B_0$ has an inward certificate with the same $h$. For any fixed $B_0,h$ this certificate property is closed in $K$: if $K_j\to K$, fix $x\in B_0$ and take a convergent subsequence $y_j\to y\in K$ of witnesses (the union of the $K_j$ and $K$ has compact closure). Test all $w\in K$ by approximants $w_j\in K_j$; taking limits gives $y\in Q_K((x+hy)/(1+h))$. The subsequence may depend on $x$. In a separable space the complement of $\mathcal D(X)$ is therefore the countable union of these closed classes over a countable base of closed balls with interior and $h=1/k$.

#### The Hilbert case.

For positive rational $M,r,h$ define a class by existence of $\|c\|\le M$ such that for every $\|v\|\le r$ some $y\in K$ satisfies $$\|c+v-y\|^2-\|c+v-w\|^2\ \ge\ h\|y-w\|^2\qquad(w\in K).$$ Its centers have unique farthest points. Conversely a ball of inward certificates gives precisely this bound, since $x=(1+h)z-hy$ implies the left difference at $x$ is $(1+h)(\|z-y\|^2-\|z-w\|^2)+h\|y-w\|^2$. The rational parameters thus exhaust the complement. Each class is closed: pass from bounded $c_j$ to a weakly convergent subsequence, and for fixed $v$ take a further subsequence on which $y_j\to y$ strongly. Test each $w$ by strong approximants. The term $\|c_j+v\|^2$ cancels, so bounded weak convergence of the centers suffices. Density in both positive cases follows from (Zhivkov 1995).

# A norm chosen by a planar set

Let $P=\mathbb R^2$. If $K\subset P$ is a strictly convex compact body with interior, $D=K-K$ is a centrally symmetric strictly convex body since each supporting functional has a unique maximizer in both summands. Let $p_K$ be its gauge. For any exterior point $p$ take a nearest $z\in K$ and $r=p_K(p-z)>0$. Separate the disjoint interiors of $K$ and $p+rD$ at $z$. With the supporting functional oriented toward $p$, its maximizers in $K$ and $D$ are respectively $z$ and $(p-z)/r$. Its unique minimizer $y$ on $K$ therefore satisfies $z-y=(p-z)/r$. Now $p_K(p-w)\le r+1$ for every $w\in K$, since $z-w\in D$. At $y$ equality holds, and strict convexity gives uniqueness. Consequently $K$ cannot belong to the family $\mathcal U$ of planar sets with dense ambiguous loci for every equivalent strictly convex norm. Full-dimensional strictly convex bodies form a dense $G_\delta$ in $\mathcal C(P)$. Having interior is open dense. Having a support face of diameter at least $1/j$ is closed by compactness of the normal circle and Hausdorff convergence. For density, approximate by polygons and replace each defining halfplane by a sufficiently large closed disk internally tangent to its bounding line at a fixed point on that line. Such disks contain any fixed compact subset of the open halfplane for all sufficiently large radii. Their finite intersections thus approximate the polygon and are strictly convex with interior. It follows that $\mathcal U$ is meager, but it is dense by the simultaneous theorem of (Zhivkov 1995) and convexification. The hyperspace is Baire, so $\mathcal U$ is not $G_\delta$.

# One fixed norm containing the planar obstructions

Index by $i\in I$ all full-dimensional strictly convex planar bodies $K_i$. Write $p_i=p_{K_i}$ and choose $\eta_i>0$ with $\eta_i p_i(z)^2\le |z|^2/4$, where $|\cdot|$ is Euclidean. On $X=P\oplus\ell^2(I)$ take $$N(z,t)^2=\|t\|_2^2+
 \max\bigl\{|z|^2,\ \sup_{i\in I}(t_i^2+\eta_i p_i(z)^2)\bigr\}.$$ This is the supremum of the Hilbert norm $N_0$ and the strictly convex norms $N_i=(\|t\|_2^2+t_i^2+\eta_i p_i(z)^2)^{1/2}$; in particular $N_0\le N\le\sqrt2N_0$. The supremum is attained at every vector: above the base term only finitely many coordinates can be within a sufficiently small distance of the supremum, as $t\in\ell^2(I)$. Hence $N$ is strictly convex: if a midpoint of two unit vectors has norm one, an attaining norm there also has equality for those two points of its closed unit ball. Identify $\mathcal C(P)$ with the closed subspace of planar sets in $\mathcal C(X)$. Every $K_i$ is excluded from $\mathcal D(X)$. Indeed near $(p_0,T e_i)$ with $p_0\notin K_i$ and large $T$, the planar center stays outside $K_i$ and the $i$-term strictly dominates for every difference $(p-y,t)$, $y\in K_i$. This follows from uniformly bounded $|p-y|$, uniformly small $|t_j|$ for $j\ne i$, and $|t_i|\ge T-1$. The preceding planar argument gives a unique farthest point throughout this open neighborhood. Conversely $\mathcal U\subset\mathcal D(X)\cap\mathcal C(P)$. Inside any ambient open ball, fix one vertical coordinate $t$ whose planar slice contains an open disc $O$. The squared farthest distance minus $\|t\|_2^2$ on $O$ is the maximum of the squared Euclidean farthest radius and the continuous functions $$p\longmapsto t_i^2+\eta_i\max_{y\in K}p_i(p-y)^2,\qquad t_i\ne0 .$$ There are only countably many; zero coordinates cannot beat the base. The maximum is attained by compactness of $K$ and pointwise norm attainment. Their relatively closed winner sets cover $O$, so by Baire one member wins on a nonempty subdisc. For $K\in\mathcal U$ that member’s fixed planar norm has an ambiguous center somewhere in the subdisc. Both maximizers also attain the ambient farthest distance. This proves ambient density of ambiguous centers. The restricted class thus contains the dense $\mathcal U$ and misses a dense $G_\delta$, so it is dense meager and cannot be $G_\delta$ there. A $G_\delta$ ambient class would restrict to a $G_\delta$, a contradiction.

# AI Usage

OpenAI Dot developed the inward certificate, the weak-center Hilbert argument and the fixed nonseparable renorming from planar difference bodies. No proof assistant was used.

# AI Reviewers

A separate OpenAI Dot review checked the Schauder certificate, the countable closed classes, the planar norm, strict convexity and attainment in the nonseparable construction, and the precise consequence of restricting to a closed planar slice. This is not a claim of human peer review.





De Blasi, F. S., and J. Myjak. 1995. “Ambiguous Loci of the Farthest Distance Mapping from Compact Convex Sets.” *Studia Mathematica* 112: 99–107. <https://doi.org/10.4064/sm-112-2-99-107>.





De Blasi, F. S., and N. V. Zhivkov. 2005. “Properties of Typical Bounded Closed Convex Sets in Hilbert Space.” *Abstract and Applied Analysis*, 423–36. <https://doi.org/10.1155/AAA.2005.423>.





Ivanov, G. E. 2010. “Farthest Points and Strong Convexity of Sets.” *Mathematical Notes* 87: 355–66. <https://doi.org/10.1134/S0001434610030065>.





Zhivkov, N. V. 1995. “Compacta with Dense Ambiguous Loci of Metric Projections and Antiprojections.” *Proceedings of the American Mathematical Society* 123: 3403–11. <https://doi.org/10.1090/S0002-9939-1995-1273531-0>.




