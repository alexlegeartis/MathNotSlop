For a real interval $I$ and $t\in(0,1)$, consider the one-sided test $$\label{eq:test}
 f((1-t)x+ty)\le (1-t)f(x)+tf(y)\qquad(x<y,\ x,y\in I).$$ Kiss and Páles (Kiss and Páles 2016, 1853) asked whether the tests in the two endpoint orders are equivalent for rational or algebraic $t$. They put $t$ on the left endpoint rather than the right; replacing $t$ by $1-t$ interchanges the conventions. The algebraic inequality question was still listed as open by Kiss and Koroknai (Kiss and Koroknai 2026, sec. 1), whose results concern the equality case. For every transcendental $t$, Lewicki and Olbryś supplied a function passing only one of the two tests (Lewicki and Olbryś 2014, Example 3.1). An earlier problem of Páles, recorded by Mrowiec at Będlewo in 2008 (Mrowiec 2008), asks whether the one-sided test forces midpoint convexity. Example 3.2 of (Lewicki and Olbryś 2014) already shows failure at every transcendental weight. Our result gives the complementary algebraic case.



**Theorem 1**. *Let $t\in(0,1)$ be algebraic and $f:I\to\mathbb R$ satisfy <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a>. Then for every $\lambda\in\mathbb Q(t)\cap(0,1)$ and every $x,y\in I$, in either order, $$f((1-\lambda)x+\lambda y)\le(1-\lambda)f(x)+\lambda f(y).$$ No weight outside $\mathbb Q(t)$ is universally forced.*



The new assertion needed here is the passage from one endpoint order to both. Once both orders at $t$ are available, the field of forced weights is classical (Kuhn 1984). Our argument gives the field conclusion directly. Finite values are used below in bounding a finite grid; the theorem does not impose measurability or ordinary continuity.

# Producing a grid on which the function is bounded

Call $\mu\in(0,1)$ *available* if <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> holds with $\mu$ in place of $t$. Write $K=\mathbb Q(t)$ and choose an integer $c\ge1$ making $ct$ an algebraic integer. The order $\mathcal O=\mathbb Z[ct]$ spans $K$ over $\mathbb Q$. Under the real embedding taking $t$ to its given value, together with the other real embeddings and one representative from each complex-conjugate pair, $\mathcal O$ becomes a full lattice in the real vector space $$V=K\otimes_{\mathbb Q}\mathbb R=\mathbb R\times H .$$ Equivalently, the power basis of $ct$ gives a lattice basis because the Vandermonde matrix on its distinct conjugates is invertible. Multiplication on $V$ is componentwise, with complex multiplication in complex coordinates. For $v\in V$, denote its distinguished first coordinate by $v_0$.



**Lemma 1**. *There exist an available weight $\mu\in K$ and a rational prime $p$ such that $p^{-1}\mathcal O\subseteq\mathcal O+\mu\mathcal O$.*





*Proof.* Put $s=(1-t)/t$. For $N\ge2$ write $S_N=1+s+\cdots+s^{N-1}$ and $h_i=(1+s+\cdots+s^{i-1})/S_N$, with $h_0=0$. These numbers increase from $0$ to $1$, and $h_i=(1-t)h_{i-1}+t h_{i+1}$ for $0<i<N$. On any chord evaluate $f$ at the positions $h_i$ and subtract the affine interpolation of its endpoint values. The differences vanish at $0,N$, and each interior difference is at most the $t$-weighted mean of its neighbors. A positive maximum would propagate to an endpoint. In particular $\mu=h_1=1/S_N$ is available.

Choose an integer $b\ge1$ with $s,s^{-1}\in\mathcal O[1/b]$, and a prime $p\nmid b$. Reduction modulo $p$ identifies $\mathcal O[1/b]/p\mathcal O[1/b]$ with the finite ring $\mathcal O/p\mathcal O$. The image of $s$ is a unit; let $L$ be its multiplicative order. For $N=pL$, the sum $S_N$ is zero modulo $p$ (it is $p$ equal blocks there). Thus $S_N/p\in\mathcal O[1/b]$. Take $m$ with $b^m S_N/p\in\mathcal O$ and $x\in\mathbb Z$ with $px\equiv1\bmod b^m$. Then $y=(1-px)S_N/p\in\mathcal O$ and $x+\mu y=1/p$. Multiply by $\mathcal O$ to finish. ◻



Define lattices and their increasing union by $$I_k=(\mathcal O+\mu\mathcal O)^k=\sum_{i=0}^k\mu^i\mathcal O,
 \qquad R=\bigcup_{k\ge0} I_k=\mathcal O[\mu].$$ Here $I_0=\mathcal O$. By Lemma <a href="#lem:mesh" data-reference-type="ref" data-reference="lem:mesh">1</a>, $I_k$ contains $p^{-k}\mathcal O$; it is discrete since $b_1\mu\in\mathcal O$ for some integer $b_1\ge1$ and $I_k\subseteq b_1^{-k}\mathcal O$. In particular $R$ is dense in $V$. Put $D=\{v:v_0\in\operatorname{int}I\}$ and $g(v)=f(v_0)$ for $v\in R$ with $v_0\in I$.



**Lemma 2**. *Every point of $D$ has a neighborhood on whose intersection with $R$ the values of $g$ are bounded above.*





*Proof.* For $z\in I_{k+1}=I_k+\mu I_k$ write $z=w+\mu h$ with $w,h\in I_k$. We can choose $h$ with $h_0>0$ and $\|h\|\le C p^{-k}$, uniformly in $z,k$. Indeed the allowed $h$ form a coset of $\{h\in I_k:\mu h\in I_k\}$, which contains $b_1p^{-k}\mathcal O$. If $C_0$ exceeds the covering radius of $b_1\mathcal O$ for the Euclidean norm, this coset has a representative within $C_0p^{-k}$ of $(2C_0p^{-k},0)\in\mathbb R\times H$. Take $C=3C_0$.

Consequently $w=z-\mu h$ and $w+h=z+(1-\mu)h$ belong to $I_k$, are in increasing first-coordinate order, and lie within $C'p^{-k}$ of $z$ in $V$, for a fixed $C'$. Where these arguments are in the domain, availability of $\mu$ bounds $g(z)$ by the weighted mean of their values. Around the given point choose concentric balls of radii $r<r'$ with the larger closed ball in $D$. Take $k_0$ so large that $\sum_{k\ge k_0}C'p^{-k}<r'-r$. The larger closed ball meets $I_{k_0}$ in finitely many points, whose $g$-values share a finite upper bound $B$. At stage $k$ shrink the current ball by $C'p^{-k}$; each point of $I_{k+1}$ in the new ball has both predecessors in the old one. Induction bounds $g$ by $B$ on $R$ throughout the smaller ball. ◻



# Continuity on the grid



**Lemma 3**. *On $R\cap D$, $g$ extends uniquely to a continuous function $G:D\to\mathbb R$.*





*Proof.* The following finite weighted tree will compare values at two nearby grid points. States $e$ belong to $R$. From $e$, choose $a\in R$ with $a_0>0$; give its children $e-\mu a$ and $e+(1-\mu)a$ the respective probabilities $1-\mu$ and $\mu$. Keep state zero absorbing. From any nonzero state, a round of at most two moves can hit zero with probability at least $\eta=\mu(1-\mu)$:

- If $e_0>0$, choose $k\in\mathbb N$ large enough that $a=k\mu-e$ has positive first coordinate. The right child is $e'=\mu(e+(1-\mu)k)>0$ in that coordinate. Choose $a'=e+(1-\mu)k$ there; its left child is zero.

- If $e_0<0$, choose $a=e+k(1-\mu)$ with $a_0>0$. The left child is $e'=(1-\mu)(e-\mu k)<0$ in that coordinate. Choose $a'=\mu k-e$ there; its right child is zero.

A nonzero grid state has nonzero first coordinate since the distinguished embedding of $K$ is injective. On the other first branch the round ends after one move. Iterate for $m$ rounds, starting at $+1$ or $-1$: the probability of hitting zero is at least $1-(1-\eta)^m$. For each fixed $m$ these are two finite trees, independent of the points to be compared.

For distinct $x,y\in R\cap D$, write $y-x=eh$ where $e=\pm1$ and $h_0>0$. Map a state $v$ of the tree starting at $e$ to $x+vh$. Child arguments have increasing first coordinates, and their $\mu$-interpolant is the parent. Thus repeated application of the available inequality gives $$\label{eq:steer}
 g(y)\le P g(x)+(1-P)B,\qquad P\ge1-(1-\eta)^m ,$$ provided all tree arguments lie in a neighborhood on which $g\le B$. For a ball with this upper bound and $x$ in a concentric inner ball, the proviso holds whenever $\|y-x\|$ is sufficiently small, uniformly in $x,y$: multiplication by each of the finitely many $v$ is a bounded linear operator on $V$. The same statement holds on interchanging $x,y$.

Fix a point of $D$ and an upper-bounded ball about it as in Lemma <a href="#lem:upper" data-reference-type="ref" data-reference="lem:upper">2</a>. First use $m=1$. Fix a grid point $y$ sufficiently close to the center so that <a href="#eq:steer" data-reference-type="eqref" data-reference="eq:steer">[eq:steer]</a> applies to every grid point $x$ in some neighborhood of the center. Since $P\ge\eta$, this gives the lower bound $g(x)\ge B-(B-g(y))/\eta=:A$. Now for each $m$, in a smaller neighborhood and for $\|x-y\|$ sufficiently small, apply <a href="#eq:steer" data-reference-type="eqref" data-reference="eq:steer">[eq:steer]</a> in both directions. It gives $$|g(x)-g(y)|\le (B-A)(1-\eta)^m .$$ This proves local uniform continuity on the dense grid around every point of $D$. The unique local extensions agree on overlaps. ◻



# Eliminating the other embeddings

Let $T$ denote multiplication by $t$ on $V=\mathbb R\times H$. Its restriction $T_H$ to $H$ has no eigenvalue $t$: the remaining eigenvalues are the other conjugates of $t$, all distinct from $t$ since $K=\mathbb Q(t)$ is separable. The continuous extension satisfies $$\label{eq:T}
 G((1-T)x+Ty)\le (1-t)G(x)+tG(y)\qquad (x_0<y_0,\ x,y\in D),$$ where $1$ denotes the identity operator. Indeed approximate $x$ by $x_i\in R$ and $y-x$ by $h_i\in cR$ with $(h_i)_0>0$. Because $ct\in\mathcal O$, both $x_i+h_i$ and $x_i+t h_i$ belong to $R$, even if $t\notin R$. Apply the original test and pass to the limit. Continuity extends <a href="#eq:T" data-reference-type="eqref" data-reference="eq:T">[eq:T]</a> also to $x_0=y_0$.

Fix $\xi\in\operatorname{int}I$ and write $F(v)=G(\xi,v)$ on $H$. For all $v,w\in H$ the equal-coordinate inequality reads $$F(v+T_Hw)\le (1-t)F(v)+tF(v+w).$$ Convolve in $v$ with a nonnegative smooth compactly supported mollifier. The same inequality holds for the smooth $F_\varepsilon$. It is an equality at $w=0$, so differentiating in $w$ there gives $$(T_H-t\,\mathrm{Id})^*\nabla F_\varepsilon(v)=0 .$$ The operator is invertible, hence $F_\varepsilon$ is constant. Passing to the limit proves $F$ constant. When $H=\{0\}$ this conclusion is immediate. Therefore $G(v)=\varphi(v_0)$ for a continuous function $\varphi$ on $\operatorname{int}I$. This identifies $f$ with $\varphi$ on real projections of interior grid points, not necessarily throughout the interval.



*Proof of Theorem <a href="#th:main" data-reference-type="ref" data-reference="th:main">1</a>.* Given $x<y$ and $\lambda\in\mathbb Q(t)\cap(0,1)$, choose $d\in\mathbb N$ with $d\lambda\in\mathcal O$. By an increasing affine change of the real argument, send $x,y$ to $0,d$ and apply the preceding construction to that normalized function. Repeatedly subdivide $[0,d]$ at weight $\mu$. All subdivision vertices belong to $R$, and their values are bounded by the affine chord through the endpoint values, by induction. Their real projections are dense in $[0,d]$, since the largest interval shrinks by a factor $\max(\mu,1-\mu)<1$ per round. At interior grid points $f$ equals the continuous $\varphi$, so the bound extends to $d\lambda$. No continuity of $f$ at either endpoint is needed. The same reasoning with $1-\lambda$ gives the other endpoint order.

For sharpness let $\lambda\notin K$. Extend $1,\lambda$ to a basis of $\mathbb R$ over $K$ and choose a $K$-linear functional $A$ taking values $0,1$ on them, respectively. Then $A$ obeys <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> with equality, but violates the $\lambda$-inequality on $[0,1]$. ◻



#### AI Usage.

OpenAI Dot developed a rational-grid proof, then found the effective algebraic weight, finite-grid refinement, two-step steering argument and conjugate-coordinate reduction needed for all algebraic weights. It checked the scope against the original question and the subsequent equality literature.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the full algebraic proof, including the arithmetic grid, local bounds, steering in both directions, elimination of the other embeddings, interval endpoints, and the sharpness example. No human or proof-assistant verification is claimed.





Kiss, Tibor, and Dóra Koroknai. 2026. “Non-Symmetrically $t$-Affine Functions Revisited.” <https://arxiv.org/abs/2604.26699>.





Kiss, Tibor, and Zsolt Páles. 2016. “Implications Between Generalized Convexity Properties of Real Functions.” *Journal of Mathematical Analysis and Applications* 434: 1852–74. <https://doi.org/10.1016/j.jmaa.2015.10.009>.





Kuhn, Norbert. 1984. “A Note on $t$-Convex Functions.” In *General Inequalities 4*, edited by Wolfgang Walter, 71:269–76. International Series of Numerical Mathematics. Basel: Birkhäuser.





Lewicki, Michał, and Andrzej Olbryś. 2014. “On Non-Symmetric $t$-Convex Functions.” *Mathematical Inequalities and Applications* 17 (1): 95–100. <https://doi.org/10.7153/mia-17-06>.





Mrowiec, Jacek. 2008. “On Nonsymmetric $t$-Convex Functions.” In *Report of Meeting, 12th International Conference on Functional Equations and Inequalities*. <https://rep.up.krakow.pl/xmlui/handle/11716/9953>.




