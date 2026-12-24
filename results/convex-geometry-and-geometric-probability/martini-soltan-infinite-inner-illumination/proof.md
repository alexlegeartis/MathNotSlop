# Proof

# Statement

A convex body is a closed convex set with nonempty interior. Distinct boundary points $x,y$ illuminate each other from within if $(x,y)\subset\operatorname{int}K$. An illuminating set is primitive if none of its proper subsets illuminates the body. Martini and Soltan ask whether an illuminating set for an unbounded nonconical body must

> contain a finite subset primitively illuminating $K$ from within? [@ms p. 82]

::: theorem
For every $d\ge4$ there is an unbounded nonconical convex body in $\mathbb R^d$ admitting a countably infinite primitive inner illuminating set. No finite subset of this set illuminates the body.
:::

Theorem 1 and Theorem 2 of [@ms] give affirmative answers in dimensions two and three.

# Uniformly separated spindles

Let $z(t)=(t,t^2,t^3,t^4,0,\ldots,0)$ for positive integer $t$. Pair $a_k=2k-1$ with $b_k=2k$, $k\ge1$, and let $m_k=(z(a_k)+z(b_k))/2$. For indices $i,j$ from different pairs write $$D_{ij}(t)=(t-i)^2(t-j)^2.$$ The functional with first four coefficients $$c_{ij}=(2ij(i+j),-(i^2+4ij+j^2),2(i+j),-1)$$ (and zero remaining coefficients) satisfies $c_{ij}\cdot z(t)=i^2j^2-D_{ij}(t)$. The halfspace $H_{ij}=\{x:c_{ij}\cdot x\le i^2j^2\}$ contains the curve points, with equality only at $i,j$.

Fix $k$. At least one $t_0\in\{a_k,b_k\}$ differs from $i,j$, so the slack at $m_k$ is at least $D_{ij}(t_0)/2$. Since $i,j\ge1$, $$\|c_{ij}\|_2\le\|c_{ij}\|_1\le15i^2j^2.$$ The integer gaps give $i\le(t_0+1)|t_0-i|$ and similarly for $j$. Consequently the distance from $m_k$ to every such hyperplane is at least $1/[30(2k+1)^4]$.

Take the closed ball $B_k$ about $m_k$ of radius $1/[100(2k+1)^4]$ and let $V_k=\operatorname{conv}(B_k\cup\{z(a_k),z(b_k)\})$. Define $$K=\overline{\operatorname{conv}\bigcup_{k\ge1} V_k},\qquad F=\{z(t):t\ge1\}.$$ All spindles and $K$ lie in every $H_{ij}$. Thus $F\subset\partial K$ and every cross-pair chord is contained in $\partial K$. The midpoint of a designated chord is interior to $B_k$, so its open chord is inside $\operatorname{int}K$. The body is proper, full-dimensional, and unbounded.

# Illumination of the entire boundary

Each spindle is illuminated by its two tips. At a tip this follows from its paired chord. At any other boundary point $v$, a supporting face is the convex hull of a unique ball tangency point and at most one tip, with $v$ a convex combination having positive ball coefficient. Every other support plane through $v$ contains that tangency point, hence has the same normal. At least one tip does not lie in the sole support plane, since the midpoint is interior. That tip illuminates $v$.

Now take $x\in\partial K$ and finite convex combinations $x_n\to x$ of points of the spindles. Grouping by spindle gives $x_n=\sum_k\lambda_{nk}v_{nk}$, $v_{nk}\in V_k$. Every point of $V_k$ has fourth coordinate at least $(2k-1)^4/2$. Boundedness of the fourth coordinates of $x_n$ implies that at least half the total weight lies in some fixed finite initial set of spindles. Passing to a subsequence, some fixed $k$ has $\lambda_{nk}\ge\epsilon>0$ and $v_{nk}\to v\in V_k$.

For any supporting linear functional $\ell$ at $x$, let $h=\ell(x)=\sup_K\ell$. Then $$0\le \lambda_{nk}(h-\ell(v_{nk}))\le h-\ell(x_n)\longrightarrow0 .$$ Thus every support plane through $x$ contains the same $v$. In particular $v\in\partial V_k$. Select a tip $f$ illuminating $v$ within $V_k$. If $f$ does not illuminate $x$, a supporting plane of $K$ contains $x$ and $f$ (also when $x=f$); this plane contains $v$, a contradiction. Hence $F$ illuminates all of $\partial K$, including points added by closure.

Removing any label leaves its partner unilluminated, so the set is primitive. Finally a proper full-dimensional cone has its apex on the boundary and no boundary point can illuminate that apex. Our body admits illumination, so it cannot be a cone, even after translation.

# Related Work

The finite moment-curve and thin spindle construction of Boltyanski, Martini and Soltan [@bms], Lemma 3 and Theorem 1, is the antecedent of the construction. Their Proposition 1 establishes finite primitive subsets for compact bodies. The unbounded construction in Theorem 3 of [@ms] produces arbitrarily large finite primitive systems, not an infinite one. The new ingredients here are the uniform separation for all integer indices and the weight argument covering the entire noncompact closed hull. The question also appears in [@survey]. We make no claim about the minimum size of an illuminating set chosen freely from the whole boundary.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the mathematical argument, checked the source literature, and prepared this note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent mathematical review by OpenAI Dot checked the proof, source scope, and priority limitations. No formal proof or external referee is claimed.
