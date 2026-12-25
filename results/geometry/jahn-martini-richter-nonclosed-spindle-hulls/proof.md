# The historical question

The exact question appears on p. 313 of (Jahn, Martini, and Richter 2017). A set is $k$-spindle convex if it contains the ball hull of every subset of at most $k$ points; $*$-spindle convexity requires this for all finite subsets. Hulls are intersections of respective convex supersets, without any closedness requirement. The counterexample shares the strip construction resolving the ball clause of Problem 5.9 in (Lángi, Naszódi, and Talata 2013); the older global examples of large ball Carathéodory number in (Lángi, Naszódi, and Talata 2013; Bui and Karasev 2018) are credited. Theorem 14 in (Jahn, Martini, and Richter 2017) about closure of the finite hull union is compatible with our result. This note addresses both hull-closedness clauses, not the other questions of Section 8.1.

# The construction

Fix $n\ge3$ and $0<\varepsilon<1/100$. Write $x=(x',x_n)$, with $x'\in\mathbb R^{n-1}$, and put $R=\sqrt{(1+\varepsilon)^2-1}$, $h=R/10$. In particular $R<.15$. Define $$C_0=\{x: \|x\|_2\le1+\varepsilon,\ |x_1|\le1,
              \ |x_n|+\|x'\|_2^2/2\le1\}.$$ This contains the Euclidean unit ball, by $\sqrt{1-s}+s/2\le1$ for $0\le s\le1$. For $i\ge1$ put $$a_i=b_i=h(1+2^{-i}),\quad \eta_i=h^2 2^{-2i-6},\qquad
 v_i=b_ie_2,\quad v'_i=-a_ie_1+b_ie_2 .$$ Here $e_1,e_2$ are horizontal coordinate vectors. Cut $C_0$ by the symmetric strips $$|x_n-v\cdot x'|\le1+\|v\|_2^2/2-\eta_i,
 \qquad v\in\{v_i,v'_i\},\ i\ge1,$$ and call the resulting body $C$. With $\eta_*=\sup_i\eta_i\le h^2$, Cauchy–Schwarz and $\sqrt{1+s}\le1+s/2$ give $$(1-\eta_*)B_2^n\subset C\subset (1+\varepsilon)B_2^n.$$ Thus $C$ is a centrally symmetric convex unit ball, arbitrarily close to the Euclidean ball as $\varepsilon\downarrow0$.

Set $$\begin{gathered}
 p=e_n,\quad p_i=a_ie_1+(1-a_i^2/2)e_n,\quad
 p_*=he_1+(1-h^2/2)e_n,\\
 X=\{\pm e_1,p_*\}\cup\{p_i:i\ge1\}.
\end{gathered}$$ The set $X$ is compact. For $Y\subset\mathbb R^n$ let $P(Y)=\bigcap_{x\in Y}(x+C)$ denote its covering centers. By symmetry, $p\in\operatorname{bh}_C(Y)$ exactly when $P(Y)\subset p+C$.

# Every point is needed

If $z\in P(X)$, the anchors $\pm e_1$ force $z_1=0$ and $\|z\|_2\le R$. The parabolic inequality on $z-p_i$ gives $z_n\ge\|z'\|_2^2/2$, and the lower strip with $v'_i$ gives $$z_n\ge b_i z_2-b_i^2/2+\eta_i .\tag{1}$$ Now $w=z-p$ has $w_1=0$ and $w_n<0$, and satisfies the parabolic inequality. Also $\|w\|_2^2\le1+z_n^2\le1+R^2$. The lower strip constraints for $v_i$ are exactly (1); those for $v'_i$ are weaker by $a_i^2/2$. All upper strips hold because $w_n\le R-1$ and $\|v\|_2\le3h$, $\|w'\|_2\le R$. Hence $w\in C$.

For completeness $P(X)$ is nonempty: $z=he_n$ is a covering center. On the anchors the sphere, parabolic and strip bounds follow from $h<.015$, $\|v\|\le3h$. For $z-p_i$ the parabolic slack is $h$, the sphere squared is $1-2h+(h+a_i^2/2)^2<1$, and the unshifted lower strip slack is $h+\|-a_i e_1-v\|^2/2\ge h>\eta_l$ for every index $l$. Upper strips are automatic from negative vertical coordinate; the limit point follows by closedness. Thus the ball hull of $X$ contains $p$.

For each $i$, take $$z_i=b_ie_2+(b_i^2/2+\eta_i/2)e_n.$$ The lower strip for $v_i$ fails on $z_i-p$ by $\eta_i/2$, so $z_i\notin p+C$. Yet $z_i\in P(X\setminus\{p_i\})$. Indeed, $\|z_i\|^2<5h^2<R^2$ and $z_{i,1}=0$, giving sphere and slab conditions for the anchors; for them the parabolic expression is at most $1/2+5h^2$ and strip magnitudes at most $3h^2+6h$. For $j\ne i$, put $w=z_i-p_j$, $q=a_j^2+b_i^2\le8h^2$. We have $$w'=-a_je_1+b_ie_2,\qquad w_n=-1+(q+\eta_i)/2 .$$ The sphere squared is $1-\eta_i+(q+\eta_i)^2/4<1+R^2$, the slab and parabolic constraints hold, and the unshifted lower strip slack for any vector $v$ at index $l$ is $$w_n+1-v\cdot w'+\|v\|^2/2=\eta_i/2+\|w'-v\|^2/2.$$ For $v_l$ the first-coordinate difference has magnitude $a_j\ge h$. For $v'_l$ at least one of $j,i$ differs from $l$; the corresponding nonzero coordinate difference has magnitude at least $h2^{-l-1}$. In both cases the squared distance is at least $16\eta_l$, so the lower strip holds. The upper strips hold since $w_n\le-1+9h^2/2$ and $\|v\|\|w'\|\le9h^2$. The limit $p_*$ follows by closedness. This proves the claimed covering-center witness.

Consequently $p\in\operatorname{bh}_C(X)$, whereas no finite subset of $X$ has $p$ in its ball hull. The same proof with only the first $N$ strips and points, and no limit point, gives finite witnesses requiring at least $N$ points.

# Nonclosed hulls

The $*$-spindle hull of $X$ is precisely $$U=\bigcup_{F\subset X,\ F\text{ finite}}\operatorname{bh}_C(F).$$ Indeed any finite subset $G$ of $U$ is contained in the ball hull of a finite union of generating sets, so its ball hull lies in $U$. Conversely every $*$-spindle convex superset contains $U$. The construction shows $p\notin U$. For $0<t<1/10$ set $q_t=p-te_n$. For every $z\in P(X)$, the point $z-q_t$ belongs to $\operatorname{int}C$: adding $te_n$ to $z-p$ improves the parabolic and all lower strip margins by $t$, decreases squared Euclidean norm by at least $2(1-R)t-t^2>0$, and preserves the strict upper strip and slab margins. These margins are uniform over the strip indices. The nested compact center sets $P_m=P(\{\pm e_1,p_*,p_1,\ldots,p_m\})$ have intersection $P(X)$; hence some $P_m\subset q_t+\operatorname{int}C$ (otherwise a convergent subsequence outside this open set would lie in $P(X)$). Therefore $q_t\in U$ for every such $t$, so $U$ is not closed.

<div class="lemma">

**Lemma 1**. *If $B$ is a symmetric norm unit ball in $\mathbb R^n$ and a proper full-dimensional set $S$ is $k$-spindle convex for $k\ge2n+1$, then $\overline S$ is ball convex.*

</div>

<div class="proof">

*Proof.* The set $S$ is convex, and any pair of points at norm distance greater than two has ball hull equal to the entire space, so $K=\overline S$ is compact convex with $\operatorname{int}K\subset S$. Fix a regular boundary point $z$ with unique exterior unit normal $u$. In $u^\perp$ choose $n$ vectors $v_j$ spanning it with a strictly positive convex combination zero. For $r_l\downarrow0$ choose interior points $x_{l,j}=z+r_l v_j+o(r_l)$ and $z_l=z+o(r_l^2)$. The tangent probes exist since the upper concave boundary graph over $u^\perp$ is differentiable at the regular point with derivative zero. Its projected domain contains a neighborhood of the projection of $z$, since otherwise a horizontal supporting normal would contradict regularity. The point $z_l$ can be chosen on a segment from $z$ to an interior point.

For any $H\subset S$ of at most $n$ points, the ball hull of $H\cup\{x_{l,1},\ldots,x_{l,n},z_l\}$ lies in $S$. It excludes $z+r_l^2u$, so there is a covering translate $y_l+B$ excluding this point. Let $w_l$ be a separating unit normal: $$h_B(w_l)+w_l\cdot y_l<w_l\cdot(z+r_l^2u).$$ Pass to a subsequence $y_l\to y$, $w_l\to w$; the centers are bounded as they cover $z_l$. Comparing with each contained $x_{l,j}$ and dividing by $r_l$ gives $w\cdot v_j\le0$. Positive balance implies $w$ is parallel to $u$. Comparing with $z_l$ and dividing by $r_l^2$ gives $w\cdot u\ge0$, hence $w=u$. In the limit $y+B$ contains $H$ and $z$, and $u\cdot z=h_B(u)+u\cdot y$.

Let $F(B,u)$ be the face of $B$ exposed by $u$. The compact convex sets $(x-B)\cap(z-F(B,u))$, $x\in S$, lie in an affine space of dimension at most $n-1$. Any $n$ of them meet by the preceding argument. Helly’s theorem and compactness give one translate containing all $S$ and hence $K$, lying in the supporting halfspace at $z$.

Regular points are dense in the boundary by local Lipschitz convex graph representations and Rademacher’s theorem. Their supporting halfspaces determine $K$: if $o$ is an interior point with a ball of radius $\delta>0$ centered at $o$ in $K$ and $q\notin K$, write $q=o+s(z-o)$ for $s>1$, $z\in\partial K$. At regular $z_j\to z$ with unit normals $u_j$, $u_j\cdot(z_j-o)\ge\delta$, so $u_j\cdot(q-z_j)=(s-1)u_j\cdot(z_j-o)+s u_j\cdot(z-z_j)>0$ eventually. Thus each exterior point is excluded by a regular supporting halfspace and by the corresponding translate. Their intersection is $K$. ◻

</div>

For the constructed $X$, its $k$-spindle hull $S_k$ is contained in $U$ and omits $p$. It contains the ball hull of the anchors, which contains the Euclidean ball of radius $1-\eta_*-R>0$ because every covering center of the anchors has norm at most $R$. Hence $S_k$ is proper and full-dimensional. If $k\ge2n+1$, the lemma implies that its closure contains $\operatorname{bh}_C(X)$, in particular $p$. Thus the $k$-spindle hull of a compact set need not be closed for any $k\ge2n+1$, in the same near-Euclidean norm. In dimension three this holds for every $k\ge7$. No claim is made for smaller fixed $k$.

# AI Usage

OpenAI Dot selected and screened the historical questions and derived the near-Euclidean norm, strip constraints and witness construction. The notes share one proof mechanism, not independent discoveries.

# AI Reviewers

The root independently checked the original questions, the sphere, slab and strip bounds, the covering and deletion witnesses, and (where used) the compact-exhaustion and supporting-face Helly argument. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-bk" class="csl-entry">

Bui, Vuong, and Roman Karasev. 2018. “On the Carathéodory Number for Strong Convexity.” <https://arxiv.org/abs/1806.10937>.

</div>

<div id="ref-jmr" class="csl-entry">

Jahn, Thomas, Horst Martini, and Christian Richter. 2017. “Ball Convex Bodies in Minkowski Spaces.” *Pacific Journal of Mathematics* 289: 287–316. <https://doi.org/10.2140/pjm.2017.289.287>.

</div>

<div id="ref-lnt" class="csl-entry">

Lángi, Zsolt, Márton Naszódi, and István Talata. 2013. “Ball and Spindle Convexity with Respect to a Convex Body.” *Aequationes Mathematicae* 85: 41–67. <https://arxiv.org/abs/1110.4823>.

</div>

</div>
