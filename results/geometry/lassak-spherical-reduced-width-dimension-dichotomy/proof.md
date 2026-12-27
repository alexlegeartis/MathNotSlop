::: slopquestion
Can reduced spherical bodies have arbitrarily large diameter-to-thickness ratio in dimensions at least three? Does every reduced body lie in a disk of radius its thickness centered on its boundary?
:::

# Passing from Euclidean to spherical reduced bodies

For compact geodesically convex $C$ in an open hemisphere of $S^d$, write $d_s$ for geodesic distance, $C^*=\{g\in S^d:g\cdot x\ge0\ \forall x\in C\}$ for its spherical polar, and $\delta(C)$ for its thickness. The thickness of the lune bounded by two inward hemisphere normals $g,h$ equals $\pi-d_s(g,h)$ (the side centers have dot product $-g\cdot h$). Thus $\delta(C)=\pi-\operatorname{diam}_s(C^*)$. This extends monotonically to lower-dimensional convex sets, whose polar contains antipodes. A body is reduced if no proper convex subbody has the same thickness.

Let $K$ be a Euclidean reduced body of positive width $w(K)$ in $MB^d$. For $t>0$ the gnomonic map $$G_t(x)=\frac{(tx,1)}{\sqrt{1+t^2\|x\|^2}}$$ carries Euclidean segments to geodesic arcs in the open northern hemisphere. Uniformly for every nonempty compact convex $A\subset MB^d$, including lower-dimensional $A$, $$\delta(G_t A)=tw(A)+O_M(t^2),\qquad
 \operatorname{diam}_s(G_tA)=t\operatorname{diam}(A)+O_M(t^2).$$ For the first identity write a polar point as $(v,a)$, $\|v\|^2+a^2=1$. Its defining inequality is $a\ge t h_A(-v)$, where $h_A$ is the support function. If $e$ is a minimum-width direction of $A$, the two boundary polar points with horizontal directions $e,-e$ have supplementary distance $$\arctan(t h_A(-e))+\arctan(t h_A(e))=tw(A)+O_M(t^3).$$ This gives the upper estimate including the case $w(A)=0$. For a diameter pair $(v,a),(v',b)$ in the polar, their sum has norm $2\sin(\delta/2)=O_M(t)$ by this upper bound. Both vertical coordinates are at least $-tM$, so $|a|,|b|=O_M(t)$. The horizontal lengths are $1+O_M(t^2)$ and their unit directions are opposite up to $O_M(t)$. Since $h_A$ is $M$-Lipschitz and bounded by $M$ on the unit sphere, $$a+b\ge t(h_A(e)+h_A(-e))-O_M(t^2)
      \ge tw(A)-O_M(t^2).$$ The supplementary distance is at least the norm of the sum, hence at least $a+b$. This proves the claimed width estimate. The diameter estimate follows from $G_t(x)=(tx,1)+O_M(t^2)$ uniformly and conversion of chord length to geodesic distance.

For fixed $t$, Hausdorff convergence gives uniform convergence of support functions. Adding a small positive vertical component and normalizing approximates every polar point by an interior point, with a uniform gain in the defining inequalities. Thus polars converge in Hausdorff distance, and $A\mapsto\delta(G_tA)$ is continuous.

Among compact convex $A\subset K$ with $\delta(G_t A)=\delta(G_t K)$, minimize Euclidean volume. Existence follows from Blaschke compactness, the preceding continuity, and volume continuity. Every minimizer $A_t$ has positive thickness and therefore nonempty interior. Any proper convex subbody of it has strictly smaller volume, so $R_t=G_t A_t$ is reduced. By (1), $w(A_t)=w(K)+O_M(t)$. Every Hausdorff subsequential limit $A$ is a convex subset of $K$ with width $w(K)>0$. Reducedness of $K$ implies $A=K$, so $A_t\to K$ and $$\frac{\operatorname{diam}_sR_t}{\delta(R_t)}
   \longrightarrow\frac{\operatorname{diam}K}{w(K)}.$$ The bodies $R_t$ lie in caps of radius $\arctan(tM)\to0$. Lassak [@lassak03] supplies Euclidean reduced bodies of width one and arbitrary large diameter $\sqrt{g^2+1}$ in each $d\ge3$. Thus arbitrarily small spherical reduced bodies have unbounded diameter/thickness. Ratios exceeding two also rule out any containing radius-$\delta$ ball.

# A cyclic farthest-point lemma on $S^2$

For a spherical convex body $C\subset S^2$ in an open hemisphere, let $X(t)$ be a continuous positively oriented cyclic boundary parametrization of period $2T$, permitting pauses but traversing once. There is a time $t$ such that $X(t+T)$ is a farthest point of $C$ from $X(t)$.

For the strictly convex case with an injective cyclic parametrization, choose any lifted farthest parameter $q(t)\in(t,t+2T)$; a maximum is on the boundary because the antipode is excluded. These choices must be nondecreasing. In fact if $t<t'<q(t')<q(t)<t+2T$, the two geodesic diagonals joining points at $(t,q(t'))$ and $(t',q(t))$ cross. Strict triangle inequalities at the crossing give a larger sum of these diagonal distances than the sum of the two opposite side distances. That contradicts the two farthest inequalities. Choose a mutual diameter pair at times $a<b\le a+T$. If $b=a+T$ we are done; otherwise choose $q(b)=a+2T$ and $q(a+2T)=b+2T$. The differences $q(t)-t$ respectively exceed and fall below $T$. Bisect the interval retaining endpoints $l<r$ with these strict signs, unless equality occurs. Monotonicity then gives $l+T<q(l)\le q(r)<r+T$. Letting $r-l\to0$ and using closedness of the farthest relation gives the required parameter.

To remove strict convexity, use a gnomonic chart centered at an interior point. For the resulting Euclidean convex body $A$ containing zero, write $g_A$ for its gauge. Approximate $A$ by the strictly convex bodies $\{g_A(x)+\epsilon\|x\|\le1\}$ (strictness follows from the strict triangle inequality on distinct rays). Their radial functions converge uniformly. If $\alpha(t)$ is the lifted cyclic polar angle of $X(t)$ in the chart, approximate it by $(1-\epsilon)\alpha(t)+\epsilon\pi t/T$, strictly increasing with the correct period. This yields injective boundary parametrizations converging uniformly to $X$. Taking a convergent subsequence of farthest-pair parameters proves the lemma in full generality.

# Pairing the boundary of a reduced spherical body

Let now $R\subset S^2$ be reduced and $\delta=\delta(R)<\pi/2$. We use two structural results from [@lassak15; @lm18]: the centers of the sides of each minimum-thickness lune lie on the boundary, and every extreme point is such a center; minimum-thickness hemisphere partners preserve cyclic order, and gaps between consecutive active normals correspond to paired, equally long directed geodesic boundary arcs.

An active inward support normal $g$ is one endpoint of a polar diameter pair, whose other endpoint $h$ has distance $\pi-\delta$ from $g$. This partner is unique: it is a nearest point of $R^*$ to $-g$ at distance $\delta<\pi/2$. If two distinct nearest points existed, their normalized midpoint in the convex polar would have strictly larger dot product with $-g$. Compactness and uniqueness give a continuous, fixed-point-free partner involution on the closed set $E$ of active normals. The cyclic order property just cited makes it order preserving. Write $c=g\cdot h=-\cos\delta$. The paired side centers are $$p(g)=\frac{h-cg}{\sin\delta},\qquad
 p(h)=\frac{g-ch}{\sin\delta}.$$ In particular $p(h)=\cos\delta\,p(g)+\sin\delta\,g$, and the analogous identity holds with $g,h$ exchanged.

Parametrize support hemispheres by the outward Euclidean normal angle in an interior gnomonic chart. This parametrizes the polar boundary cyclically. The selected side centers respect cyclic order because they lie in the corresponding support faces, whose boundary arclength intervals are ordered. The selection is continuous on $E$ by its formula. Extend the partner map linearly in normal angle on each gap between consecutive active normals and its paired gap, using the same fractional positions. This gives an order-preserving circle involution (continuity at accumulating gaps follows from closedness and continuity on $E$). It has no fixed points: a gap mapped to itself would have both endpoint normals fixed. Thus reparametrize the circle cyclically so the involution is $t\mapsto t+T$ of period $2T$, first choosing an increasing parametrization between one active normal and its partner, then extending by the involution.

Extend the side-center selection over each gap by traversing the directed geodesic arc between its endpoint centers at the same fraction of arc length. The paired-arc structure ensures the arcs are the entire corresponding boundary pieces of equal length. Continuity and cyclic order follow from those on $E$ and arc interpolation. Since every extreme point is in the image of $E$, this gives a cyclic boundary parametrization $X(t)$ of $R$, with allowable pauses.

Every active pair has distance $\delta$. On a paired gap let $x_0,x_1$ and $y_0,y_1$ be the paired endpoint centers of arcs with common length $l\in(0,\pi)$. Write $g_0,h_0$ for the active normals at the first endpoints. The pair identities and containment in the corresponding lune yield $$y_0\cdot x_1\ge\cos\delta\cos l,\qquad
 x_0\cdot y_1\ge\cos\delta\cos l .$$ For example $y_0=\cos\delta\,x_0+\sin\delta\,g_0$ and $g_0\cdot x_1\ge0$. At equal fractions of the arcs, writing $a=\sin(l-s)$, $b=\sin s$, their interpolants have dot product at least $$\frac{\cos\delta(a^2+b^2+2ab\cos l)}{\sin^2 l}=\cos\delta.$$ The endpoint dot products are $\cos\delta$, and the equality is elementary trigonometry. Zero-length arcs require no interpolation. Therefore $d_s(X(t),X(t+T))\le\delta$ for every $t$. The farthest-point lemma provides a boundary point of eccentricity at most $\delta$.

Conversely, if a boundary point $p$ had eccentricity $r<\delta<\pi/2$, choose an inward support normal $g$ at $p$ and put $h=\sin r\,p-\cos r\,g$. Since $p\cdot x\ge\cos r$ and $0\le g\cdot x\le\sin r$ for every $x\in R$, we have $h\cdot x\ge0$. Hence $R$ lies in the lune with normals $g,h$ of thickness $r$, a contradiction. Thus the optimal boundary-centered covering radius is exactly $\delta$. For $\delta\ge\pi/2$ the conclusion was already known, since reduced bodies then have constant width and diameter [@survey].

Musielak [@musielak] established the planar polygon case; our proof treats arbitrary reduced planar bodies without requiring approximation by reduced polygons.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the gnomonic transfer and paired-boundary spherical covering proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original questions, uniform estimates, reducedness, farthest lemma and paired-arc inequality.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
