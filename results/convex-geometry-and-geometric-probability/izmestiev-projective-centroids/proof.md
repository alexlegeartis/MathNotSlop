# The original questions

In Section 7.2 of the 2014 preprint [@izmestiev] (retained in the 2023 journal version), Izmestiev asks in Problem 3 whether the image of a compact set $K$ having infinite volume under every projectivity sending a supporting hyperplane to infinity is necessary and sufficient for every interior point of $\operatorname{conv}K$ to become a centroid. Problem 4 asks for the full attainable set when $K$ has sharp cusps, in particular whether it is convex (or, in the journal formulation, the intersection of $K$ with a convex body), and proposes a construction by trimming a half-volume tail for each finite-volume image. Problem 5 of Section 7.3 asks whether the centroid of a finite point set can always be matched to that of $K$ if every boundary point of $\operatorname{conv}K$ has exactly one supporting hyperplane.

We use Izmestiev's convention of *admissible* projective transformations: the entire convex hull of $K$ is mapped into the affine Euclidean space. In the first two questions $K\subset\mathbb R^d$ is compact, equal to the closure of its nonempty interior. The original proof of existence for cusp-free sets uses a projective volume functional. We retain that functional and determine its boundary minimizers.

# An exact criterion and attainable set

Let $C=\operatorname{conv}K$. For each nonconstant affine function $\ell$ with $\ell\ge0$ on $C$ and $\min_C\ell=0$, put $F_\ell=C\cap\{\ell=0\}$. If $$M_\ell=\int_K\ell(x)^{-d-2}\,dx<\infty,
\qquad
m_\ell=\frac{\int_K x\ell(x)^{-d-2}\,dx}{M_\ell}.$$ Finiteness and $m_\ell$ are invariant under positive rescaling of $\ell$. The strictly positive density on the interior ensures $m_\ell\in\operatorname{int} C$.

::: theorem
**Theorem 1**. *The set $\mathcal A$ of points $q$ for which some admissible projective transformation $P$ satisfies $P(q)=\gamma(P(K))$ is $$\mathcal A=\operatorname{int} C\setminus
\bigcup_{\ell:\,M_\ell<\infty}
 \operatorname{conv}\bigl(\{m_\ell\}\cup F_\ell\bigr).
\tag{1}$$ For $q\in\mathcal A$, the transformation is unique modulo affine postcomposition. In particular, every interior point is attainable if and only if $M_\ell=\infty$ for every supporting affine function $\ell$.*
:::

::: proof
*Proof.* An admissible projectivity maps convex hull to convex hull; the centroid of its image of $K$ is an interior point. Thus only $q\in\operatorname{int}C$ need be considered. Fix such a $q$. Up to affine postcomposition, every admissible projective transformation may be written $$P_y(x)=\frac{x-q}{1+y\cdot(x-q)},\qquad
y\in\operatorname{int}D_q,\qquad D_q=-(C-q)^\circ .$$ Indeed its denominator is uniquely normalized to value $1$ at $q$, with hyperplane of zeros the preimage of infinity. The compact convex body $D_q$ consists precisely of the parameters for which $\ell_y(x)=1+y\cdot(x-q)\ge0$ on $K$.

The determinant of $DP_y$ is $\ell_y^{-d-1}$ by the rank-one determinant formula. Therefore the volume of $P_y(K)$ is $$I_q(y)=\int_K\ell_y(x)^{-d-1}\,dx,$$ and its centroid is $\bigl(\int_K(x-q)\ell_y(x)^{-d-2}\,dx\bigr)/I_q(y)$. Since $P_y(q)=0$, matching centroids is equivalent to $\nabla I_q(y)=0$ in the interior.

Extend $I_q$ to $D_q$ by its nonnegative possibly infinite integral. Fatou's lemma proves lower semicontinuity; strict convexity on the finite domain follows from strict convexity of $t^{-d-1}$ for $t>0$ and positive measure of $K$ outside any hyperplane. Hence there is a unique finite minimizer, by compactness and $I_q(0)<\infty$.

Let $y_0\in\partial D_q$ and $\ell=\ell_{y_0}$. If $I_q(y_0)=\infty$, it does not minimize. If $I_q(y_0)<\infty$ but $M_\ell=\infty$, move toward $0$ by replacing $\ell$ with $\ell+t(1-\ell)$. On $\ell<1$ the negative difference quotients defining the right derivative decrease as $t\downarrow0$ to $-(d+1)(1-\ell)\ell^{-d-2}$; on $\ell\ge1$ the quotients are bounded. By monotone and dominated convergence, respectively, the right derivative is $-\infty$ (the divergence is already on $\ell\le1/2$). Such a $y_0$ cannot minimize either.

If $M_\ell<\infty$, the directional derivative along a segment toward any $s\in D_q$ is $$D I_q(y_0;s-y_0)=-(d+1) M_\ell (s-y_0)\cdot(m_\ell-q).$$ Dominated differentiation follows since the new denominator is at least $\ell/2$ on the first half of the segment. Thus, by convexity, $y_0$ minimizes precisely when $m_\ell-q$ is an outward normal to $D_q$ at $y_0$.

The normal cone consists of vectors $-\lambda(z-q)$ with $\lambda\ge0$ and $z\in F_\ell$. For completeness, if $w\ne0$ is such an outward normal, $H=h_{D_q}(w)=y_0\cdot w>0$; by polar duality $H=\gamma_{C-q}(-w)$, where $\gamma_{C-q}$ denotes the Minkowski gauge. Hence $z=q-w/H\in C$ and $\ell(z)=0$. Conversely the displayed vectors are outward normals by the definition of $D_q$. The minimizer condition is therefore $$q=\frac{m_\ell+\lambda z}{1+\lambda},
\qquad z\in F_\ell,\quad\lambda\ge0.$$ For an interior $q$, this means exactly $q\in\operatorname{conv}(\{m_\ell\}\cup F_\ell)$. Every supporting affine function can be normalized to $\ell(q)=1$ and then represents a boundary parameter. We have characterized every possible boundary minimizer; by uniqueness the minimizer is interior exactly when no such obstruction exists. This proves (1). ◻
:::

The Jacobian of a projectivity sending $\{\ell=0\}$ to infinity is a constant times $\ell^{-d-1}$. Thus the infinite-volume condition asked about in Problem 3 is sufficient. The correct necessary and sufficient condition uses the exponent $d+2$. In fact finite first absolute moment of that projective image is equivalent to $M_\ell<\infty$: near the support, the norm of its affine vector numerator is bounded below by a positive constant by invertibility of the homogeneous matrix, and away from the support all integrands are bounded.

# Sharp cusps: counterexamples to the proposed criteria

For $p>2$ let $K_p\subset\mathbb R^2$ consist of the rectangle $[1/2,1]\times[-2,2]$ and the three tubes $$0\le x\le1/2,\qquad |y-j\sqrt{x}|\le x^p/10,
\quad j\in\{-1,0,1\}.$$ This compact set is the closure of its connected interior: each tube joins the rectangle along a nontrivial interval. Every point with $x>0$ belongs to a nondegenerate triangle contained in $K_p$ with that point as vertex, since the rectangle has this property and the tube sides are separated smooth graphs locally away from $0$.

The only supporting line through the origin is $x=0$: if $a x+b y\ge0$ throughout $K_p$, testing $y=\pm\sqrt x$ as $x\downarrow0$ forces $b=0$. Every other support contacts $K_p$ at a point with $x>0$, where the inscribed triangle forces a divergent integral of the third inverse power of the supporting affine function (by homothety about its vertex), hence also of the fourth inverse power.

At $0<x<1/2$ the tubes are disjoint and their total vertical length is $(3/5)x^p$. Consequently $$\int_{K_p}x^{-3}\,dx\,dy<\infty,\quad p>2;
\qquad
\int_{K_p}x^{-4}\,dx\,dy<\infty
\quad\Longleftrightarrow\quad p>3.$$ For $p=5/2$, a projectivity sending $x=0$ to infinity has finite image area despite every point of $\operatorname{int}\operatorname{conv}K_p$ being attainable by the theorem. This refutes necessity in Problem 3.

For $p=4$, the only integrable support is $x=0$, its face is $\{0\}$, and the weighted centroid is $m=(a,0)$ with $0<a<1$ by symmetry and positivity. The precise excluded set within $\operatorname{int}\operatorname{conv}K_4$ is the segment $[0,m]$ intersected with that interior. Since the central tube and rectangle contain a neighborhood of $m$, the points $(a,\pm\delta)$ for small positive $\delta$ are attainable and belong to $K_4$, but their midpoint is not. Thus the attainable set is not convex and its intersection with $K_4$ cannot be represented as the intersection of $K_4$ with a convex set.

The proposed half-volume tail construction also fails. Sending the supporting line $x=0$ to infinity by $(x,y)\mapsto(1/x,y/x)$ gives finite positive area. Removing its half-area tail removes a positive-area subset of $K_4$ in the preimage, whereas the true excluded set has zero planar area. Formula (1), rather than a half-volume trimming rule, answers Problem 4.

# Unique supports do not guarantee a match with a finite cloud

We now answer Problem 5 negatively even for strictly convex bodies. In $\mathbb R\times\mathbb R^2$ take $$K=\{(x,z):0\le x\le1,\ |z|\le f(x)\},\qquad
f(x)=x^{9/10}(1-x)^{1/10}.$$ Consider the three distinct axial points $p_1=(0,0)$, $p_2=(1/3,0)$, $p_3=(2/3,0)$. Writing $a=9/10$, $b=1/10$, we have $f''=-abf/[x^2(1-x)^2]<0$ on $(0,1)$. Strict convexity follows from strict concavity of $f$ together with strict convexity of its disk sections. Away from the two poles the surface is regular and smooth. At the left pole, $f(x)/x\to\infty$ forces every supporting plane to have zero transverse component, and similarly at the right pole from $f(x)/(1-x)\to\infty$. Hence the boundary has precisely one support at every point, as required in Problem 5. The body is $C^1$, not $C^2$ at the left pole; the original question stipulates unique support, not higher smoothness.

Normalize the denominator of any admissible projectivity to $1+t x+v\cdot z$, using its value at $p_1$. Up to affine postcomposition its map is $(x,z)/(1+t x+v\cdot z)$. The transformed cloud remains axial. For $v\ne0$, pairing $z$ with $-z$ shows that the numerator of the body's transformed transverse centroid dotted with $v$ is strictly negative: $$w\big[(1+t x+w)^{-5}-(1+t x-w)^{-5}\big]<0
\quad(w=v\cdot z>0).$$ Both denominators are positive by admissibility. Therefore equality of the centroids requires $v=0$.

Then $t>-1$ and, setting $u=(1+t)x/(1+t x)$, we get $$x'=\frac{u}{1+t},\qquad
\frac{f(x)}{1+t x}=(1+t)^{b-1}u^a(1-u)^b .$$ Here $a+b=1$. Thus the transformed body is exactly a diagonal affine copy of $K$. Its original axial centroid, by the beta integral for disk-sectional area proportional to $x^{2a}(1-x)^{2b}$, is $$\frac{2a+1}{2a+2b+2}=\frac{7}{10}.$$ The transformed centroid coordinate is $7/[10(1+t)]$, while the cloud centroid is strictly less than $2/[3(1+t)]$: one point is still $0$, and each of the other two has coordinate strictly below $1/(1+t)$. This is a contradiction for every admissible parameter $t$.

The same construction works in every dimension $d\ge3$ by taking disk sections of dimension $d-1$ and choosing $a<1$ sufficiently close to one that $((d-1)a+1)/(d+1)>2/3$. There is no general-position requirement on the cloud in the original question.

# Scope and priority {#scope-and-priority .unnumbered}

The three questions above appeared together in 2014 and again in the 2023 journal paper. Izmestiev's variational formulation and existence theorem for cusp-free sets are the starting point; the exact boundary classification and counterexamples are the contributions here. The full catalogue and targeted literature searches, including an official 83,712-row Left to Solve export on 24 December 2026, found no exact earlier answer to these clauses. No claim is made about the other open questions of [@izmestiev], or about the finite-cloud problem under $C^2$ or stronger regularity.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot (Astra 6.2 Ultra) developed the boundary-minimizer characterization and the two explicit families, checked the exact 2014 and 2023 statements and screened priority sources.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot mathematical review independently verified the original Problems 3--5, the projective Jacobian and normal-cone classification, the connected cusp examples, and the strictly convex unique-support counterexample.
