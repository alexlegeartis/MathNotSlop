# Original question

A proper section meets both $\operatorname{int}K$ and $\partial K$. A convex quadric is the boundary of a convex component of the complement of the zero set of a real quadratic polynomial; wedges, slabs, and halfspaces use the corresponding degenerate equations. Soltan’s Theorem 3.3 (Soltan 2019) establishes the stated characterization if the line is nonrecessional, meaning all its parallel chords are bounded. He then asks about removing that restriction:

> “It is unknown whether Theorem 3.3 holds if the line $l$ is allowed to be recessional for $K$.” *Soltan, [*Characteristic properties of ellipsoids and convex quadrics*, after Theorem 3.3 (2019)](https://doi.org/10.1007/s00010-018-0620-1)*



**Theorem 1**. *Let $K\subsetneq\mathbb R^n$, $n\ge3$, be closed, full-dimensional, and convex. Let $p\in\operatorname{int}K$, let $l$ be any line through $p$, and let $\varepsilon>0$. If the boundary section of every proper two-plane through $p$ making angle less than $\varepsilon$ with $l$ is a convex quadric curve, then $\partial K$ is a convex quadric. Conversely, a convex quadric boundary has this section property.*



The converse is the usual restriction of a convex quadric to a proper secant plane; we prove the new implication.

# Reduction to an interior recession direction

Translate $p$ to $0$ and write $C=\operatorname{rec}K$. If a nonrecessional line is arbitrarily close to $l$, apply the old theorem to that line with a smaller angle bound. If $C\cup(-C)=\mathbb R^n$, a nonzero functional nonnegative on the proper cone $C$ shows that $C$ must be a halfspace: its strict positive halfspace cannot belong to $-C$. Here $K$ is a halfspace because it is invariant under the boundary subspace of $C$, and there is nothing to prove. Otherwise nonrecessional directions exist. If $l$ lies in the lineality $C\cap(-C)$, they approach $l$ by translating their vectors along $l$ and normalizing. Finally, if $l$ is one-way recessional, orient it by $e\in C\setminus(-C)$. A neighborhood of $e$ avoids $-C$. Unless $e$ is interior to $C$, nonrecessional directions in that neighborhood approach $e$.

We are left with $e\in\operatorname{int}C$ and $-e\notin C$. Use coordinates $(z,y)$ with $y$ along $e$. The solid is the epigraph of a finite convex function $f:\mathbb R^{n-1}\to\mathbb R$. Every vertical fiber is nonempty because $e$ is interior to the recession cone, and has a lower endpoint because $-e$ is not recessional and $K$ is closed.

# Obtain one algebraic graph patch

We state the graph lemma with degenerate conics included. The nondegenerate version also gives the projective step in the 2010 arbitrary-center problem; here the degeneracies cannot be discarded.



**Lemma 1**. *Let $U\subset\mathbb R^m$ be open and nonempty. If a continuous graph over $U$ lies on some conic on each local affine line interval in the base, then it lies on a real hyperplane or an absolutely irreducible real quadric over a nonempty open subset of $U$.*



#### Algebraization.

First prove by induction on $m$ that a nonzero polynomial vanishes on an open graph patch. The one-variable case is immediate. In a product box with coordinates $(t,z)$, if every $t$-line graph is affine, two anchor values determine it by affine interpolation. Otherwise choose a nonaffine $t$-line and five distinct points on it. If the conic is nondegenerate, any quadratic through these points is proportional to it by Bézout. If it is degenerate, the two nonvertical lines both contain an open interval of the graph; choose three points on one line and two on the other, off their intersection. Again a quadratic through them is unique up to scale, since it must contain both lines. Hence the five-point matrix with monomials $t^2,tw,w^2,t,w,1$ has rank five. The same holds for nearby $z$ by continuity.

In either case apply the induction hypothesis to the two or five anchor functions, shrinking the $z$-box successively. On a smaller box, discard factors depending only on $z$, take square-free parts over $\mathbb R(z)$, and avoid the leading coefficient, denominator, and discriminant zeros. The continuous anchor functions then select simple roots and are real analytic locally. Their germs generate a finite extension $E/\mathbb R(z)$. Affine interpolation in the two-anchor case, or the signed maximal minors in the five-anchor case, gives a nonzero polynomial in $E[t,w]$ which vanishes when $w$ is the original graph value. Its field norm over $\mathbb R(z)$ is a nonzero polynomial in $\mathbb R(z)[t,w]$ divisible by it over $E$. For example use the characteristic equation for multiplication by the polynomial, whose constant term is its norm up to sign. Clear denominators to get the induction claim.

#### Degree.

On an open graph patch one complex irreducible factor $P$ of an algebraizing polynomial vanishes, by a finite closed cover argument. It has a real normalization: distinct conjugate factors would have a common zero set of too small a dimension to project onto an open base. Shrink the patch to avoid the projection of $P=P_w=0$, which has complex dimension at most $m-1$; $P$ depends on $w$ since its projection is dominant. In particular $P_w\ne0$ on the patch. For $m\ge2$ take a general real hyperplane in the base which meets the patch. The inverse image on $P=0$ is geometrically irreducible by the morphism form of Bertini (Poonen and Slavov 2022, Theorem 1.8). A generic direction also preserves degree, since otherwise its defining linear form would divide the highest homogeneous part of $P$. The nonzero $w$-derivative excludes a higher power of the restricted factor. Iterate until a transverse line remains. Its vertical-plane polynomial shares an arc with a conic, so its original degree is at most two. This proves the lemma.

Choose a linear coordinate $x_n$ positive on the ray opposite $e$, and use the projective chart $$(x',x_n)\longmapsto (u,w)=(x'/x_n,1/x_n)\qquad(x_n>0).$$ The ray along $-e$ starts inside $K$ and exits at finite distance, and nearby rays do likewise, since $-e\notin C$. The transformed lower endpoint $w$ on these rays is finite, positive, and attained. Positivity follows because a zero limit would give points arbitrarily far along a single ray, making its direction recessional. The projective image in $w>0$ is convex and relatively closed. Its lower endpoint is convex and continuous on a small open base ball about $u=0$. For each line meeting this ball, its vertical plane corresponds to a proper two-plane through $p$ making angle less than $\varepsilon$ with $l$: the plane contains one of the chosen near-$-e$ rays. The hypothesis gives the conic required by the lemma. Undoing the projectivity yields a patch of $\partial K$, over an open set of rays from $p$, lying on a hyperplane or an absolutely irreducible real quadric.

# Continue an irreducible quadric patch

Let $q$ be the homogeneous quadratic form of an irreducible patch quadric $Q$, with rank at least three. Write $\widehat p,\widehat x$ for homogeneous point vectors and $\operatorname{rad}q$ for the kernel of its symmetric form. We have $\widehat p\notin\operatorname{rad}q$: otherwise every projective line through $p$ and a patch point lies on $Q$, so $Q$ vanishes on an open ambient set. Let $E_0$ be the affine part of $\mathbb P(\operatorname{span}(\widehat p,\operatorname{rad}q))$, of dimension at most $n-2$.

Suppose $x\in\partial K\setminus E_0$ and $Q(x)\ne0$. The images of $\widehat p,\widehat x$ in the nondegenerate quotient by $\operatorname{rad}q$ are independent. Their two-space has rank at least one and can be extended to a nondegenerate three-space. In rank two, add a nonisotropic vector from its orthogonal complement. In rank one, add a vector pairing nontrivially with the null direction of the two-space; in an orthogonal basis there the determinant is the negative of a nonzero diagonal entry times the squared pairing. Thus the restriction determinant is a nonzero polynomial in the third vector.

Anchor the two-plane through $p,x$ with a point from the patch. The available third points, varied along their rays, cover an open ambient set; hence one such section has nondegenerate $Q$-restriction. It is an admissible proper section and contains an open arc of the patch. Its section conic must agree with the $Q$-restriction by Bézout, forcing $Q(x)=0$, a contradiction. Thus $\partial K\setminus E_0\subset Q$, and then $\partial K\subset Q$ by continuity, as $E_0$ contains no relative open patch of a convex boundary.

There is no regular zero of $Q$ inside $K$: a nonrecessional line through one, transverse there to $Q$, would give two distinct boundary roots and the interior root of a nonzero quadratic. Nonrecessional directions form an open nonempty set in the present case. If an interior zero were singular, translating it to $0$ would make its affine polynomial a homogeneous quadratic. It cannot be semidefinite because its zero set would be a linear subspace, contrary to irreducibility and a regular real graph patch; an indefinite quadratic has regular zeros arbitrarily near its vertex. Hence there are no interior zeros. The open convex set $\operatorname{int}K$ is then a connected component of the complement of $Q$, as desired.

# Continue a hyperplane patch

A relative open patch of a convex boundary on a hyperplane forces it to be supporting: a supporting hyperplane at an interior point of the patch contains its entire tangent disk. Write this support as $y=a(z)$, where $a$ is affine, and let $A=\{z:f(z)=a(z)\}$. This is closed convex with interior. If it is the entire base, $K$ is a halfspace.

Otherwise fix $x\in\partial K$ off the support. Every admissible two-plane through $p,x$ anchored at the patch has one straight boundary segment on the support. Hence its conic is degenerate, with one line along the support and another containing $x$. The point $x$ is interior to a straight section segment, since it is not on the first line. Fix a supporting hyperplane $H_x$ at $x$; every such segment through $x$ lies in $H_x$. Their directions span $H_x$: projecting the open set of anchor vectors along $p-x$ onto the direction space of $H_x$ gives an open set of vectors (and $p$ is strictly off $H_x$). Choose $n-1$ independent two-sided segments. Their convex hull contains a relative neighborhood of $x$ in $H_x$, and $H_x$ is a nonvertical support graph for the finite epigraph. Thus $f$ is locally affine off $A$, and affine on each connected component of its complement.

If the complement is connected, let $b$ be its affine formula; $b$ is a global support since it agrees locally with $f$. Then $f=\max(a,b)$, yielding a convex quadric boundary. If the complement is disconnected, $A$ is a slab. Indeed each outside point lies in an open halfspace disjoint from $A$ by strict separation. Halfspaces from different components cannot meet, so their normals are opposite. Any disjoint halfspace with a nonparallel normal intersects both and connects the components, impossible. These halfspaces cover the complement, so $A$ is a slab (a halfspace has connected complement). A vertical plane through $p$ in a transverse direction crossing the slab sees three distinct affine pieces: one in the interior strip and one in each outer halfspace. The outer formulas cannot coincide, since their common affine difference with $a$ would be positive at both ends of a transverse interval, and hence positive in the middle, violating the supporting inequality. No conic contains intervals on three distinct lines. This contradiction proves the result.

# AI Usage

OpenAI Dot developed the recessional-epigraph reduction, the extension of five-point algebraization to degenerate conics, and the two global continuation arguments. The proof uses standard Bertini irreducibility and Soltan’s earlier nonrecessional theorem.

# AI Reviewers

An independent OpenAI reviewer checked the source question, the recession cases, algebraization and degree reduction, the rank-three continuation, and the supporting-plane and slab arguments.





Poonen, Bjorn, and Kaloyan Slavov. 2022. “The Exceptional Locus in the Bertini Irreducibility Theorem for a Morphism.” *International Mathematics Research Notices* 2022 (6): 4503–13. <https://doi.org/10.1093/imrn/rnaa182>.





Soltan, Valeriu. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93 (2): 371–413. <https://doi.org/10.1007/s00010-018-0620-1>.




