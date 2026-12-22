> For a relatively open subset of the boundary of a convex solid, is containment in a convex quadric equivalent to containment of every planar trace through some fixed interior point in a convex quadric curve? *Paraphrase of Soltan (Soltan 2012a, Problem 2, author manuscript p. 9), reproduced as Problem 3.1 in (Soltan 2019). Neither formulation assumes connectedness.*

#### Result.

The equivalence holds for every connected relatively open set. More precisely, under the sectional hypothesis either the whole set is contained in one convex quadric or each connected component lies in a supporting hyperplane. This disjunction need not be exclusive. For the literal formulation without connectedness the answer is no.

We use Soltan’s definition (Soltan 2019, Definition 1.1): a convex quadric is the boundary of a convex connected component of the complement of a quadric. In the plane the allowed curves include a line, two parallel lines, and the two boundary rays of a wedge, as well as the nondegenerate conics or their convex branches.

# Radial coordinates and regularity

Translate the interior point $p$ to $0$ and let $g$ be the convex gauge of the solid $K$. It is finite and continuous, and $u/g(u)$ is the unique boundary point on the positive ray of $u$ when $g(u)>0$. A ray with $g(u)=0$ has no finite boundary point: every finite point before the end of a ray from an interior point is interior, by convexity and an interior ball. Thus radial projection is a homeomorphism onto the open set of finite-ray directions. In a direction chart $\ell(u)=1$ set $f(u)=g(u)>0$. The $m=n-1$ affine base coordinates give an ordinary convex function $f$; the projective coordinates $[u:f(u)]$ identify its graph with the physical patch. A line in the base gives a vertical graph plane corresponding to a physical plane through $0$. Equations of degree two and the distinction between an irreducible conic and a pair of lines pass both ways. A local graph interval in a pair of lines is affine or has just one corner, since it is continuous and convex.

For the converse, suppose $\Omega\subset\partial C$ for a solid convex quadric $C$. A plane $S$ through $p$ meeting $\Omega$ must also meet $\operatorname{int}C$. Otherwise separation of $S$ from $\operatorname{int}C$ gives a supporting hyperplane of $C$ containing $S$. It contains $p$ and cannot locally support $\partial K$ at any point of $\Omega$: nearby radial directions on either side give boundary points on both sides. The boundary section of $C$ by this proper plane is a convex quadric curve by the restriction lemma (Soltan 2012a, Lemma 1).

A point of the gauge graph will be called curved if some line through it has a local graph interval in a nondegenerate conic. That interval has no vertical tangent, since a nonsingular conic with such a tangent cannot be a graph on both sides of that abscissa. Choose five distinct nearby points on the interval, sampled at fixed offsets in the base. They determine the conic up to a scalar (parametrizing the conic reduces uniqueness to a polynomial of degree at most four). A nonzero normalization minor of the five-by-six quadratic evaluation matrix persists under small changes of base point and direction. The normalized conic coefficients vary continuously and the conics remain nondegenerate. In particular curved points form an open set.

At any such point choose $m$ linearly independent directions from this open family of directions. Implicit differentiation of their conic equations, holding the coefficients fixed on each individual line, gives the corresponding first derivatives of $f$ as continuous functions of the base point. All sample points can be chosen in the open curved set. If $f$ is $C^k$ there, the conic coefficients and therefore these spanning first derivatives are $C^k$. Induction gives $C^\infty$ on the curved set. A convex nondegenerate conic graph has strictly positive second derivative in the relevant direction.

For a smooth conic graph $h$ we use Monge’s relation (Merker and Nurowski 2023, sec. 4.2): $$9(h'')^2h^{(5)}-45h''h'''h^{(4)}+40(h''')^3=0. \tag{1}$$ It follows directly by solving the quadratic equation for $h$: a non-affine branch is affine plus a multiple of the square root of a quadratic, or is a quadratic divided by an affine function. In both cases $\lvert h''\rvert^{-2/3}$ is quadratic; differentiate three times. For an affine graph (1) is immediate. The relation applies to concave conic graphs too.

# A curved trace forces one quadric

#### Hessian rank at least two.

Work on a small ball of curved points with $H=D^2 f$ of rank at least two. Write $H(v)=D^2 f[v,v]$ and $T(v)=D^3 f[v,v,v]$. At a fixed base point (1) in all directions says $H\mid T^3$ as polynomials in $v$. A real positive semidefinite quadratic form of rank at least two is irreducible over $\mathbb R$. Hence $T(v)=3b(v)H(v)$ with a unique smooth covector $b$. For example, at a fixed $v_0$ with $H(v_0)>0$, use the identity and its derivative in $v$ to solve smoothly for $b$. Polarization gives $$\partial_k H_{ij}= b_iH_{jk}+b_jH_{ik}+b_kH_{ij}.$$ Put $B_{li}=\partial_l b_i-b_l b_i$. Commuting derivatives of $H$ gives $$B_{li}H_{jk}-B_{ki}H_{jl}+B_{lj}H_{ik}-B_{kj}H_{il}
 +(B_{lk}-B_{kl})H_{ij}=0.$$ At a point diagonalize $H$. With $i=j=l=r$, $H_{rr}>0$ and $k=t\ne r$, this gives $B_{rt}=3B_{tr}$, so both entries vanish if $H_{tt}>0$ as well. With $k=j$, $H_{jj}>0$, and $i,l\ne j$, it gives $B_{li}H_{jj}=B_{jj}H_{il}$. This kills the remaining off-diagonal entries (choose a positive $j$ distinct from the pair) and shows $B=\mu H$, including on null coordinates.

Thus $b=d\phi$ locally. Set $s=e^{-\phi}>0$, so $D^2s=-s\mu H$. Commuting derivatives and using rank at least two shows $s\mu=\nu$ is constant: the gradient of $s\mu$ is proportional to every nonzero column of $H$ unless it is zero. Consequently $L=s+\nu f$ is affine. The third derivative in every direction of $Lf-\nu f^2/2$ is $sT(v)+3\,Ds[v]H(v)=0$. Thus $Q_0=Lf-\nu f^2/2$ is quadratic and the graph lies in $$\nu z^2/2-L(u)z+Q_0(u)=0 .$$ The $z$-derivative is $-s$ on the graph. The equation is irreducible, since a regular real patch of two linear factors would be flat (conjugate nonreal factors have no regular real zero).

#### Hessian rank one.

If no curved point has rank at least two, the curved set has constant rank one. Locally, write $\nabla f(x)=a(t(x))$ where $t$ is a scalar submersion and $a'\ne0$. By choosing a product chart with connected fibers, $f(x)-a(t)\cdot x=c(t)$ also factors through $t$, since its differential is $-x\cdot da$. Set $r(t)=(a(t),c(t))$. For a base line $x=P+\sigma V$ transverse to the fibers, and for nearby choices of $P,V$, the graph is a nondegenerate conic. Its tangent slope and intercept $$\bigl(V\cdot a(t),\ P\cdot a(t)+c(t)\bigr)$$ therefore describe the nondegenerate dual conic on a common smaller $t$-interval. The first coordinate has nonzero derivative, by transversality. An open set of arbitrary linear functionals $A,B$ on the space of $r$ also projects $r$ to conics: subtract a multiple of $B$ from $A$ to make its last coefficient zero and rescale $B$ to make its last coefficient one. This reduces to the displayed transverse projections. Invertible linear changes in the target preserve conics.

At a fixed $t$, apply (1) to the graph $B(r)$ over $A(r)$. After clearing powers of $A(r')$ it is a polynomial in the coefficients of $A,B$. Since it holds on an open set, it holds for all pairs with $A(r')\ne0$. Choose $A(r')=1$ and $B(r')=B(r'')=0$. The second graph derivative is zero and the third is $B(r''')$; hence $B(r''')=0$. This gives $r'''\in\operatorname{span}(r',r'')$. For a smooth transversal $x(t)$, one has $c'=-a'\cdot x$ and $a'=H x'\ne0$. If $r''$ were proportional to $r'$, differentiation would give $a'\cdot x'=0$, contrary to $x'^{\mathsf T}Hx'>0$. Thus the coefficients expressing $r'''$ by $r',r''$ are smooth. Uniqueness for the linear vector differential system shows that $r$ lies in a fixed affine two-plane. A transverse projection as above identifies that plane with the plane of a nondegenerate conic.

In homogeneous tangent-plane coordinates $(a,c,-1)$ this is a conic in the projectivization of a three-dimensional linear space $W$. For a point $(x,z)$ on the graph, evaluation $(a,c,w)\mapsto a\cdot x+c+wz$ on $W$ annihilates the corresponding conic point and its first derivative. It does not annihilate the second derivative, whose evaluation is $-a'\cdot x'\ne0$. This evaluation therefore lies on the dual conic in $\mathbb P(W^*)$. Restriction to $W$ is surjective in homogeneous evaluation coordinates, so the pulled-back equation is a genuine rank-three quadratic equation, regular on the patch.

#### Propagation and the convex sheet.

Either rank argument gives a physical quadric $Q$ on an open patch. Fix an interior point $x_0$ there with $H\ne0$ and choose its direction chart. For all $y\in\Omega$ outside a proper linear subspace, the base line induced by $\operatorname{span}(x_0,y)$ through the chart point of $x_0$ has direction $v=y-\ell(y)x_0/\ell(x_0)$ with $H(v,v)>0$. The curve supplied by the hypothesis in that plane contains the local nondegenerate conic arc of $Q$. Uniqueness of its quadratic equation shows $y\in Q$. These $y$ are dense by openness of the radial chart, so $\Omega\subset Q$.

The physical quadric is locally supported at a regular point by the convexity of $K$. Soltan’s local-support classification (Soltan 2019, Theorems 2.1–2.2 and Corollary 2.1) now leaves an ellipsoid, a paraboloid, a double elliptic cone or a two-sheet elliptic hyperboloid, possibly with cylinder directions. The ellipsoid and paraboloid already give a single convex quadric. In the other cases normalize the branch through the curved patch to $t=\sqrt{c+|x|^2}$, with $c=0$ or $1$. Its tangent halfspaces at patch points support $K$ on the convex side, because nearby patch points lie strictly on that side. For $c=1$ any one of these halfspaces excludes the opposite sheet: $1+x_0\cdot x+\sqrt{1+|x_0|^2}
\sqrt{1+|x|^2}>0$. For $c=0$, an opposite-sheet point satisfying $t\ge u\cdot x$, $|u|=1$, has $x$ on the nonpositive $u$-ray. Two distinct tangent directions from the open patch exclude all such points except the common vertex subspace, which is on the chosen nappe too. Thus $\Omega$ lies on one convex quadric.

# Flat traces and sharpness

Suppose no curved chart exists. If a local line has a genuine corner at a chart point $x_0$ in direction $v$, take $\delta>0$ small. The Jensen inequality for the triple $x_0-\delta v,x_0,x_0+\delta v$ is strict, and persists on nearby lines at nearby directions. For lines starting near $x_0-2\delta v$, the triple at parameters $\delta,2\delta,3\delta$ is therefore strict. A line has at most one corner, so its graph is affine near the starting point. Choose independent such directions through $x_0-2\delta v$. A subgradient there agrees with $f$ on short symmetric segments in all these directions; by convexity their hull is a neighborhood of affinity. Reversing $v$ gives a second open affine patch near $x_0+2\delta v$. A line parallel to $v$ through a small neighborhood of $x_0$ meets both patches of distinct slopes, so in between its trace is their maximum. This gives a local wedge.

The two physical flat patches lie in supporting hyperplanes $H_1,H_2$ of $K$. For every generic $y\in\Omega$, the physical plane through the interior point, the corner and $y$ crosses the wedge transversally near the corner, giving an interval in each of two different lines. A quadratic vanishing on both intervals must have both line factors. Thus $y\in H_1\cup H_2$, and by angular density this holds for every $y\in\Omega$. The boundary of the intersection of the two supporting halfspaces is a convex quadric containing $\Omega$. If there is no corner and no curvature, all local line sections are affine. Then the supporting hyperplane is locally constant, and hence constant on each connected component.

For sharpness take $K=[-1,1]^3$, $p=0$, and let $\Omega$ be the union of the three open squares $x_i=1,\ \lvert x_j\rvert<1/4$ for $j\ne i$. If $a\cdot x=0$ is a plane through $0$, choose $i$ maximizing $\lvert a_i\rvert$. The plane misses square $i$, since the other contributions have sum of absolute values at most $\lvert a_i\rvert/2$. The trace in at most two squares lies in the boundary of their corresponding supporting halfplanes in the section plane, hence in a convex quadric curve. But a quadratic vanishing on three open planar patches would have the three distinct linear factors $x_i-1$. This contradicts degree two and disproves the unrestricted equivalence.

# Related Work

Soltan’s three-dimensional partial result (Soltan 2012b, Lemma 4.2) assumes a line-free strictly convex solid and an entire bounded sectional ellipse in the open set. It uses full ellipses and finite conic interpolation. Here local conic arcs themselves yield regularity; the argument treats every dimension, includes nonsmooth wedges and flat patches, and needs no complete sectional ellipse. The whole-boundary characterization (Soltan 2019, Theorem 3.2) has a different hypothesis and does not address these local traces.

# AI Usage

OpenAI Dot developed the reciprocal-gauge chart proof, including the regularity argument, the rank-one dual-conic construction and the flat-wedge propagation. It also constructed the disconnected example. The proof uses no computer calculation.

# AI Reviewers

An independent OpenAI reviewer checked the original formulation, the projective chart and regularity step, both Monge rank arguments, wedge propagation and the single-sheet conclusion. The reviewer also located Soltan’s precise earlier partial result.





Merker, Joël, and Paweł Nurowski. 2023. “Five-Dimensional Para-CR Manifolds and Contact Projective Geometry in Dimension Three.” *Annali Della Scuola Normale Superiore Di Pisa, Classe Di Scienze* 24: 551–81. <https://users.fuw.edu.pl/~nurowski/joel_pawel2.pdf>.





Soltan, Valeriu. 2012a. “Convex Quadrics and Their Characterizations by Means of Plane Sections.” In *Bridging Mathematics, Statistics, Engineering and Technology*, 24:131–45. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-1-4614-4559-3_12>.





———. 2012b. “Convex Solids Whose Point-Source Shadow-Boundaries Lie in Hyperplanes.” *Journal of Geometry* 103: 149–60. <https://doi.org/10.1007/s00022-012-0114-6>.





———. 2019. “Characteristic Properties of Ellipsoids and Convex Quadrics.” *Aequationes Mathematicae* 93: 371–413. <https://www.researchgate.net/publication/329744219_Characteristic_properties_of_ellipsoids_and_convex_quadrics_Aequationes_Math_93_2019_no_2_371-413>.




