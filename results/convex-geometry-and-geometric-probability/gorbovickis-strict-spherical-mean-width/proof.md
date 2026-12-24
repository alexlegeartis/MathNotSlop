# Proof

# Statement

Let $p_i,q_i\in S^{d-1}$, $1\le i\le m$, with $p_i\cdot p_j\ge q_i\cdot q_j$ for every pair. Define $F(p)$ to be normalized spherical measure of the negative polar $\{x\in S^{d-1}:x\cdot p_i\le0\text{ for all }i\}$. Bezdek--Connelly [@bc] establish weak monotonicity; Gorbovickis [@gorb Remark 1.7] asks for its strict version.

::: theorem
$F(q)\le F(p)$, and equality holds if and only if the Gram matrices coincide or $F(p)=0$. In particular, a noncongruent expansion of a configuration contained in an open hemisphere strictly increases the spherical mean width (equivalently, decreases its polar solid angle).
:::

If $F(p)=0$, the vectors do not lie in an open hemisphere, so a nontrivial nonnegative linear combination of them equals zero by separation. The same combination of $q_i$ has squared norm no greater, hence vanishes. Thus $F(q)=0$. Congruent lists trivially give equality. Assume henceforth $F(p)>0$ and different Gram matrices.

# A changed extreme-ray edge

Set $w_i=(p_i,q_i)$ in $\mathbb R^{2d}$, $S=\operatorname{span}\{w_i\}$, and $C=\operatorname{cone}\{w_i\}$. This cone is pointed and full dimensional in $S$: a vector $(v,0)$ pairs strictly positively with all $w_i$ by the open hemisphere property. Retain one representative for each extreme ray of $C$. Each removed constraint is a nonnegative linear combination of retained ones in both coordinates, and hence remains redundant throughout the interpolation.

The symmetric bilinear form $B((x,y),(x',y'))=x\cdot x'-y\cdot y'$ on $S$ is nonzero, has $B(w_i,w_i)=0$ and all $B(w_i,w_j)\ge0$. We claim some two-dimensional face of $C$ has generators $w_i,w_j$ with $B(w_i,w_j)>0$. To see this, take a compact affine section of $C$ by a hyperplane strictly positive on its rays. Its vertices correspond to the rays and its edges to the two-dimensional faces. If $B$ vanished on all pairs defining edges, then for each vertex $i$ the functional $B(w_i,\cdot)$ would vanish on its own ray and every adjacent ray. These span $S$, since the incident edge directions span the direction space of the section (the tangent cone at a vertex has full relative dimension). Thus each such functional is zero; since the rays span $S$, this contradicts $B\ne0$.

# Strict volume derivative

For $0<t<1$ put $w_i(t)=(\sqrt{1-t}p_i,\sqrt t q_i)$ and $S_t=\operatorname{span}\{w_i(t)\}$. This is an invertible linear deformation of $C$ in its span: the faces and ray incidences are fixed, and $r=\dim S_t=\dim S$. The relative spherical polar $Y_t$ in the unit sphere of $S_t$ is a full-dimensional pointed spherical polytope. Its facets are the retained extreme constraints; each two-dimensional cone face corresponds to a ridge with positive relative volume. Smooth orthonormalization of a fixed basis under this deformation identifies $S_t$ with $\mathbb R^r$.

At the ridge corresponding to a pair $i,j$, the interior angle is $\alpha_{ij}(t)=\pi-\arccos(w_i(t)\cdot w_j(t))$, with derivative $$\alpha'_{ij}(t)=-\frac{B(w_i,w_j)}{\sqrt{1-(w_i(t)\cdot w_j(t))^2}}\le0.$$ It is strictly negative for the pair from the edge lemma. For $r\ge3$, the spherical Schläfli formula [@bc Theorem 2] gives $$\frac{d}{dt}\operatorname{vol}_{r-1}(Y_t)
 =\frac1{r-2}\sum_{\text{ridges }ij}
     \operatorname{vol}_{r-3}(Y_t^{ij})\alpha'_{ij}(t)<0.$$ For $r=2$, the polar is an arc of length $\pi-\arccos(w_i(t)\cdot w_j(t))$, with the same strict conclusion. Rank one cannot have distinct Gram matrices.

Let $G$ be standard Gaussian in $\mathbb R^{2d}$. Its projection onto $S_t$ is standard Gaussian there, so the probability of all $G\cdot w_i(t)\le0$ is precisely the relative normalized polar volume. This probability is continuous on $[0,1]$ by coupling the same $G$ and dominated convergence: for each fixed $t$, every $G\cdot w_i(t)$ is a nondegenerate normal. In particular the endpoint values are $F(p),F(q)$ even when rank drops. Strict decrease throughout the interior proves $F(p)>F(q)$.

#### Scope and prior.

The weak polar theorem and Schläfli mechanism are due to Bezdek--Connelly; the new edge argument gives strictness and the full equality criterion. The zero-angle exception is necessary, e.g. $p=(e_1,-e_1,e_2,e_2)$ and $q=(e_1,-e_1,e_2,-e_2)$ in any ambient dimension at least two. Within an open hemisphere, the probability a uniformly oriented great hypersphere meets the spherical convex hull is $1-2F$, giving the usual mean-width formulation. No arbitrary spherical-cap or Euclidean union-volume strictness is asserted.

#### AI Usage.

OpenAI Dot derived the changed-edge lemma and strict relative-volume argument.

#### AI Reviewers.

Independent mathematical and primary-source review checked the face span, rank, degeneracy and endpoint cases.
