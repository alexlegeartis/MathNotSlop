# Small almost-symmetry shells and the failure of simplex minimality (2014)

[Full typeset proof and bibliography](note.pdf) · [Source](note.tex) · [References](refs.bib)
## The questions
In a [2014 MathOverflow post](https://mathoverflow.net/questions/160754/an-affine-invariant-of-convex-bodies), Álvarez Paiva (ap) considers a compact convex body $K\subset\mathbb R^d$, $0\in\operatorname{int}K$, and the quantities
$$
 R(K,\lambda)=\{T\in GL(d,\mathbb R):\lambda^{-1}K\subset TK\subset\lambda K\},
 \qquad
 \rho(K,\lambda)=\int_{R(K,\lambda)}\frac{dT}{|\det T|^d}.
$$
His Question 2 asks for asymptotic affine invariants as $\lambda\downarrow1$; Question 4 asks whether simplices minimize $\rho$, at least in the plane. A pointed affine image is normalized by moving its distinguished point to the origin. He also suggests taking the barycenter or Santaló point as this point to obtain ordinary affine invariants. His separate Question 3 about planar ellipse maximality was subsequently answered by Phal and Gemini (phal). Their result is not the minimization or small-shell result proved here. We make no assertion about the distinct homotopy invariant in Questions 5 and 6.

> asymptotics (or derivatives) of $\rho(K,\lambda)$ as $\lambda\rightarrow1$.
>
> This would suggest that simplices minimize $\rho$. Can this be verified at least in dimension 2?
>
> [Álvarez Paiva (2014), Questions 2 and 4](https://mathoverflow.net/questions/160754/an-affine-invariant-of-convex-bodies)

## The exact asymptotic
Let $V=M_d(\mathbb R)$ with Frobenius inner product. Write
$$
 G=\operatorname{Aut}_{\rm lin}(K),\quad \mathfrak g=\operatorname{Lie}(G),\quad
 N=\mathfrak g^\perp,\quad m=d^2-\dim G,
$$
and give $G$ the right-invariant Riemannian volume $\nu_G$ induced by the Frobenius metric at the identity (counting measure when $G$ is finite). Define
$$
 \mathcal C_K=\{(u,x)\in K^\circ\times K:u\cdot x=1\},\qquad
 q_K(A)=\max_{(u,x)\in\mathcal C_K}|u\cdot Ax|,\qquad
 D_N=\{A\in N:q_K(A)\le1\}.
$$
The usual polar is $K^\circ=\{u:u\cdot x\le1\ \forall x\in K\}$.

**Theorem.**
The kernel of the seminorm $q_K$ is exactly $\mathfrak g$, and
$$
 \lim_{t\downarrow0}\frac{\rho(K,1+t)}{t^m}
 =\nu_G(G)\operatorname{vol}_m(D_N)\in(0,\infty).
 \tag{1}
$$
Both the exponent and the coefficient are affine invariants of the pointed body.

**Proof.**
Put $F(T)=\max_{u\in K^\circ,x\in K}u\cdot Tx$. This nonnegative continuous gauge is submultiplicative because $TK\subset F(T)K$. The shell is characterized by $F(T),F(T^{-1})\le1+t$. The inclusions $rB\subset K\subset RB$ bound both $\|T\|$ and $\|T^{-1}\|$ uniformly for $t$ bounded. In particular $G=R(K,1)$ is a compact subgroup of $GL(d,\mathbb R)$, hence a compact Lie group by the closed-subgroup theorem. For sufficiently small $t$, the entire shell lies in any prescribed neighborhood of $G$, by compactness and continuity.

For $A$ in any bounded set, uniformly as $t\downarrow0$,
$$
 F(I+tA)=1+t M(A)+o(t),\qquad
 M(A)=\max_{(u,x)\in\mathcal C_K}u\cdot Ax .
$$
The lower bound follows by maximizing over active pairs. Any maximizing pair for the left side satisfies $1-u\cdot x=O(t)$ uniformly, so by compactness its distance from $\mathcal C_K$ is $o(1)$; this gives the upper bound. Lipschitz continuity of $F$ on the matrix space and the exponential expansion now give
$$
 H(A):=\max(F(e^A),F(e^{-A}))-1=q_K(A)+o(\|A\|).
 \tag{2}
$$
If $A\in\mathfrak g$, (2) gives $q_K(A)=0$. Conversely, if $q_K(A)=0$, then $F(I+hA)=1+o(|h|)$ for either sign of $h$. For any real $s$, submultiplicativity implies
$$
 F(e^{sA})=\lim_{j\to\infty}F((I+sA/j)^j)
 \le\lim_{j\to\infty}F(I+sA/j)^j=1.
$$
The same estimate for $-s$ proves $e^{sA}K=K$; hence $A\in\mathfrak g$. Thus $q_K$ is a norm on $N$, so $D_N$ is compact with positive $m$-volume.

The map $\Phi(A,g)=e^A g$ gives a smooth diffeomorphism of a small neighborhood $U\subset N$ of zero times $G$ onto an open neighborhood of $G$. Its differential at $(0,g)$, in right-translated tangent coordinates, is $(A,X)\mapsto(A+X)g$, invertible since $V=N\oplus\mathfrak g$. For global injectivity after shrinking $U$, otherwise there exist distinct pairs $(A_j,g_j),(B_j,h_j)$, with $A_j,B_j\to0$, having equal images. Then $h_jg_j^{-1}=e^{-B_j}e^{A_j}\to I$, contradicting local injectivity near $(0,I)$. The differential remains invertible on sufficiently small $U$ by right translation and continuity.

The pullback of Haar measure is $J(A)\,dA\,d\nu_G(g)$: right invariance removes dependence on $g$, and at identity the orthogonal direct sum gives $J(0)=1$. Since $e^AgK=e^AK$, for small $t$ the shell has exactly the condition $H(A)\le t$ in these coordinates. By (2) and the norm lower bound on $N$, such $A$ have $\|A\|=O(t)$. Scale $A=tZ$. The indicators of $H(tZ)\le t$ converge to those of $q_K(Z)\le1$ except on the null boundary of $D_N$. They have uniformly bounded support and $J(tZ)\to1$ there. Dominated convergence gives (1). Finally conjugation by a linear isomorphism preserves Haar measure and carries one pointed shell to its affine image, proving invariance.


For a full-dimensional polytope $P$ with normalized facet inequalities $u_i\cdot x\le1$ and vertices $v_j$, its group is finite and
$$
 D(P)=\{A: |u_i\cdot A v_j|\le1\quad\text{if }u_i\cdot v_j=1\}.
 \tag{3}
$$
Indeed each polar-support pair is a convex combination of incident facet-vertex pairs: equality $u\cdot x=1$ forces all terms with positive weights in the double convex combination to be equalities. Thus (1) becomes $\rho(P,1+t)\sim |G|\,\operatorname{vol}_{d^2}(D(P))t^{d^2}$. The finitely many active forms separate matrices since each vertex's incident normals span $\mathbb R^d$, and the vertices span $\mathbb R^d$.

## A simplex need not minimize the shell measure
**Theorem.**
For every $d\ge2$ and every continuous affine-equivariant interior center $p$, there is a polytope with that center at zero whose $\rho(K,1+t)$ is strictly smaller than that of the centered simplex for all sufficiently small $t>0$. In fact, for the truncations below,
$$
 \lim_{\epsilon\downarrow0}\lim_{t\downarrow0}
 \frac{\rho(K_\epsilon,1+t)}{\rho(S,1+t)}
 =\frac{1}{(d+1)!}.
 \tag{4}
$$

**Proof.**
Let $T=\operatorname{conv}(0,e_1,\ldots,e_d)$, $S=T-p(T)$. The affine permutations of the vertices fix $p(T)$ by equivariance, so this is the centroid and $|\operatorname{Aut}_{\rm lin}(S)|=(d+1)!$. Put $r_i=i\epsilon$ and, for $0<\epsilon<1/(2d)$, let
$$
 P_\epsilon=\{x_i\ge0,\ \sum_i x_i\le1,\ \sum_i x_i/r_i\ge1\},
 \qquad K_\epsilon=P_\epsilon-p(P_\epsilon).
$$
Its vertices are $a_i=e_i,\ b_i=r_ie_i$. It is just the simplex with vertex zero truncated asymmetrically, and $K_\epsilon\to S$.

For $d\ge3$, the two simplex facets $\operatorname{conv}(a_i)$, $\operatorname{conv}(b_i)$ are distinguished by having $d$ vertices rather than $2(d-1)$ on every other facet. Edges between these facets are exactly $[a_i,b_i]$, as follows from the facet incidence of this simple polytope. Their supporting lines meet at zero. Every affine automorphism therefore fixes zero, permutes these lines and preserves the inner-to-outer ratio $r_i$ on each. Since these ratios are distinct, it fixes all vertices and is the identity. For $d=2$, the four triangles obtained by omitting one vertex have distinct areas
$$
 (1-2\epsilon)/2,\quad (1-\epsilon)/2,\quad
 \epsilon(1-2\epsilon)/2,\quad \epsilon(1-\epsilon)
$$
for $0<\epsilon<1/10$. An affine automorphism preserves area in absolute value, hence fixes each omitted vertex and is again the identity. In all dimensions $|\operatorname{Aut}_{\rm lin}(K_\epsilon)|=1$.

We claim $\operatorname{vol}(D(K_\epsilon))\to\operatorname{vol}(D(S))$. In (3), every original simplex incidence is approached by a retained incidence. In particular an original coordinate facet's incidence with zero is approached via $b_j$ for any $j\ne i$. The opposite facet's vertices are retained. The centered normalized old normals converge to those of $S$. Writing $p_\epsilon=p(P_\epsilon)$, the new cut-facet normal is
$$
 -\frac{(1/r_i)_i}{\sum_i p_{\epsilon,i}/r_i-1}
 \longrightarrow
 -\frac{(1/i)_i}{\sum_i p(T)_i/i}.
$$
This is a convex combination of the old normalized normals $-e_i/p(T)_i$, with weights proportional to $p(T)_i/i$. All cut vertices converge after centering to $-p(T)$, an old vertex incident to all these coordinate facets. Thus every limiting new inequality is implied by the original system, and the finite systems in (3) converge to that for $S$. The original active forms separate matrices, so their approximations give uniform boundedness of $D(K_\epsilon)$. Every interior point of $D(S)$ eventually satisfies all approximated inequalities and every exterior point eventually violates one. The boundary is null; dominated convergence proves the volume claim.

Apply (1) with the finite groups: for fixed small $\epsilon$, the inner limit in (4) equals $\operatorname{vol}(D(K_\epsilon))/((d+1)!\operatorname{vol}(D(S)))$. This tends to $1/(d+1)!$. Hence choose a sufficiently small fixed $\epsilon>0$; the ratio is then strictly below one for all sufficiently small $t>0$. All simplices centered by $p$ are linearly equivalent, so this disproves their asserted minimum, in particular in dimension two. Both the centroid and Santaló point satisfy the hypotheses on $p$.


## If the distinguished point is arbitrary
For $d\ge2$ and every fixed $\lambda>1$, the infimum over arbitrary pointed bodies is zero and is not attained, already within different pointings of a single simplex. Indeed let $p_j\in\operatorname{int}T$ tend to a point $p_0$ in the relative interior of one facet, and let $L_j=T-p_j$. The difference body $L_j-L_j=T-T$ is fixed. The two shell inclusions imply the same inclusions for this difference body, so all shells lie in a fixed compact subset of $GL$. Any matrix lying in infinitely many of them satisfies the limiting inclusions for $L_0=T-p_0$. The cone generated by $L_0$ is a closed halfspace through zero. Taking cones in the limiting inclusions shows that the matrix preserves this halfspace, hence its boundary hyperplane. This condition is Haar-null in $GL(d,\mathbb R)$ when $d\ge2$. Dominated convergence gives $\rho(L_j,\lambda)\to0$. But every genuine pointed body has a shell containing an open neighborhood of the identity for $\lambda>1$, hence positive Haar measure. This settles the arbitrary-point interpretation without mistaking it for the centered-body conjecture.

## Related Work
The 2026 proof by Phal and Gemini (phal) addresses the distinct planar ellipse maximum in Question 3. The proof here uses support functions, the compact automorphism group and local Haar measure to evaluate a different asymptotic invariant; the asymmetric truncation also disproves the proposed minimum. No assertion is made for Questions 5–6 or the full minimizer classification at fixed shell width.

## AI Usage
OpenAI Dot developed this note. AI was used for problem selection, literature and priority screening, mathematical derivation, and exposition.
## AI Reviewers
A separate independent review by the OpenAI Dot checked the primary statement, the uniform directional expansion, Lie-algebra and transverse-Haar calculations, truncation incidence and symmetry arguments, and the arbitrary-point limit on 25 December 2026. No formal proof or human independent review is claimed.
