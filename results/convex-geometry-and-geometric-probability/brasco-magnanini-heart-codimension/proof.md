# Codimension of the heart of a convex body (2012)

Note 1346. Alexey Kravatskiy

Research led by OpenAI Dot

First published 24 December 2026; revised 1 January 2027

## Abstract

We prove Brasco and Magnanini's 2012 conjecture about the dimension of the heart of a convex body. If $M$ is its centroid and $E$ is the span of its mirror symmetry normals, the heart has affine hull $M+E^\perp$ and contains a ball of positive relative radius about $M$. A symmetric folded cap controls transport under reflection. An elementary compact-group argument gives a linear lower bound for this transport in terms of the distance from the orthogonal symmetry group.

Let $K\subset\mathbb R^N$ be compact and convex with nonempty interior. For a unit vector $u$ and a real number $a$, write

$$
 R_ux=x-2\langle u,x\rangle u,\qquad
 T_{a,u}x=R_ux+2au,\qquad
 C_{a,u}=\{x\in K:\langle u,x\rangle\ge a\}.
$$

The folding threshold $t_K(u)$ is the least $a$ for which $T_{a,u}C_{a,u}\subset K$. This level exists: admissibility is equivalent to requiring

$$
 x-2\max(\langle u,x\rangle-a,0)u\in K\quad (x\in K),
$$

a closed condition in $a$. It holds above the support of $K$ in direction $u$ and fails for all sufficiently negative levels because $K$ is nonempty and bounded. The infimum of admissible levels is thus attained. If $a$ is admissible and $b\ge a$, then for each $x\in C_{b,u}$, the point $T_{b,u}x$ belongs to the segment joining $x$ and $T_{a,u}x$. Convexity therefore makes $b$ admissible too.

The heart is the intersection

$$
 H(K)=\{x:\langle u,x\rangle\le t_K(u)\text{ for every unit }u\}.
$$

It is contained in $K$: if $x\notin K$, let $v\in K$ be a nearest point. Minimizing the squared distance along segments from $v$ to $w\in K$ gives $\langle x-v,w-v\rangle\le0$. Thus $u=(x-v)/|x-v|$ is a supporting normal at $v$. Folding at $\langle u,v\rangle$ fixes its cap, so $t_K(u)\le\langle u,v\rangle<\langle u,x\rangle$. This excludes $x$ from $H(K)$.

This is the folded core of O'Hara [3, arXiv v1, Definition 4.4, pp. 18–19] and the heart of Brasco, Magnanini and Salani [2, Section 4.1, (4.1)]; convexity gives the equivalence with the all-higher-level definition. Brasco and Magnanini [1, Theorem 1, p. 53; arXiv v1, Theorem 2.4] show that every mirror symmetry hyperplane contains the heart and that an intermediate-dimensional heart gives at least one mirror symmetry. They ask for the full converse dimension inequality.
> If the heart of a convex body has codimension $m$, must the body have $m$ independent mirror symmetry normals, with the folding threshold in each direction equal to the corresponding centroid coordinate?
> [Brasco and Magnanini, Remark 2.5, p. 4 (2012), paraphrased](https://arxiv.org/pdf/1202.5223v1#page=4).

The same question appears in Remark 2, p. 53 of their 2013 chapter. Sakata [4, Proposition 2.8, pp. 155–157] also states a one-symmetry converse for bodies that need not be convex, rather than a count of independent directions. We identify the affine hull exactly.

**Theorem 1.** Let $M=|K|^{-1}\int_K x\,dx$ be the centroid of $K$, and let $E$ be the linear span of the unit normals of all affine mirror symmetry hyperplanes of $K$. Then

$$
 \operatorname{aff}H(K)=M+E^\perp.
$$

Moreover, for some $r>0$,

$$
 \{M+x:x\in E^\perp,\ |x|\le r\}\subset H(K).
$$

In particular, $\operatorname{codim}H(K)=\dim E$.

*Proof.* *Folding gives a transport bound.*
Translate the body so that $M=0$. Admissibility is preserved by translating both the body and the folding plane; we undo this translation at the end. Write $\lambda$ for volume restricted to $K$ and $m=|K|>0$. Fix an admissible level $a$ for a unit vector $u$, put $T=T_{a,u}$ and set

$$
 \Omega=C_{a,u}\cup TC_{a,u},\qquad B=K\setminus\Omega.
$$

The set $\Omega\subset K$ is invariant under the volume-preserving isometry $T$. Every point of $B$ has $\langle u,x\rangle<a$. Since reflection negates $g(x)=a-\langle u,x\rangle$, we have $\int_\Omega g=0$. Using the zero centroid gives the symmetric-cap identity

$$
\int_B(a-\langle u,x\rangle)\,dx
 =\int_K(a-\langle u,x\rangle)\,dx=am. \tag{1}
$$

This is the calculation of Brasco, Magnanini and Salani [2, proof of Proposition 4.1; arXiv v1, p. 11], also used by Brasco and Magnanini [1, Proposition 1, p. 52; arXiv v1, Proposition 2.3]. In particular $a\ge0$, because the integrand on $B$ is nonnegative.

For compactly supported finite nonnegative Borel measures of equal mass, write $W_1$ for the infimum, over all couplings, of the integral of the Euclidean distance. For probabilities this is the usual 1-Wasserstein distance. We construct a coupling from $\lambda$ to $(R_u)_*\lambda$. On $\Omega$ send $x$ to $x-2au$; on $B$ send $x$ to $R_ux$. Its first marginal is $\lambda$. The translation on $\Omega$ composed with $T$ equals $R_u$, and $T$ preserves $\lambda|_\Omega$, so the second marginal on $\Omega$ is $(R_u)_*(\lambda|_\Omega)$. On $B$ it is already $(R_u)_*(\lambda|_B)$. Hence the second marginal is $(R_u)_*\lambda$.

On $\Omega$, transport costs $2a$ per unit mass. On $B$,

$$
 |R_ux-x|\le |Tx-x|+|Tx-R_ux|
 =2(a-\langle u,x\rangle)+2a.
$$

The total cost is at most $4am$ by (1). Taking $a=t_K(u)$ and dividing the coupling by $m$ gives the desired bound for the uniform probability $\mu=m^{-1}\lambda$:

$$
W_1((R_u)_*\mu,\mu)\le4t_K(u). \tag{2}
$$

We have used symmetry of the folded cap, rather than regularity of endpoints of parallel fibers.

For a compactly supported finite nonnegative Borel measure $\rho$ and a linear map $A$, use the displacement

$$
 p_\rho(A)=\sup_{\operatorname{Lip}(f)\le1}
 \left|\int(f(Ax)-f(x))\,d\rho(x)\right|,
$$

where the supremum is over real 1-Lipschitz functions. For any coupling of $\rho$ and $A_*\rho$, the difference inside the absolute value equals the integral of $f(y)-f(x)$ against the coupling, bounded in absolute value by its transport cost. Compact support gives finite first moments, hence integrability of the cost for every coupling. Consequently $p_\rho(A)\le W_1(A_*\rho,\rho)$, without using the Kantorovich–Rubinstein duality theorem. In particular our coupling gives

$$
p_\lambda(R_u)\le4m\,t_K(u). \tag{3}
$$

This also follows directly from (1): the integral of $f(Tx)-f(x)$ on $\Omega$ vanishes by symmetry, the absolute integral on $B$ is at most $2am$, and replacing $T$ by $R_u$ adds at most $2am$.

*Quantitative separation from the symmetry group.*
We next prove an estimate for any compactly supported probability $\rho$ on $\mathbb R^N$. Put $G=\{A\in O(N):A_*\rho=\rho\}$. There is $c>0$ such that

$$
W_1(A_*\rho,\rho)\ge c\,\operatorname{dist}_F(A,G)
 \quad(A\in O(N)), \tag{4}
$$

where the distance on matrices is measured in the Frobenius norm. In fact, for any compactly supported finite nonnegative measure $\rho$, there is $c_0>0$ such that

$$
p_\rho(A)\ge c_0\,\operatorname{dist}_{\rm op}(A,G)
 \quad(A\in O(N)). \tag{5}
$$

Here and below the same definition of $G$ is used for finite measures.

Write $p=p_\rho$ and use the operator norm. The displacement is nonnegative, vanishes at the identity, and is Lipschitz as a function of $A$: the difference between test integrals at $A$ and $B$ is bounded by

$$
 \|A-B\|_{\rm op}\int |x|\,d\rho(x).
$$

Taking the supremum and comparing in both directions proves continuity. For $A,B\in O(N)$,

$$
 p(AB)\le p(A)+p(B),
$$

since precomposing a 1-Lipschitz function with the isometry $A$ leaves it 1-Lipschitz.

Moreover $p(A)=0$ if and only if $A_*\rho=\rho$. For the nontrivial direction, equality of all 1-Lipschitz test integrals implies equality on every nonempty closed set $F$: the functions

$$
 f_\varepsilon(x)=\max\{\varepsilon-\operatorname{dist}(x,F),0\}
$$

are 1-Lipschitz, and $f_\varepsilon/\varepsilon$ converges pointwise to $\mathbf1_F$, bounded by one. Dominated convergence gives equality of the measures on closed sets, which determine finite Borel measures. Thus $G$ is the zero set of $p$ in $O(N)$, hence a compact subgroup containing the identity.

If (5) fails, there is a sequence $A_j\in O(N)$ with $\delta_j=\operatorname{dist}_{\rm op}(A_j,G)>0$ and $p(A_j)/\delta_j\to0$. The distances are bounded since $I\in G$. Compactness gives a subsequence converging to a zero of $p$, so on that subsequence $\delta_j\to0$. Choose a nearest $g_j\in G$ for each $A_j$ and replace $A_j$ by $A_jg_j^{-1}$. Right multiplication by an orthogonal map preserves the operator norm. Since $G$ is a subgroup, this replacement preserves the distance to $G$; it also preserves $p$ by subadditivity applied first to $g_j^{-1}$ and then to $g_j$. We may therefore assume

$$
 \|A_j-I\|=\operatorname{dist}_{\rm op}(A_j,G)=\delta_j.
$$

The normalized directions $D_j=(A_j-I)/\delta_j$ have norm one. By compactness of the unit sphere in finite-dimensional matrix space, pass to a subsequence with $D_j\to D$.

We claim that for every fixed $t\ge0$ there is $B_t\in G$ with

$$
\|B_t-I-tD\|\le t^2. \tag{6}
$$

Take $m_j=\lfloor t/\delta_j\rfloor$. For any orthogonal $A$ and integer $k\ge0$, put $d=\|A-I\|$. The elementary estimates

$$
\|A^k-I\|\le kd,\qquad
 \|A^k-I-k(A-I)\|\le(kd)^2 \tag{7}
$$

follow by induction. The first uses $A^{k+1}-I=(A^k-I)A+(A-I)$ and $\|A\|\le1$. For the second, the identity

$$
 \begin{split}
 A^{k+1}-I-(k+1)(A-I)
 &= [A^k-I-k(A-I)]\\
 &\quad +(A^k-I)(A-I)
 \end{split}
$$

adds a term of norm at most $kd^2$, which is absorbed by the change from $k^2d^2$ to $(k+1)^2d^2$.

Since $m_j\delta_j\to t$, (7) gives

$$
 \|A_j^{m_j}-I-(m_j\delta_j)D_j\|\le(m_j\delta_j)^2.
$$

These powers remain orthogonal. Their displacement tends to zero, since $p(A_j^{m_j})\le m_jp(A_j)\le t\,p(A_j)/\delta_j$. By compactness, a subsequence of the powers has a limit $B_t\in G$. Taking the limit in the norm inequality proves (6). The subsequence is allowed to depend on the fixed $t$.

Choose a sufficiently large $j$ with $\delta_j<1/3$ and $\|D_j-D\|<1/3$. Apply (6) at the fixed positive value $t=\delta_j$. It supplies $B_{\delta_j}\in G$ with

$$
 \|A_j-B_{\delta_j}\|\le\delta_j\|D_j-D\|+\delta_j^2<\delta_j,
$$

a contradiction to the nearest-distance normalization. This proves (5).

To deduce (4), use $\|C\|_F\le\sqrt N\|C\|_{\rm op}$, since $\|C\|_F^2$ is the sum of $|Ce_i|^2$ along an orthonormal basis. Taking a nearest element of $G$ in the operator norm gives

$$
 \operatorname{dist}_F(A,G)\le(\sqrt N+1)\operatorname{dist}_{\rm op}(A,G).
$$

The harmless $+1$ also covers dimension zero. Combining (5) with $p_\rho(A)\le W_1(A_*\rho,\rho)$ proves (4).

*The relative interior of the heart.*
For the centered convex body, apply (5) to $\lambda$. The support of $\lambda$ is $K$: every interior open subset of $K$ has positive volume, and every boundary point is in the closure of the interior by convexity and nonempty interior. Thus $G$ is exactly the group of orthogonal symmetries of $K$ (the converse follows from invariance of volume). Every affine mirror symmetry hyperplane of $K$ contains the centroid, because the isometry preserves volume and hence preserves its centroid. Set

$$
 Z=\{u:|u|=1,\ R_u\in G\},\qquad E=\operatorname{span}Z,
 \qquad L=E^\perp.
$$

For $u\in Z$ both $u$ and $-u$ are symmetry directions. Folding at zero is possible, and (1) gives $t_K(u)\ge0$ for every unit vector, so $t_K(u)=t_K(-u)=0$. The heart inequalities therefore imply $H(K)\subset L$.

We now bound the distance of a general reflection from $G$. Conjugation by $A\in G$ sends $R_u$ to $R_{Au}$. Thus $A$ preserves $Z$, its span $E$ and its orthogonal complement. For a unit vector $u$, write $e=P_Eu$ and $\ell=P_Lu$ for the two orthogonal projections.

If $|e|\ge1/2$, for every $A\in G$ we have

$$
 P_L(R_u-A)e=-2\langle u,e\rangle\ell=-2|e|^2\ell.
$$

Contractivity of orthogonal projection gives $2|e|^2|\ell|\le\|R_u-A\|_{\rm op}|e|$. Dividing by $|e|>0$ yields

$$
\operatorname{dist}_{\rm op}(R_u,G)\ge|\ell|. \tag{8}
$$

If $|e|\le1/2$, these unit vectors form a compact subset of the sphere. The map $u\mapsto R_u=I-2uu^\top$ is continuous there. None of these reflections belongs to $G$, since a symmetry normal would lie in $E$ and have $|e|=1$. If the set is nonempty, its distance function $u\mapsto\operatorname{dist}_{\rm op}(R_u,G)$ has a strictly positive minimum $b_0$. Since $|\ell|\le1$, this distance is at least $b_0|\ell|$. Together with (8), taking $b=\min(1,b_0)$ or $b=1$ if the small-projection set is empty, this gives

$$
 \operatorname{dist}_{\rm op}(R_u,G)\ge b|P_Lu|
 \quad\text{for every unit }u,
$$

with $b>0$. The argument covers $E=0$ and $L=0$, including an empty unit sphere in dimension zero.

By (3) and (5), $4m\,t_K(u)\ge c_0b|P_Lu|$. Put $r=c_0b/(4m)>0$. If $x\in L$ and $|x|\le r$, then

$$
 \langle u,x\rangle=\langle P_Lu,x\rangle
 \le r|P_Lu|\le t_K(u)
$$

for every unit $u$. Hence the closed relative ball of radius $r$ in $L$ is contained in the heart. Since $H(K)\subset L$ and the ball spans $L$, its affine hull is exactly $L$.

For a general centroid $M$, translation by $-M$ sends level $a$ to $a-\langle u,M\rangle$ and preserves admissibility. It therefore translates the heart by $-M$ and sends each original affine mirror to its corresponding linear mirror. Since $\dim E+\dim E^\perp=N$, the codimension equals $\dim E$. Selecting a basis from the spanning set $Z$ gives that many independent mirror normals. Translating back their zero folding thresholds gives $t_K(u)=\langle u,M\rangle$, as required by the conjecture.
$\square$

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4585f04e45274c615f4d9f1e82e599bf5616828d/results/convex-geometry-and-geometric-probability/brasco-magnanini-heart-codimension/lean) verifies the theorem, the independent-direction formulation of the conjecture, the primal Wasserstein bound (2) and the general Frobenius separation bound (4), including standard Euclidean matrix coordinates. It uses no additional theorem assumptions beyond those stated. It checks the explicit couplings and the finite-power argument, rather than assuming transport duality or an infinitesimal matrix-group calculation. All 15 modules were independently replayed, with standard Lean axioms only. Tau Ceti had earlier formalized [Kantorovich–Rubinstein weak duality](https://github.com/TauCetiProject/TauCeti/blob/1d59b4061908cbb166c9a43898289447c3095a10/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/KantorovichRubinstein.lean#L77) and [measure determination by bounded Lipschitz functions](https://github.com/TauCetiProject/TauCeti/blob/e1672c4451d4d050a4debf483e9d539c83da3600/TauCeti/MeasureTheory/Measure/FiniteMeasure/Ext.lean#L303). These cover generic ingredients, not the symmetry separation or the heart theorem; neither is imported here.

## AI Usage
OpenAI Dot developed the argument and its revised proof and formalization. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Separate AI reviewers checked the mathematics, sources and formal correspondence, and independently replayed the exact Lean proof. This is not human peer review.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/07c60c235092e4a22fef0f2d2a6c527d29087271/results/convex-geometry-and-geometric-probability/brasco-magnanini-heart-codimension/note.pdf) used slice-endpoint transport and differentiation of a one-parameter matrix group. The revision substitutes a symmetric-cap coupling and the finite-power argument to match Lean, makes the definitions and boundary cases explicit, and retains both quantitative estimates and all conclusions.

## References

[1] Lorenzo Brasco and Rolando Magnanini. The heart of a convex body. In Rolando Magnanini, Shigeru Sakaguchi, and Angelo Alvino, editors, *Geometric Properties for Parabolic and Elliptic PDE's*, Springer INdAM Series 2, pp. 49–66, Springer, 2013. [doi:10.1007/978-88-470-2841-8_4](https://doi.org/10.1007/978-88-470-2841-8_4) · [arXiv:1202.5223v1](https://arxiv.org/abs/1202.5223v1)

[2] Lorenzo Brasco, Rolando Magnanini, and Paolo Salani. The location of the hot spot in a grounded convex conductor. *Indiana University Mathematics Journal* 60(2):633–660, 2011. [doi:10.1512/iumj.2011.60.4578](https://doi.org/10.1512/iumj.2011.60.4578) · [arXiv:1012.4742v1](https://arxiv.org/abs/1012.4742v1)

[3] Jun O'Hara. Renormalization of potentials and generalized centers. *Advances in Applied Mathematics* 48(2):365–392, 2012. [doi:10.1016/j.aam.2011.09.003](https://doi.org/10.1016/j.aam.2011.09.003) · [arXiv:1008.2731v1](https://arxiv.org/abs/1008.2731v1)

[4] Shigehiro Sakata. Experimental investigation on the uniqueness of a center of a body. *Annales Polonici Mathematici* 118(2–3):149–171, 2016. [doi:10.4064/ap4047-12-2016](https://doi.org/10.4064/ap4047-12-2016) · [arXiv:1603.02926v1](https://arxiv.org/abs/1603.02926v1)
