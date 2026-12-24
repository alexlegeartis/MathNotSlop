# Proof

# Statement

Let $K\subset\mathbb R^N$ be compact convex with nonempty interior and centroid $M$. For a unit direction $u$, let $t(u)$ be the infimum of $a$ for which reflecting the cap $\{x\in K:x\cdot u\ge a\}$ across $x\cdot u=a$ takes it into $K$. Its heart $H$ is the intersection of all halfspaces $x\cdot u\le t(u)$; it lies in $K$.

::: theorem
**Theorem 1**. *Let $E$ be the linear span of the normals of all mirror symmetry hyperplanes of $K$. Then $$\operatorname{aff}H=M+E^\perp.$$ Moreover $H$ contains a relative ball of positive radius about $M$ in this affine space. Thus $\operatorname{codim}H=\dim E$.*
:::

This proves Remark 2.5 in [@bm]; the inclusion of the heart in the intersection of the symmetry hyperplanes is their Theorem 2.4.

# Folding and transport

Translate so $M=0$. Along fibers parallel to $u$, write the interval in coordinate $s$ as $[a(y),b(y)]$, $y\in D=P_{u^\perp}K$. Put $\ell=b-a$ and $m=(a+b)/2$. The cap folds into $K$ exactly when the folding plane lies at or above every midpoint, including degenerate fibers: the rightmost endpoint is the only constraint needing checking. Hence $t=\sup m$. The midpoint mean obeys $$\int_D \ell m\,dy=0,\qquad
 \int_D\ell |m|\,dy=2\int_D\ell m_+\,dy\le 2t|K|.$$ For uniform probability $\mu$ on $K$, let $R_u=I-2uu^\top$. Translating each fiber by $-2m(y)u$ maps its uniform mass to the reflected fiber, and thus transports $\mu$ to $(R_u)_*\mu$. Therefore $$W_1((R_u)_*\mu,\mu)\le4t(u).$$ The bounded fiber endpoints are semicontinuous and hence measurable; no smoothness is required.

# Separation from the symmetry group

::: lemma
**Lemma 1**. *For every compactly supported probability $\mu$ on $\mathbb R^N$, with $G=\{A\in O(N):A_*\mu=\mu\}$, there exists $c>0$ such that $$W_1(A_*\mu,\mu)\ge c\,\operatorname{dist}_F(A,G),\qquad A\in O(N).$$*
:::

#### Proof.

If the statement fails, take $A_j$ with $\delta_j=\operatorname{dist}_F(A_j,G)>0$ and $W_1(A_{j*}\mu,\mu)=o(\delta_j)$. Compactness and continuity force $\delta_j\to0$. Multiply by the inverse of a nearest element of $G$, so $\|A_j-I\|_F=\delta_j$ without changing either distance. Pass to a subsequence with $(A_j-I)/\delta_j\to B$, where $B$ is skew-symmetric, $\|B\|_F=1$. Taylor's formula and the Wasserstein inequality yield $\int\nabla\varphi(x)\cdot Bx\,d\mu(x)=0$ for every smooth compactly supported $\varphi$. Apply this identity to $\varphi(e^{sB}x)$: differentiation under the integral shows $\int\varphi(e^{sB}x)d\mu(x)$ is constant. Thus $e^{sB}\in G$ for every $s$. But $\|A_j-e^{\delta_j B}\|_F=o(\delta_j)$ contradicts the nearest distance. $\square$

# Relative interior

The support of $\mu$ is $K$, so $G$ is its orthogonal symmetry group. Let $Z=\{u:R_u\in G,\ |u|=1\}$, $E=\operatorname{span}Z$, $L=E^\perp$. Symmetry planes pass through the centroid. Each $u\in Z$ has $t(u)=t(-u)=0$, so $H\subset L$. Since conjugation by $G$ preserves $Z$, every element of $G$ is block diagonal in $E\oplus L$. For $|P_Eu|\ge1/2$, $$\operatorname{dist}_F(R_u,G)\ \ge\ 2|P_Eu||P_Lu|\ \ge\ |P_Lu|.$$ On the compact set of unit $u$ with $|P_Eu|\le1/2$ there is no symmetry normal, so the distance has a strictly positive minimum when this set is nonempty. The lemma and transport bound now imply $t(u)\ge c_K|P_Lu|$ for a constant $c_K>0$. Hence each $x\in L$ with $|x|\le c_K$ satisfies every heart inequality. The cases $E=0$ and $L=0$ follow from the same argument (in the latter case the heart already lies in $\{0\}$ and contains the centroid). This proves the claimed affine hull after translation.

#### AI Usage.

OpenAI Dot derived the fiber transport and quantitative symmetry-group lemma.

#### AI Reviewers.

Independent mathematical and primary-source review checked the folding formula, compact-group argument and affine hull.
