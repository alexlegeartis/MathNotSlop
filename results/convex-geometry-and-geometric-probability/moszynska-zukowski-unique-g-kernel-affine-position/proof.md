# The conjecture

Let $G\le O(n)$ be any subgroup, and let $A\subset\mathbb R^n$ be a convex body (compact, with nonempty interior). Call a convex body $K\subset A$ admissible if some translate of $K$ is linearly $G$-invariant. A $G$-kernel of $A$ is an admissible body of maximal volume. In the introduction and again at the beginning of Section 4 of [@mz98], Moszyńska and Żukowski explicitly conjecture that for arbitrary $G$ each affine class has a representative with exactly one $G$-kernel. Their Theorem 4.4 establishes the result if $G$ has no proper nonzero invariant subspace. They introduced the maximal volume ratio and used a one-direction contraction after proving an irreducible compactness estimate. We keep their optimization and contraction argument, and supply the missing compactness in the general case.

::: theorem
For every convex body $A$ and every subgroup $G\le O(n)$, there is an invertible affine image of $A$ with a unique $G$-kernel. In fact, the function $$\phi_G(B)=\max\{|K|/|B|:K\subset B\text{ admissible}\}$$ attains its maximum over the affine class of $A$, and every maximizing representative has a unique $G$-kernel.
:::

Here and throughout $|\cdot|$ denotes $n$-dimensional volume. The group is fixed before choosing the affine map; no simultaneous assertion for all $G$ in one position is required or made.

# Basic facts

The maximum in $\phi_G(B)$ exists and is positive. Indeed, balls are admissible, and a sequence of nearly maximal bodies has a subsequential Hausdorff limit by Blaschke compactness. For each admissible body $K$, its centroid $c(K)$ is fixed by every affine isometry preserving $K$, and $K-c(K)$ is therefore linearly $G$-invariant. The centroids belong to $B$, so a further subsequence converges; invariance passes to the limit. Continuity of volume gives a full-dimensional admissible maximizer.

If an invertible linear map $S$ commutes with $G$, then $K\mapsto SK+t$ is a bijection on admissible subbodies of $B$ and $SB+t$. Thus $\phi_G(SB+t)=\phi_G(B)$.

If $K_0$ and $K_1$ are two $G$-kernels of $B$, then $(K_0+K_1)/2\subset B$ is admissible: translate each centered body to its centroid before taking the Minkowski mean and translate back by the averaged centroid. The Brunn--Minkowski inequality gives at least the maximal volume, and maximality forces equality. Since the bodies have equal positive volume, its equality condition gives $K_1=K_0+v$ for some $v\in\mathbb R^n$.

# Equivariant compactness

Let $m=\sup_T\phi_G(TA)>0$, with $T$ ranging over all invertible affine maps. Choose a maximizing sequence $A_j=T_jA$ with $\phi_G(A_j)\ge m/2$, and choose a $G$-kernel $K_j$ in each $A_j$. Let $E_j=e_j+Q_jB_2^n$ be the unique John ellipsoid of $K_j$, with $Q_j$ symmetric positive definite [@john48]. Each affine isometry in the translated group preserving $K_j$ also preserves $E_j$ by uniqueness, so its center $e_j$ is fixed by that group. Both $K_j-e_j$ and $E_j-e_j$ are thus linearly $G$-invariant. Orthogonality implies $$gQ_j^2g^{\mathsf T}=Q_j^2,\qquad gQ_j=Q_jg\quad(g\in G),$$ where the second equality follows by uniqueness of the positive definite square root. In particular the map $x\mapsto Q_j^{-1}(x-e_j)$ preserves the relative volume ratio and $G$-kernels.

Apply this map to both $A_j$ and $K_j$, keeping the same notation. By John's theorem, $$B_2^n\subset K_j\subset nB_2^n,\qquad
|A_j|=\frac{|K_j|}{\phi_G(A_j)}
       \le \frac{2n^n\kappa_n}{m},$$ where $\kappa_n=|B_2^n|$. For every nonzero $x\in A_j$, the cone over $B_2^n\cap x^\perp$ with apex $x$ is contained in $A_j$ and has volume $\kappa_{n-1}|x|/n$. Consequently there is a fixed $R$ such that $$B_2^n\subset A_j\subset RB_2^n.$$ The one-dimensional case is immediate, or use $\kappa_0=1$ in the same estimate.

Translate $A$ initially so $rB_2^n\subset A\subset sB_2^n$ for some $0<r\le s$. Write the normalized maps as $T_j(x)=L_jx+b_j$. Then $|b_j|\le R$, and the images of opposite points $\pm ru$ for $|u|=1$ show $\|L_j\|\le R/r$. With $w_B(u)$ denoting width in direction $u$ (homogeneous in $u$), we also have for every unit $u$ $$2\le w_{A_j}(u)=w_A(L_j^{\mathsf T}u)\le 2s|L_j^{\mathsf T}u|.$$ Thus every smallest singular value of $L_j$ is at least $1/s$. Passing to a subsequence, the affine maps converge to an invertible affine map $T$. In particular $A_j$ converge to $TA$. A further subsequence of $K_j$ converges to $K_*\subset TA$ with $B_2^n\subset K_*\subset nB_2^n$. Linear $G$-invariance holds in the limit, and $$\frac{|K_*|}{|TA|}=\lim_j\phi_G(A_j)=m.$$ It follows that $TA$ attains the supremum.

# Uniqueness at the maximum

Let $B$ be any maximizing representative and suppose its $G$-kernels $K_0$ and $K_1$ are distinct. By the basic facts, $K_1=K_0+v$ for $v\ne0$. Put $K=(K_0+K_1)/2$. After translating its centroid to the origin, $K$ is linearly $G$-invariant and convexity gives $$K+[-v/2,v/2]=\operatorname{conv}(K_0\cup K_1)\subset B.$$ Let $u=v/|v|$, $b=\max_{x\in K}|x\cdot u|>0$, and let $L$ be the identity on $u^\perp$ and multiplication by $$\lambda=\left(1+\frac{|v|}{2b}\right)^{-1}<1$$ on the line spanned by $u$. For every $x\in K$, $$L^{-1}x=x+(\lambda^{-1}-1)(x\cdot u)u\in K+[-v/2,v/2]\subset B.$$ Hence $K\subset LB$ and $K$ itself remains $G$-invariant. We need not assume that $L$ commutes with $G$, because the kernel $K$ is left unmoved. Therefore $$\phi_G(LB)\ge\frac{|K|}{|LB|}=\lambda^{-1}m>m,$$ a contradiction to optimality in the affine class. This proves the theorem. $\square$

#### Pseudo-centres.

For the original definition of a $G$-pseudo-centre $p\in B$ in [@mz98 Definition 3.4], the body $\bigcap_{g\in G}(p+g(B-p))$ must have maximal volume. If $K$ is the unique $G$-kernel with centroid $c$, its invariance about $p$ is equivalent to $c-p\in\operatorname{Fix}(G)$; in this case maximality forces that intersection to equal $K$. Thus the complete set of pseudo-centres in our maximizing representative is $$B\cap(c+\operatorname{Fix}(G)).$$ In particular if $\operatorname{Fix}(G)=\{0\}$, there is precisely one, as in the implication already established in [@mz98 Proposition 3.10]. We do not address the separate question of classifying bodies that have unique kernels for every group without an affine change.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the 1998 conjecture and developed the equivariant John ellipsoid compactness argument completing the original authors' optimization method.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the original statement, equivariance and centering, cone-volume compactness and invertible limit, the Brunn--Minkowski equality and contraction, and the pseudo-centre formula.
