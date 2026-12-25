# The problems

Let $B\subset\mathbb R^d$ be a symmetric convex body with nonempty interior and center zero, $B^\circ$ its polar, and let $k\ge1$ be an integer. In Theorem 2.2, Barvinok and Veomett [Barvinok and Veomett, 2006/2008](https://arxiv.org/abs/math/0610325) approximate the norm $\|\cdot\|_B$ by a degree-$2k$ sum-of-squares polynomial root with factor 

$$
\alpha(d,k)=\binom{d+k-1}{k}^{1/(2k)}.
$$

 Their Section 2.3 asks whether this coefficient is best possible; for $k=1$ the classical ellipsoid factor is optimal. Section 2.4 asks whether the same approximation order can be attained with a polynomial root that is itself a norm, and proposes averaging even powers over the polar, particularly with an exterior-angle measure in John position. The convex approximation question was also stated in the later work of Ahmadi, de Klerk and Hall [Ahmadi, de Klerk and Hall, 2019](https://doi.org/10.1137/18M1172843). We distinguish the optimality question from determining the exact best coefficient, which we do not do.

# Determinant-optimal polynomial norms

Write $N=\binom{d+k-1}{k}$ and $D=\binom{d+2k-1}{2k}$.

**Theorem 1**. There exist $m\le D$ points $y_i\in B^\circ$ and positive weights $a_i$ summing to one such that 

$$
p(x)=\sum_{i=1}^m a_i\langle x,y_i\rangle^{2k}
$$

 is convex, positive definite, and satisfies 

$$
p(x)^{1/(2k)}\le\|x\|_B\le N^{1/(2k)}p(x)^{1/(2k)}
$$

 for every $x$. Its root is a norm.

This is a proof via reduction to the classical Kiefer--Wolfowitz determinant-optimal design principle [Kiefer and Wolfowitz, 1960](https://doi.org/10.4153/CJM-1960-030-4). It is also directly implied by Barvinok's later weighted contact identity [Barvinok, 2012, Eq. (3.1.1) and Section 3.2](https://arxiv.org/abs/1204.0471), whose stated application concerns finite subsets and maximal linear functionals. We include the short determinant argument to prepare the strict improvement.

Let $W=\operatorname{Sym}^k(\mathbb R^d)$ with its induced Euclidean tensor inner product, and $z(y)=y^{\otimes k}$. The dimension of $W$ is $N$ and the pairing satisfies $\langle z(x),z(y)\rangle=\langle x,y\rangle^k$. Because $B^\circ$ has interior, the tensors $z(y)$ span $W$: a homogeneous polynomial vanishing on an open set is zero. The compact convex hull of $z(y)z(y)^\top$, $y\in B^\circ$, therefore contains positive definite matrices. Maximize the determinant over this hull and call a maximizer $M>0$. Differentiating $\log\det$ along the segment toward a generator gives 

$$
z(y)^\top M^{-1}z(y)\le N \qquad(y\in B^\circ).
\tag{1}
$$

 Write $M=\sum_i a_i z(y_i)z(y_i)^\top$. By taking the trace against $M^{-1}$, the used generators with positive weight all satisfy equality in (1). Each generator is a flattening of the completely symmetric order-$2k$ tensor $y_i^{\otimes 2k}$. Their linear span has dimension at most $D$, and all the contact generators lie in the affine hyperplane $\operatorname{tr}(M^{-1}X)=N$. Carathéodory's theorem therefore permits at most $D$ such generators.

By Cauchy--Schwarz in the metric of $M$, 

$$
|\langle x,y\rangle|^{2k}
\le (z(x)^\top Mz(x))(z(y)^\top M^{-1}z(y))
\le Np(x).
$$

 Maximize over $B^\circ$ to obtain the lower polynomial bound, while averaging gives the upper bound. The root is a weighted $\ell_{2k}$ norm of an injective linear map, hence a norm. The sum of even powers is convex (indeed its Hessian is a sum-of-squares matrix).

# A strictly smaller universal factor

**Theorem 2**. For every $d,k\ge2$, set 

$$
\mu=\frac{1}{N}\left(\frac{k!}{k^k d^k}\right)^2,
\qquad
\gamma(d,k)=\left(\frac1N+\frac{\mu^2}{k^2}\right)^{-1/(2k)}.
$$

 Then the polynomial in Theorem 1 can be chosen to satisfy 

$$
p(x)^{1/(2k)}\le\|x\|_B\le\gamma(d,k)p(x)^{1/(2k)},
\qquad \gamma(d,k)<\alpha(d,k).
$$

First, the reason equality cannot hold in Theorem 1 for a nonzero $x$ is instructive. Fix a polar point $y_*$ with $|\langle x,y_*\rangle|=\|x\|_B>0$. If $\|x\|_B^{2k}=Np(x)$, Cauchy--Schwarz equality forces 

$$
z(y_*)=c Mz(x)
=c\sum_i a_i\langle x,y_i\rangle^k z(y_i),\quad c\ne0.
$$

 Contract both sides against the symmetrization of $x^{\otimes(k-2)}\otimes\ell\otimes\ell$ for any $\ell\perp y_*$. The left side is zero; after division by $c$, the right side is a sum of nonnegative terms 

$$
\sum_i a_i\langle x,y_i\rangle^{2k-2}\langle\ell,y_i\rangle^2.
$$

 Thus every $y_i$ is orthogonal to $x$ or is on the line through $y_*$. Their powers span a space of dimension at most $\binom{d+k-2}{k}+1<N$ when $d,k\ge2$, contradicting $M>0$. Hence the bound is strict for each norm. Compactness of the family of bodies normalized by John ellipsoids would give a uniform improvement; we next give a direct explicit one.

By an invertible linear change of coordinates, take $B_2^d\subset B\subset\sqrt d B_2^d$, so $d^{-1/2}B_2^d\subset B^\circ\subset B_2^d$. For any unit tensor $\xi\in W$, some ordinary tensor coordinate in the standard orthonormal tensor-product basis has magnitude at least $d^{-k/2}$. The polarization identity applied to the corresponding $k$ coordinate vectors, whose signed sums have norm at most $k$, gives 

$$
\max_{\|v\|_2\le1}|\langle\xi,v^{\otimes k}\rangle|
\ge\frac{k!}{k^k}d^{-k/2}.
$$

 In fact the polarization formula divides the signed sum of $2^k$ evaluations by $2^k k!$; each evaluation is at most $k^k$ times the maximum on the unit ball. Scale $v$ by $d^{-1/2}$ to lie in $B^\circ$. Equation (1) and Cauchy--Schwarz then imply 

$$
\xi^\top M\xi\ge\frac1N\left(\frac{k!}{k^k d^k}\right)^2=\mu.
\tag{2}
$$

 Hence $M\succeq\mu I$ in these coordinates.

Normalize $x$ by $\|x\|_B=1$, choose $y_*$ with $|\langle x,y_*\rangle|=1$, and take a unit vector $\ell\perp y_*$. Let $Y$ be the finitely supported random vector with probabilities $a_i$ above. Set 

$$
q_0(y)=\langle x,y\rangle^k,\qquad
q_1(y)=\langle x,y\rangle^{k-2}\langle\ell,y\rangle^2.
$$

 For every $t\in\mathbb R$, $q_0-tq_1$ is a homogeneous polynomial of degree $k$ in $y$, with absolute value one at $y_*$. Apply (1) by Cauchy--Schwarz to its representing tensor to get 

$$
\frac1N\le\mathbb E(q_0(Y)-tq_1(Y))^2.
$$

 The mixed moment is 

$$
\mathbb E q_0(Y)q_1(Y)
=\mathbb E\big(\langle x,Y\rangle^{k-1}\langle\ell,Y\rangle\big)^2
\ge\frac{\mu}{k}.
$$

 For the last inequality, apply (2) to the symmetrized tensor $x^{\otimes(k-1)}\otimes\ell$, whose squared norm is 

$$
\frac{\|x\|_2^{2k-2}}{k}+\frac{k-1}{k}\|x\|_2^{2k-4}\langle x,\ell\rangle^2
\ge\frac1k,
$$

 since $B_2^d\subset B$ gives $\|x\|_2\ge1$. Moreover $|q_1(Y)|\le1$, using $Y\in B^\circ\subset B_2^d$ and $|\langle x,Y\rangle|\le1$. The mixed moment is positive, so $\mathbb E q_1^2>0$. Minimizing the quadratic over $t$ yields 

$$
p(x)=\mathbb E q_0(Y)^2
\ge\frac1N+\frac{(\mathbb E q_0(Y)q_1(Y))^2}{\mathbb E q_1(Y)^2}
\ge\frac1N+\frac{\mu^2}{k^2}.
$$

 This proves the explicit improvement by homogeneity, and invertible coordinate changes preserve degree, positivity and the convex polynomial form. It answers the optimality question negatively for $d,k\ge2$, but does not determine the sharp coefficient. The improvement is small; we make no asymptotic order improvement claim.

# Failure of the exterior-angle measure

In dimension $d\ge3$ consider $B=[-1,1]\times B_2^{d-1}$. Its John ellipsoid is the Euclidean unit ball by the coordinate-axis contact decomposition. Its polar is the convex hull of $\pm e_1$ and the unit $(d-1)$-ball in the orthogonal hyperplane. For a uniform random $U$ on the sphere, a maximizer $Y$ of $\langle U,y\rangle$ over the polar is almost surely unique: it is a pole if $|U_1|>\|U'\|_2$ and otherwise is a uniform equatorial direction conditional on that event. This is the exterior-angle measure suggested in Section 2.4 of [Barvinok and Veomett, 2006/2008](https://arxiv.org/abs/math/0610325). Write $\tau=\Pr(|U_1|>1/\sqrt2)$. Its associated polynomial satisfies 

$$
p_{\rm ext}(e_1)=\tau,\quad p_{\rm ext}(e_2)\ge\frac{1-\tau}{(d-1)^k}.
$$

 The second inequality follows by Jensen from the equatorial second moment $1/(d-1)$. Both coordinate directions have $B$-norm one, so even after arbitrary positive scalar normalization of the polynomial its distortion is at least 

$$
\left(\frac{1-\tau}{(d-1)^k\tau}\right)^{1/(2k)}.
$$

 With independent standard normals $G_i$, the sphere representation gives 

$$
\tau=\Pr(G_1^2>\textstyle\sum_{j=2}^dG_j^2)
\le\mathbb E\exp\left(\frac{G_1^2-\sum_{j=2}^dG_j^2}{4}\right)
=\sqrt2(3/2)^{-(d-1)/2}.
$$

 For fixed $k$ the distortion lower bound grows exponentially in $d$, whereas $\alpha(d,k)=O_k(\sqrt d)$. Thus this particular measure does not give the requested order of approximation, though the general convex approximation holds.

# Related work and scope

The tensor construction of [Barvinok and Veomett, 2006/2008](https://arxiv.org/abs/math/0610325), the classical optimal-design equivalence [Kiefer and Wolfowitz, 1960](https://doi.org/10.4153/CJM-1960-030-4), and the later weighted contact argument [Barvinok, 2012](https://arxiv.org/abs/1204.0471) already imply the full convex approximation factor. Ahmadi, de Klerk and Hall [Ahmadi, de Klerk and Hall, 2019](https://doi.org/10.1137/18M1172843) studied convex polynomial norms and gave a weaker factor from a uniform polar measure. We explicitly credit those antecedents; our additional conclusions are the strict universal improvement and the failure of the specific exterior-angle proposal. A targeted screen did not locate these latter results; exhaustive priority is not claimed. Neither optimal design computation nor the exact best approximation constant is addressed.

# AI Usage

OpenAI Dot developed the strict-improvement and exterior-angle arguments and checked the primary problems and related literature.

# AI Reviewers

An independent OpenAI Dot review checked the source-specific prior implication, determinant argument, polarization and tensor norm estimates, quadratic correction, and cylinder counterexample. No external peer review or formal kernel verification is claimed.
