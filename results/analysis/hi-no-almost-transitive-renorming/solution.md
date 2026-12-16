# Almost transitive renormings of hereditarily indecomposable spaces (2020)

**Abstract.** No infinite-dimensional real or complex hereditarily indecomposable Banach space admits an equivalent almost transitive norm. The complex case answers the renorming assertion of [Cabello Sánchez–Ferenczi–Randrianantoanina, Problem 5.10 (2020)](https://arxiv.org/pdf/2012.08344v1#page=46) by reduction to the finite-rank isometry criterion. The real case uses the quotient by strictly singular operators and the structure of subgroups of the unit quaternions.

A Banach space is *hereditarily indecomposable* (HI) if none of its closed subspaces is a topological direct sum of two infinite-dimensional closed subspaces. A norm is *almost transitive* if each unit vector has a dense orbit in the unit sphere under the surjective linear isometries. An HI space contains no infinite unconditional basic sequence: its even and odd subsequences would give such a direct sum. These properties of the closed subspaces are unchanged by equivalent renorming.

**Theorem.** No infinite-dimensional real or complex HI Banach space admits an equivalent almost transitive norm.

## The complex case

By [Gowers–Maurey, §4](https://arxiv.org/pdf/math/9205204#page=23), every bounded linear operator on a complex HI space is of the form $\lambda I+S$ with $S$ strictly singular. For an isometry $T$, [Ferenczi–Rosendal, Theorem 6.6 and proof of Corollary 6.7](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=45) give $T=\lambda I+F$, where $|\lambda|=1$ and $F$ has finite rank. Neither input requires separability or reflexivity.

Under an almost transitive renorming the isometries cannot all be scalar: the scalar orbit of one vector is a proper closed subset of the sphere. For a nonscalar $T$, the isometry $\lambda^{-1}T$ is a nonidentity finite-rank perturbation of $I$. The [finite-rank isometry criterion](https://github.com/alexlegeartis/MathNotSlop/blob/e61012234bbd52cc8df43a994fc614cebfe0a05c/results/analysis/cabello-finite-rank-isometry/note.pdf) makes the norm an inner-product norm. An infinite-dimensional Hilbert space is not HI.

## The real operator quotient

Assume the norm is almost transitive and write $G$ for its full group of surjective linear isometries. By [Ferenczi, Theorem 2](https://doi.org/10.4064/sm-123-2-135-149), the quotient of the bounded real-linear operators by the strictly singular ideal is a real unital algebra isomorphic to one of $\mathbb{R},\mathbb{C},\mathbb{H}$. Identify it with $D\subseteq\mathbb{H}$ and write $q$ for the continuous quotient homomorphism.

The kernel of $q|_G$ is a bounded subgroup of strictly singular perturbations of $I$. By [Ferenczi–Rosendal, Theorem 6.4](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=44), these are finite-rank perturbations, since $X$ has no unconditional basic sequence. The finite-rank criterion therefore makes $q|_G$ injective. Since $q(g)^n$ is bounded for all $n\in\mathbb{Z}$, multiplicativity of the quaternion norm gives $q(G)\subseteq\mathrm{Sp}(1)$. The group $G$ is closed in operator norm, by the inverse perturbation criterion.

**Lemma 1.** Each $g\in G$ has compact cyclic closure in operator norm.

*Proof.* Equip the complexification $X_{\mathbb{C}}$ with the norm $\|x+iy\|=\sup_\theta\|\cos(\theta)x-\sin(\theta)y\|$. Then $A=g_\mathbb{C}$ is a surjective complex-linear isometry. The space $X_{\mathbb{C}}$ contains no unconditional basic sequence. Indeed, the real coefficient span of such a sequence embeds in the realification $X\oplus X$. At least one coordinate projection is not strictly singular on that span, since their sum as coordinate maps is the inclusion. An infinite-dimensional subspace where that coordinate projection is bounded below contains an unconditional basic sequence by gliding hump, hence so does $X$, a contradiction.

The real polynomial $p(t)=t^2-2\operatorname{Re}(q(g))t+1$ annihilates $q(g)$, so $p(g)$ is strictly singular. Thus $p(A)$ is strictly singular as well, since its realification is $p(g)\oplus p(g)$. Bilateral power boundedness puts $\sigma(A)$ on the unit circle. For a spectral point $\mu$, take unit approximate eigenvectors $x_j$, since $\mu$ is a boundary spectral point. If $p(\mu)\ne0$, the operator $p(A)-p(\mu)I$ is Fredholm and sends $x_j$ to zero in norm. It is bounded below on a complement to its finite-dimensional kernel. Thus $x_j$ approach that kernel and a subsequence converges to a unit $\mu$-eigenvector. If the spectrum were infinite, [Ferenczi–Rosendal, Proposition 6.3](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=42) would give an unconditional basic sequence in $X_{\mathbb{C}}$, a contradiction.

For each point $\mu$ of the finite spectrum, let $P_\mu$ be its Riesz projection. On the range of $P_\mu$, the operator $\mu^{-1}A$ has spectrum $\{1\}$ and uniformly bounded integer powers. Gelfand’s theorem makes it the identity. Consequently
$$
A^n=\sum_{\mu\in\sigma(A)} \mu^n P_\mu\qquad(n\in\mathbb{Z}).
$$
The powers lie in a compact torus image. Their operator-norm closure, restricted to $X$, is compact. $\square$

## The subgroup of unit quaternions

**Lemma 2.** The group $G$ is operator-norm compact or contains an operator-norm closed normal abelian subgroup of finite index.

*Proof.* Write $T_u=\{\cos t+u\sin t:t\in\mathbb{R}\}$ for a purely imaginary unit quaternion $u$. A noncentral quaternion belongs to a unique circle of this form. The normalizer of $T_u$ has index at most two over $T_u$: conjugation takes $u$ to $u$ or $-u$, and the centralizer of $u$ is exactly $T_u$. If the normalizer contains $q(G)$, its torus preimage in $G$ is the desired subgroup by continuity and injectivity of $q|_G$.

If $q(g)$ has infinite order, Lemma 1 lifts the closure of its powers to a compact subgroup $K_u$ mapping onto $T_u$. If $q(G)$ does not normalize $T_u$, a conjugate compact subgroup $K_v$ lifts a different circle $T_v$. Rotating $T_v$ by $T_u$ gives a third circle $T_w$ with $u,v,w$ linearly independent, with compact lift $K_w$ by conjugation. The map $(s,t,r)\mapsto e^{su}e^{tv}e^{rw}$ has invertible derivative at zero. Thus $T_uT_vT_w$ contains a symmetric open identity neighborhood, whose powers cover the connected compact group $\mathrm{Sp}(1)$ in a fixed finite number of steps. Hence $(K_uK_vK_w)^N$ maps onto $\mathrm{Sp}(1)$ for some $N$ and, by injectivity, equals $G$.

If $q(G)$ is a torsion group it is locally finite by [Schur’s theorem](https://doi.org/10.1007/978-3-642-61947-2_17), using its embedding in $\mathrm{SU}(2)$. If it is finite, so is $G$. Otherwise it contains a finite subgroup of order greater than $240$. By the [classification of finite subgroups of $\mathrm{Sp}(1)$](https://doi.org/10.1007/978-3-030-56694-4_32), that subgroup is cyclic or binary dihedral and contains an element $a$ of order greater than $120$. For each $b\in q(G)$, $\langle a,b\rangle$ is finite, again cyclic or binary dihedral, and normalizes the unique circle containing $a$. Indeed, in the binary dihedral case $a$ must lie in its distinguished cyclic subgroup, since every element outside has order four. Thus all of $q(G)$ lies in one torus normalizer. $\square$

## Completion of the real case

A norm-compact group cannot have a dense orbit on the noncompact unit sphere. Let $H$ be the closed normal abelian subgroup of finite index from Lemma 2. Finitely many translates of the closure of one $H$-orbit cover the sphere. By Baire, one can choose a point $x$ of that orbit and a relative spherical ball of radius $\rho>0$ about $x$ contained in $\overline{Hx}$.

For every bounded $B$ commuting with $H$, $\|By\|=\|Bx\|$ on $\overline{Hx}$. For unit $z$ and $0<\delta<\min(1,\rho/2)$, the point $y=(x+\delta z)/\|x+\delta z\|$ belongs to this ball, since $\|y-x\|\le 2\delta$. It follows that
$$
\delta\|Bz\|\le(2+\delta)\|Bx\|.
$$
Apply this to differences of elements of $H$: convergence of orbit points implies their isometries are operator-norm Cauchy. Since $H$ is operator-norm closed, $Hx$ is closed. By normality the finite $G$-translates are closed $H$-orbits, equal or disjoint, and cover the connected sphere. Thus $H$ is transitive.

Let $\mathcal A$ be the operator-norm closed real span of $H$. Every $B\in\mathcal A$ commutes with $H$, so transitivity makes evaluation $B\mapsto Bx$ an isometric linear bijection onto $X$. For $B\ne0$, some $h\in H$ takes $x$ to $Bx/\|Bx\|$, so by injectivity of evaluation $B=\|Bx\|h$ is invertible. Thus $q|_{\mathcal A}$ is injective, which forces $\dim_{\mathbb{R}} X=\dim_{\mathbb{R}}\mathcal A\le4$, a contradiction.

**Scope.** The theorem answers the no-renorming assertion of Problem 5.10, which is posed for a (complex) HI space, and also proves the real counterpart. It does not show a common finite-dimensional invariant summand and scalar action on its complement for the isometry group of every equivalent norm. [Ferenczi–Rosendal, Corollary 6.8](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=45) establishes that stronger statement for separable reflexive complex HI spaces without a Schauder basis.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the reduction, check the references, and prepare the manuscript.
