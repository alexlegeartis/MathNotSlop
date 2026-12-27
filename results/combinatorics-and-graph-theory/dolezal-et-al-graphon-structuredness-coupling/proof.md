::: slopquestion
If U is below W in the graphon structuredness order, can weakly isomorphic representatives be chosen so that one is the conditional expectation of the other onto a product sub-sigma-algebra?
:::

# Vertex couplings and the envelope

Use the Lebesgue model $I=[0,1]$ of the standard atomless probability space, as in the original source. Write $\lambda$ for Lebesgue measure and $\Pi$ for the space of Borel probabilities on $I^2$ with both marginals $\lambda$. If $(X,S),(Y,T)$ are independent with law $\pi\in\Pi$, define $$U_\pi(X,Y)=\mathbb E[W(S,T)\mid X,Y].$$ This is a graphon, identified almost everywhere on $I^2$.

::: theorem
**Theorem 1**. *The weak-star envelope of $W$ is precisely $$\langle W\rangle=\{U_\pi:\pi\in\Pi\}.$$*
:::

First, if $\pi_j\Rightarrow\pi$, then $\pi_j\otimes\pi_j\Rightarrow\pi\otimes\pi$ by continuous product-function approximation on the compact space. For continuous $g(x,y)$, approximate $W(s,t)$ in $L^1(\lambda^2)$ by a continuous function $V$. The expectation against $g(X,Y)$ has error at most $\|g\|_\infty\|W-V\|_1$ uniformly in all couplings, since the two independent second coordinates have joint law $\lambda^2$. Weak convergence applies to the approximating continuous product. Then approximate arbitrary $L^1$ tests $g$ by continuous functions, using $0\le U_\pi\le1$. This proves weak-star continuity of $\pi\mapsto U_\pi$.

If $U\in\langle W\rangle$, there exist measure-preserving almost-bijections $\phi_j$ with $W^{\phi_j}\to U$ weak-star, since the predual $L^1$ is separable. The graph measures $(\operatorname{id},\phi_j)_\#\lambda$ have a weakly convergent subsequence in the compact set $\Pi$; continuity proves $U=U_\pi$ for its limit.

Conversely, partition $I$ into $m=2^r$ dyadic intervals $I_i$ of equal mass. Write $a_{ij}=\pi(I_i\times I_j)$. Divide each source $I_i$ into subintervals of lengths $a_{ij}$, indexed by $j$, and each target $I_j$ into subintervals of lengths $a_{ij}$, indexed by $i$. The equal-mass respective row and column sums ensure that these partitions exist. Map corresponding subintervals by translation. The graph measure of the resulting measure-preserving almost-bijection agrees with $\pi$ on each dyadic cell; consequently it converges weakly to $\pi$ as meshes vanish. By continuity its graphon pullback converges weak-star to $U_\pi$. This proves the theorem.

In terms of the disintegration $K(x,ds)$ of the coupling given $X=x$, the theorem states $$U(x,y)=\int W(s,t)K(x,ds)K(y,dt)$$ for precisely the structuredness relation $U\preceq W$, by Lemma 4.2(c) of [@dghrr]. The associated doubly stochastic Markov operator $Pf(x)=\int f(s)K(x,ds)$ satisfies $T_U=PT_WP^*$ for the integral-kernel operators. This is compression, not the fractional-isomorphism intertwining identity.

# Exact conditional expectation and step graphons

The coupling space $(I^2,\pi)$ is standard and atomless: any measurable set can be split at a first-coordinate threshold since its restricted first marginal has no atoms. Identify it modulo null sets with $I$, and write $X(z),S(z)$ for its coordinate maps. Put $$U'(z,z')=U(X(z),X(z')), \quad W'(z,z')=W(S(z),S(z')),
 \quad \mathcal A=\sigma(X).$$ Then $\mathbb E[W'\mid\mathcal A\otimes\mathcal A]=U'$. A measure-preserving pullback preserves weak isomorphism: approximate any graphon by step kernels on finite partitions; the preimage partition has the same masses, so an almost-bijection matches their cells. The cut distance between pullback and the original is at most twice the $L^1$ approximation error. Hence $U',W'$ have cut distance zero to $U,W$, respectively. This is the exact requested representation, and the converse is the original Theorem 4.3.

In particular let step graphons have positive class masses $p_i,q_j$ and matrices $B,C$, respectively. Then $U\preceq W$ precisely if $$A_{ij}\ge0,\quad\sum_j A_{ij}=1,\quad \sum_i p_i A_{ij}=q_j,
 \qquad B=ACA^\top .$$ Necessity follows by averaging the coupling formula over each pair of classes with $A_{ij}=\pi(U_i\times W_j)/p_i$. For sufficiency, give $\pi$ density $A_{ij}/q_j$ on the paired classes; the constraints give both marginals and the formula yields $U$.

# Simultaneous nested realization

Suppose $U_1\preceq U_2\preceq\cdots\preceq W$. Choose couplings for successive pairs and construct a Markov path $X_1,X_2,\ldots$ with these transition kernels and all marginals $\lambda$. For an independent path $Y$, $U_i(X_i,Y_i)$ is a bounded martingale in the filtration of the first $i$ coordinates of both paths, by the coupling formula. For each $N$ extend the path by a coordinate $X_*$ drawn from the coupling kernel from $U_N$ to $W$, conditionally on $X_N$. Keep the path marginal fixed. For independent extended paths the tower identity gives, for $i\le N$, $$\mathbb E[W(X_*,Y_*)\mid X_1,\ldots,X_i,Y_1,\ldots,Y_i]
   = U_i(X_i,Y_i).$$ Extract a weak limit of the extended path laws on the compact product space. Testing by continuous functions of the first $i$ coordinates and approximating $W,U_i$ in $L^1(\lambda^2)$ passes the identity to the limit by the same uniform marginal argument. Continuous tests are dense in $L^1$ for the fixed path-coordinate marginal. The limit space is atomless by its uniform first coordinate. Transfer back to $I$; the sub-sigma-algebras generated by the first $i$ coordinates are nested and the conditioning identities hold on the same representative of the upper graphon.

# Related work and scope {#related-work-and-scope .unnumbered}

The original paper [@dghrr] establishes the forward conditional-expectation implication and uses a related coupling of scalar value distributions in Lemma 4.22. Density of permutation graphs in bistochastic probabilities is classical; the dyadic construction above recalls it. The vertex-product coupling supplies the converse with an exact common representative. No claim concerns simultaneous arbitrary partially ordered families or algorithmic tractability of the quadratic finite criterion.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the fixed-marginal weak-continuity argument, exact vertex-coupling representation and countable-chain construction, and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source order/envelope equivalence, measurable approximation under fixed marginals, weak isomorphism, and exact conditional expectations.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
