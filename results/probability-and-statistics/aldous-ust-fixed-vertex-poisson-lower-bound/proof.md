# Proof summary

Let $G$ be finite, connected, simple and $d$-regular with $d\ge1$, and $v$ a designated vertex. Let $T$ be a uniformly sampled spanning tree, $N=\deg_T(v)$, $D=N-1$. We prove
\[
 \mathbb P(D\le u)\le \mathbb P(\mathrm{Poi}(1)\le u)+3/d-1/d^2-1/d^3
\]
for every real $u$. This implies the exact 1990 Conjecture 13, and strengthens its limit inferior to a limit superior. Here $\mathrm{Poi}(m)$ denotes a Poisson variable of mean $m$, or its law where used in a distance.

Orient all edges incident to $v$ outward and the remaining edges arbitrarily. Each oriented edge $x\to y$ has incidence column $e_x-e_y$, in the vertex coordinate space $\mathbb R^n$, where $n=|V(G)|$. Let $B$ be the matrix of all columns and $B_v$ its star submatrix. The graph Laplacian is $L=BB^\top=dI_n-A$, with adjacency matrix $A$. Let $L^+$ denote the inverse on the sum-zero subspace, extended by zero on the constant vector. By the weighted matrix-tree theorem and determinant identity, weighting star edges by $z$ gives
\[
 \mathbb E z^N=\det(I_d+(z-1)K_v),
 \qquad K_v=B_v^\top L^+B_v.
\]
The full transfer-current matrix $B^\top L^+B$ is a symmetric projection; its principal submatrix $K_v$ satisfies $0\preceq K_v\preceq I_d$, where $\preceq$ is quadratic-form order. Since $B_v\mathbf1_d=L e_v$, we have $K_v\mathbf1_d=\mathbf1_d$. Write $S=\mathbf1_d^\perp$ and $\lambda_j\in[0,1]$ for the remaining $d-1$ eigenvalues on $S$. Factoring the generating function proves $D$ has the law of a sum of independent Bernoulli variables of parameters $\lambda_j$. This is a classical mixed-binomial count, not independence of actual star edges.

Let $W$ be the $d$ neighbors of $v$, and identify star coordinates with $W$. Let $A_W$ denote their induced adjacency matrix and $A_S=P_S A_W|_S$, with $P_S$ orthogonal projection. The embedding of $S$ into the vertex coordinate space by zero extension is isometric, and $B_v|_S$ is its negative. Let $U$ be the image. Then $K_v|_S$ is the compression of $L^+$ to $U$, while $dI_S-A_S$ represents the compression of $L$ to $U$. For each $f\in U$,
\[
 \langle f,L^+f\rangle
 =\max_{g\in\mathbf1_n^\perp}(2\langle f,g\rangle-\langle g,Lg\rangle)
 \ge\max_{g\in U}(2\langle f,g\rangle-\langle g,Lg\rangle).
\]
The last form represents the inverse of the compression. Hence
\[
 K_v|_S\succeq(dI_S-A_S)^{-1}\succeq(dI_S+A_S)/d^2,
\]
where the second inequality follows on an eigenvalue $\theta$ from $1/(d-\theta)-(d+\theta)/d^2=\theta^2/[d^2(d-\theta)]\ge0$. Every eigenvalue $\theta_j$ of $A_S$ lies in $[-(d-1),d-1]$ by the row-sum bound for $A_W$ and compression. Thus $\gamma_j=(d+\theta_j)/d^2\in[0,1]$. Min–max comparison of sorted eigenvalues, then coupling corresponding Bernoulli variables using independent uniforms, gives $D\succeq_{\rm st} Z=\sum_j\mathrm{Bernoulli}(\gamma_j)$ with independent summands. This means the CDF of $D$ is everywhere at most the CDF of $Z$.

Write $e(W)$ for the number of edges within $W$. The trace identity
\[
 \operatorname{tr} A_S=\operatorname{tr} A_W
    -\mathbf1_d^\top A_W\mathbf1_d/d
    =-2e(W)/d\in[-(d-1),0]
\]
and $\operatorname{tr}(A_S^2)\le\|A_W\|_F^2=2e(W)\le d(d-1)$ imply
\[
 1-2/d+1/d^2\le\mu=\sum_j\gamma_j
  =(d-1)/d+\operatorname{tr}A_S/d^2\le1-1/d,
\]
\[
 \sum_j\gamma_j^2
 = (d-1)/d^2+2\operatorname{tr}A_S/d^3+
   \operatorname{tr}(A_S^2)/d^4
 \le1/d-1/d^3 .
\]
The notation $\|\cdot\|_F$ denotes the Frobenius norm. Since total variation (the supremum of probability differences over events) between Bernoulli$(p)$ and Poisson$(p)$ equals $p(1-e^{-p})\le p^2$, independent maximal couplings of the summands give $d_{\rm TV}(\mathcal L(Z),\mathrm{Poi}(\mu))\le\sum_j\gamma_j^2$. Add an independent $\mathrm{Poi}(1-\mu)$ variable to couple the Poisson sums, with disagreement probability at most $1-\mu$. The triangle inequality gives
\[
 d_{\rm TV}(\mathcal L(Z),\mathrm{Poi}(1))
 \le1/d-1/d^3+1-\mu
 \le3/d-1/d^2-1/d^3 .
\]
Combining with stochastic domination proves the theorem, including the empty spectral list when $d=1$.

For complete graphs, Prüfer codes give $D\sim\mathrm{Binomial}(n-2,1/n)\to\mathrm{Poi}(1)$, so an asymptotically larger universal Poisson parameter is impossible. No optimal error order is claimed. Moreover, along any $d\to\infty$ sequence, $\mathbb ED\to1$ implies total variation convergence to $\mathrm{Poi}(1)$ because the monotone comparison coupling has $\mathbb P(D\ne Z)\le\mathbb ED-\mu\to0$. Conversely if $D\to\mathrm{Poi}(1)$ in law, for fixed $0<z<1$ its Bernoulli product satisfies $\mathbb E z^D\le e^{-(1-z)\mathbb ED}$, and the positive limiting generating function bounds the means. The same product gives $\mathbb E e^{aD}\le e^{(e^a-1)\mathbb ED}$ for every fixed $a>0$, hence uniform integrability and convergence of means.

The star count law is credited to Bapat (1992) via Lyons–Peres, p. 125, and the transfer-current theorem to Burton–Pemantle (1993). The typical uniformly sampled root local limit of Nachmias–Peres (2022), the weighted uniform-root extension of Kúsz (2025/2026), and the typical-root second moment of Tang–Zhang (2026) are distinct. The independent reviewer supplied the sharper tangent bound and trace calculation contained here; the original independent proof with the capped lower parameters $1/(d+\max(-\theta_j,0))$ yielded a valid weaker error $O(d^{-1/2})$. No additional count for the mean criterion or for adjacent Conjecture 14.