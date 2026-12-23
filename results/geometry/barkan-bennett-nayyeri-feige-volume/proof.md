# Which contractions?

In their work on higher-order metrics, Barkan, Bennett and Nayyeri ask

> whether Feige’s notion of volume is a (strong) $k$-metric. (Barkan, Bennett, and Nayyeri 2024, sec. 1.2, p. 13:12)

Let $S$ be a $k$-point subset of a finite metric space $(Y,\rho)$ and $d=k-1$. Write $$V_Y(S)=\sup_{f:Y\to\ell_2,\ \operatorname{Lip}(f)\le1}
          \operatorname{vol}_d\bigl(\operatorname{conv} f(S)\bigr).$$ The usual intrinsic volume in the volume-respecting embeddings literature is $V_S(S)$ (Feige 2000; Krauthgamer et al. 2005). The sentence introducing the question in (Barkan, Bennett, and Nayyeri 2024) instead describes contractions on all of $Y$. We set the volume of a tuple with a repeated vertex equal to zero. On distinct vertices both volumes are positive: embed $Y$ as a regular simplex of side $\min_{x\ne y}\rho(x,y)$. If injectivity is required in the supremum, combine $f$ with this simplex map in orthogonal summands with weights $\sqrt{1-\epsilon^2}$ and $\epsilon$, then let $\epsilon\downarrow0$.

# The intrinsic convention: a star

The weak simplex inequality would require that replacing each vertex of $S$ in turn by one fixed point $z$ gives $k$ volumes whose sum is at least the volume of $S$. Take the tree with center $z$ and $k$ unit-length edges; let $S$ consist of its leaves. A regular simplex of side $2$ realizes leaf volume $\sqrt{k}\,2^{d/2}/d!$. Each replacement set consists of $z$ and $d$ leaves. With the image of $z$ at zero, their image vectors have lengths at most $1$, so Hadamard’s inequality bounds the volume by $1/d!$. Orthonormal vectors attain it, as their pairwise distances are $\sqrt{2}\le2$. Thus the weak inequality already fails at $k=3$, where it reads $\sqrt{3}\le3/2$. In general the exact ratio of the two sides is $2^{(k-1)/2}/\sqrt{k}>1$ for $k\ge3$; maximality of the regular leaf simplex follows below.

# The ambient convention: a boundary identity

Fix $Y$. For an oriented $d$-simplex $T=[x_0,\dots,x_d]$ and a contraction $f:Y\to\ell_2$, define $$u_f(T)=\frac{(f(x_1)-f(x_0))\wedge\cdots\wedge(f(x_d)-f(x_0))}{d!}.$$ Its Hilbert exterior norm is precisely the volume. Expanding the wedge shows $u_f(T)$ is the evaluation on $\partial T$ of the alternating assignment $[y_1,\dots,y_d]\mapsto f(y_1)\wedge\cdots\wedge f(y_d)/d!$. Consequently, whenever a real $d$-chain $\alpha=\sum_T a_T T$ on $Y$ has $\partial\alpha=\partial S$ (with an orientation chosen on $S$), $$\|u_f(S)\|\le \sum_T |a_T|\|u_f(T)\|
 \le\sum_T |a_T| V_Y(T).$$ Taking the supremum over $f$ gives the strong simplex inequality. Here it matters that the same $f$ is available on every simplex. At $k=2$ both conventions recover the original distance: the distance to one endpoint is a scalar contraction on all of $Y$.

# Sharp loss from one extra point



**Theorem 1**. *If $Y'=Y\cup\{z\}$ is a one-point metric extension and $|S|=k$, then $$V_{Y'}(S)\le V_Y(S)\le
 \left(\frac{2(k-1)}k\right)^{(k-1)/2} V_{Y'}(S).$$ The second constant is best possible even for $Y=S$.*





*Proof.* The first inequality is restriction. For the second, project a contraction on $Y$ orthogonally to the affine span of the images of $S$, now regarded as a subspace of $\mathbb R^d$. For $y\in Y$ the balls of centers $f(y)$ and radii $\rho(y,z)$ intersect pairwise by the triangle inequality. By Grünbaum’s theorem on the Euclidean expansion constant (Grünbaum 1959, Thm. 3), multiplying all radii by $L=\sqrt{2d/(d+1)}$ produces a common point. Map $z$ there and scale all image coordinates by $1/L$. The resulting contraction on $Y'$ preserves $L^{-d}$ times the original image volume. Take the supremum.

For sharpness let $Y$ consist of the leaves of the preceding star, and add its center. For $k=d+1$ points $p_i$ in $\mathbb R^d$, write $C=\sum_i(p_i-\bar p)(p_i-\bar p)^T$. Their simplex volume $V$ satisfies $(d!V)^2=k\det C$: translate $p_k$ to zero and take $M$ with columns $p_1,\dots,p_d$, giving $C=M(I-\mathbf1\mathbf1^T/k)M^T$. For the leaves alone, $$\operatorname{tr}C=k^{-1}\sum_{i<j}|p_i-p_j|^2\le2d.$$ Thus $(d!V)^2\le k2^d$ by the arithmetic–geometric mean inequality. With the center present the leaves must all lie in the unit ball, so $\operatorname{tr}C=\sum_i|p_i|^2-k|\bar p|^2\le k$ when the center image is the origin. Now $(d!V)^2\le k(k/d)^d$. The first bound is attained by a regular simplex of side $2$, the second by one on the unit sphere centered at the origin. Their volume ratio is exactly the claimed factor. ◻



# Related work and scope

Feige introduced volume-respecting embeddings (Feige 2000); the intrinsic convention is explicit in the primary work of Krauthgamer, Lee, Mendel and Naor (Krauthgamer et al. 2005). The fixed-map simplex inequality is part of (Barkan, Bennett, and Nayyeri 2024); its preservation under a common supremum is all that the ambient conclusion requires. The single-point estimate uses Grünbaum’s classical sharp expansion factor, not a new ball-intersection theorem. We cite the question as printed in the conference version, without attributing an open-status claim to the subsequent journal version (Barkan, Bennett, and Nayyeri 2026). No result is claimed here about Feige’s minimum-spanning-tree volume proxy.

# AI Usage

OpenAI Dot developed the star example, identified the change of domain between the two definitions, and derived the sharp one-point volume comparison.

# AI Reviewers

A separate OpenAI Dot review checked the source question, the real-chain boundary identity, the Hadamard computation, and the sharp extension factor, including its equality case. No human review or proof-assistant verification is claimed.





Barkan, Willow, Huck Bennett, and Amir Nayyeri. 2024. “Topological $k$-Metrics.” In *40th International Symposium on Computational Geometry (SoCG 2024)*, 293:13:1–13. LIPIcs. <https://doi.org/10.4230/LIPIcs.SoCG.2024.13>.





———. 2026. “Topological $k$-Metrics.” *Discrete & Computational Geometry* 75: 343–90. <https://doi.org/10.1007/s00454-025-00797-4>.





Feige, Uriel. 2000. “Approximating the Bandwidth via Volume Respecting Embeddings.” *Journal of Computer and System Sciences* 60: 510–39. <https://doi.org/10.1006/jcss.1999.1682>.





Grünbaum, Branko. 1959. “On Some Covering and Intersection Properties in Minkowski Spaces.” *Pacific Journal of Mathematics* 9: 487–94.





Krauthgamer, Robert, James R. Lee, Manor Mendel, and Assaf Naor. 2005. “Measured Descent: A New Embedding Method for Finite Metrics.” *Geometric and Functional Analysis* 15: 839–58.




