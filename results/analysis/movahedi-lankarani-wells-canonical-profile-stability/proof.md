# The question

Let $X$ be compact with finite Borel measure $\mu$ of full support. For a continuous metric $\rho$ define the normalized distance profile $$q^\rho_{x,y}(z)=\frac{\rho(x,z)-\rho(y,z)}{\rho(x,y)}
 \quad(x\ne y),
 \qquad
 D(\rho,\sigma)=\sup_{x\ne y}\|q^\rho_{x,y}-q^\sigma_{x,y}\|_{L^2(\mu)}.$$ Membership in $I(X)$ means that the canonical distance-to-point map is lower-Lipschitz, equivalently $\inf_{x\ne y}\|q^\rho_{x,y}\|_2>0$. Movahedi-Lankarani and Wells (Movahedi-Lankarani and Wells 2005, 263, Section 5, question IX) ask whether every metric sufficiently near in $D$ to such a $\rho$ must be bi-Lipschitz equivalent to it. The answer is negative even for metrics induced by subsets of the real line.



**Theorem 1**. *There exist compact $X$, finite diffuse full-support $\mu$, a metric $\rho\in I(X)$, and metrics $\sigma_j\in I(X)$ with $D(\rho,\sigma_j)\to0$ such that $(X,\sigma_j)$ is not bi-Lipschitz equivalent to $(X,\rho)$, even by an arbitrary bijection.*





*Proof.* Let $X$ be the middle-thirds Cantor set, $\mu$ its natural Bernoulli measure, and $\rho(x,y)=|x-y|$. For $x<y$, the normalized profile is $-1$ to the left of $x$ and $+1$ to the right of $y$. On $[x,y]$ it is linear from $-1$ to $+1$. In particular its squared $L^2$ norm is at least $1-\mu([x,y])$. The maximum mass $\omega(h)$ of intervals of length at most $h$ tends to zero as $h\to0$, since $\mu$ is diffuse and supported on a compact set. For pairs separated by at least $h>0$, continuity on the compact pair space and full support give a strictly positive minimum profile norm (the profile has absolute value one at either endpoint). Thus $\rho\in I(X)$.

Let $F$ be an increasing homeomorphism of $[0,1]$, with $\|F-\mathrm{id}\|_\infty=e$, and put $\sigma_F(x,y)=|F(x)-F(y)|$. The two normalized profiles coincide outside $[x,y]$. Within it the $\sigma_F$ profile is $$-1+2\frac{F(z)-F(x)}{F(y)-F(x)}.$$ Their absolute difference is at most two, and also at most $8e/(y-x)$: subtract the two normalized fractions, using $0\le (F(z)-F(x))/(F(y)-F(x))\le1$ and deviations of each difference by at most $2e$. Splitting at distance $h$ yields $$D(\rho,\sigma_F)\le\max\{2\sqrt{\omega(h)},8e/h\}.$$ Hence uniform convergence $F_j\to\mathrm{id}$ implies $D(\rho,\sigma_{F_j})\to0$. In particular the lower-Lipschitz bound persists for all sufficiently large $j$ by the triangle inequality for profiles.

On $[0,3^{-j}]$ map the scaled original Cantor set onto the scaled two-map Cantor set of contraction ratio $2/5$, matching binary addresses in their increasing order. Extend affinely across gaps; outside this initial interval let $F_j$ be the identity. The address map and affine extension give a strictly increasing continuous homeomorphism fixing both endpoints, with uniform displacement at most $3^{-j}$. The image of $X$ consists of one copy of the ratio-$2/5$ Cantor set and finitely many old scaled copies. Its Hausdorff dimension is therefore $\log 2/\log(5/2)$, strictly exceeding $\log 2/\log 3$ for $X$, by the standard self-similar dimension formula (Hutchinson 1981). Since $\sigma_{F_j}$ is isometric to the image and bi-Lipschitz maps preserve Hausdorff dimension, no bi-Lipschitz equivalence is possible. ◻



# A positive local embedding result

The broader 2005 embedding theorem was withdrawn by the authors in their 2025 revisit (Movahedi-Lankarani and Wells 2025, Appendix); we do not use that theorem. The following restricted result independently recovers a useful neighborhood property for a Euclidean baseline.



**Theorem 2**. *If $X\subset\mathbb R^d$ is compact, $\rho$ is Euclidean distance, and $\rho\in I(X)$ with profile lower bound $\ell>0$, then a single finite-rank orthogonal projection $P$ on $L^2(\mu)$ satisfies $$\ell/2\le\|P q^\sigma_{x,y}\|_2\le\sqrt{\mu(X)}$$ for every continuous metric $\sigma$ with $D(\rho,\sigma)<\ell/4$. In particular $x\mapsto P[\sigma(x,\cdot)]$ embeds each such metric space into the same finite-dimensional Euclidean space with these bi-Lipschitz bounds.*





*Proof.* The normalized Euclidean profiles are relatively compact in $L^2(\mu)$. Indeed from any sequence choose convergent endpoints. When the limits differ, the profile convergence is uniform. When both tend to $p$, choose a convergent subsequence of unit directions $(x-y)/\|x-y\|$. At every $z\ne p$ the difference-of-squares identity gives pointwise convergence to the corresponding directional derivative of the distance to $z$. The bounded profile values at $z=p$ also admit a convergent subsequence, covering a possible atom. Since $|q|\le1$, dominated convergence gives $L^2$ convergence. Compactness of the closure gives a finite net of radius $\ell/4$; projection onto its span has error at most $\ell/4$ uniformly over all profiles. Therefore $$\|Pq^\sigma_{x,y}\|_2\ge
 \|q^\rho_{x,y}\|_2-\ell/4-D(\rho,\sigma)>\ell/2 .$$ The upper bound is immediate from $|q^\sigma|\le1$ and contraction. Multiplying by $\sigma(x,y)$ proves the claim. ◻



The counterexample shows the difference between remaining close in normalized profiles and retaining the original bi-Lipschitz class. The projection result establishes an embedding property for nearby metrics without requiring that stronger conclusion.

# AI Usage

An OpenAI Dot research agent developed the Cantor address deformation, profile bound, and finite-dimensional projection argument, and screened the original and later literature. OpenAI Dot prepared the manuscript.

# AI Reviewers

An independent OpenAI Dot mathematical review checked profile stability, full support, the Hausdorff dimension obstruction, and compactness of normalized Euclidean profiles. No human or proof-assistant review is claimed.





Hutchinson, John E. 1981. “Fractals and Self-Similarity.” *Indiana University Mathematics Journal* 30: 713–47.





Movahedi-Lankarani, Hossein, and Robert Wells. 2005. “On Bi-Lipschitz Embeddings.” *Portugaliae Mathematica* 62 (3): 247–68. <https://www.emis.de/journals/PM/62f3/pm62f301.pdf>.





———. 2025. “Bi-Lipschitz Embeddings Revisited.” <https://arxiv.org/abs/2501.07648>.




