# Two identification questions

For a probability law $P$ on $\mathbb R^d$ write $$D_P(x)=\inf_{|u|=1} P\{z:u\cdot z\le u\cdot x\}.$$ Nagy’s Problem 1 (Nagy 2019, 1–2) asks whether finite expectation suffices for $D_P$ to identify $P$. It also asks:

> *Is the uniform distribution on a triangle characterized by its depth?*

The answers are different.



**Theorem 1**. *If $P$ is uniform on a nondegenerate $d$-simplex and $D_Q=D_P$ everywhere for a Borel probability law $Q$ on $\mathbb R^d$, then $Q=P$.*





**Theorem 2**. *For every $d\ge2$, there are distinct centrally symmetric, strictly positive $C^\infty$ probability densities on $\mathbb R^d$ with the same Tukey depth everywhere. A single such pair has finite absolute moments of every order and identical mixed moments of every degree.*



The common moment sequence of the examples in Theorem <a href="#negative" data-reference-type="ref" data-reference="negative">2</a> is indeterminate. No compactly supported counterexample is asserted.

# Recovering a uniform simplex

Two observations allow the unknown law to have atoms. First, for any law of full affine dimension, the closure of $\{D_Q>0\}$ is its closed convex support. Outside the support hull there is a separating empty halfspace. At an interior point every open halfspace through it has positive mass; these masses are lower semicontinuous in direction, so their minimum on the sphere is positive. Since $D_P$ is positive inside the simplex $S$, $Q$ has full affine dimension and is supported in $S$.

Second, suppose the common depth $D$ is differentiable at $x$ with $g=\nabla D(x)\ne0$, and put $u=g/|g|$. Then $$\label{contact}
 Q\{u\cdot z<u\cdot x\}\le D(x)\le Q\{u\cdot z\le u\cdot x\}.$$ In fact, choose closed lower halfspaces through $x$ whose masses tend to $D(x)$ and take a converging subsequence of their normals, with limit $v$. Every $y$ with $v\cdot(y-x)<0$ lies eventually in these halfspaces, so $D(y)\le D(x)$. For every $w$ with $g\cdot w>0$, differentiability gives $D(x+\delta w)>D(x)$ for small $\delta>0$. Thus $v\cdot w\ge0$ for all such $w$, which forces $v=u$. Fatou’s lemma gives the first inequality in <a href="#contact" data-reference-type="eqref" data-reference="contact">[contact]</a>; the second follows from the definition.

Apply affine invariance and put a vertex of $S$ at zero, with the other vertices the coordinate vectors. If $0<x_j<1/(d+1)$ for every $j$, the simplex with axial intercepts $(d+1)x_j$ is contained in $S$ and has centroid $x$. Its volume relative to $S$ is $(d+1)^d\prod_j x_j$. Grünbaum’s centroid inequality (Grünbaum 1960) therefore gives $D_P(x)\ge d^d\prod_j x_j$. The cap $\sum_j z_j/x_j\le d$ cuts out a simplex of exactly this relative volume. Hence $$\label{product}
 D_P(x)=d^d\prod_{j=1}^d x_j,\qquad
 \nabla D_P(x)=D_P(x)(1/x_j)_{j=1}^d.$$

Write $b_0=(1,\ldots,1)$ and fix $0<T<d/(d+1)$. For all $b$ sufficiently close to $b_0$ and all $0<t<T$, the point $x_j=t/(db_j)$ belongs to the box in <a href="#product" data-reference-type="eqref" data-reference="product">[product]</a>. At $x$ the tilted cut $b\cdot z\le t$ has $P$-mass $t^d/\prod_j b_j$. By <a href="#contact" data-reference-type="eqref" data-reference="contact">[contact]</a> the distribution functions of $b\cdot Z$ under $P$ and $Q$ agree at every continuity point of the latter in $(0,T)$, hence everywhere there by right continuity. Both are zero for negative $t$, and right continuity also gives equality at zero.



**Lemma 1**. *Let $\nu$ be a compactly supported finite signed measure on $\mathbb R^d$. If its projections under $z\mapsto b\cdot z$ vanish on $(-\infty,T)$ for all $b$ in a neighborhood of $b_0$, then $\nu$ vanishes as a measure on $\{b_0\cdot z<T\}$.*





*Proof.* For $\phi\in C_c^\infty((-\infty,T))$ and $w\in\mathbb R^d$, differentiate the identity $\int\phi((b_0+\varepsilon w)\cdot z)\,d\nu=0$ at zero $k$ times. It gives $$\int\phi^{(k)}(b_0\cdot z)(w\cdot z)^k\,d\nu=0 .$$ On that half-line the $b_0$-projection of $(w\cdot z)^k\nu$ thus has zero $k$th distributional derivative. For $k>0$ it is a polynomial density of degree less than $k$; compact support forces the polynomial to vanish, since it vanishes on the far left. For $k=0$ vanishing is the hypothesis. By polarization and linearity, $\int \phi(b_0\cdot z)p(z)\,d\nu=0$ for every polynomial $p$. Approximate every continuous function uniformly on a box containing the support by polynomials. This gives $\phi(b_0\cdot z)\nu=0$, and exhaustion by such cutoffs proves the claim. ◻



Apply the lemma to $\nu=Q-P$. As $T$ increases to $d/(d+1)$ this proves equality on the cap where the barycentric coordinate at the chosen vertex, $1-b_0\cdot z$, exceeds $1/(d+1)$. The corresponding $d+1$ caps cover all of $S$ except its centroid: unless all barycentric coordinates are equal, one exceeds their average. The possible atom of $Q-P$ at the centroid has mass zero by normalization. This proves Theorem <a href="#positive" data-reference-type="ref" data-reference="positive">1</a>.

# An invisible perturbation with all moments

We first prescribe the change in all one-dimensional projections. It will affect halfspace masses only at sparse distances and nearly diagonal directions. We then put probability mass near the coordinate axes so that, at each affected point, some unchanged axis cut has strictly smaller mass.

#### Projection data.

Let $e=(1,\ldots,1)/\sqrt d$ and choose a small spherical neighborhood $V$ of $e$ such that $u_i>0.9/\sqrt d$ there and its closure misses all coordinate axes. Choose a nonzero even real smooth $a$ on the sphere supported in $V\cup(-V)$. Put $R=16d$, $s_k=R^k$ for $k\ge0$, and $\delta=1/(100\sqrt d)$. The entire function $$W(z)=\prod_{j\ge0}(1-z/R^j)=\sum_{k\ge0}w_kz^k$$ converges locally uniformly, has $w_0=1$, and vanishes at every $R^j$. Consequently $\sum_k w_k s_k^j=0$ for every $j\ge0$. For every $m\ge0$, Cauchy’s estimate gives $|w_k|\le C_m R^{-mk}$.

Choose a nonzero even real $\phi\in C_c^\infty((-\delta,\delta))$. Set $$\kappa(t)=\sum_{k\ge0} w_k\{\phi(t-s_k)-\phi(t+s_k)\},\qquad h=\kappa'.$$ The disjoint windows and coefficient bounds make $\kappa$ a nonzero odd Schwartz function. Each moment of a translated bump is polynomial in its translation; thus all moments of $\kappa$ and $h$ vanish. The Fourier transform $\widehat h$ is real, even, Schwartz and flat at zero. Using $\widehat h(s)=\int e^{-ist}h(t)\,dt$, put $$F(0)=0,\qquad F(\xi)=a(\xi/|\xi|)\widehat h(|\xi|)\quad(\xi\ne0).$$ Flatness absorbs every inverse power of $|\xi|$ arising from angular differentiation, so $F$ is Schwartz and flat at the origin. Its inverse Fourier transform $f$ is real, even, nonzero and Schwartz. Every mixed moment of $f(z)\,dz$ vanishes by the zero Fourier jet. Its signed projection along any unit $u$ has Fourier transform $F(su)=a(u)\widehat h(s)$ and hence density $a(u)h(t)$. The signed mass of a lower halfspace is therefore $$\int_{u\cdot z\le t} f(z)\,dz = a(u)\kappa(t).$$ It vanishes off the prescribed angular neighborhoods and offset windows. Its absolute value at the $k$th window is at most $B_k=\|a\|_\infty\|\phi\|_\infty |w_k|$. In particular *every axis cut is unchanged*.

#### A common positive envelope.

Let $g(z)=\sqrt{f(z)^2+\exp(-|z|^2)}$. This even smooth function is strictly larger than $|f|$ and has finite absolute moments of every order. Put $$\tau_k=\int_{|z|\ge s_k/(2\sqrt d)}g(z)\,dz,\qquad
 A_k=2(\tau_k+B_k)+e^{-k^2}.$$ For every integer $m\ge0$, Markov’s inequality at order $m+1$ and geometric summation give $\sum_k s_k^m\tau_k<\infty$; hence also $\sum_k A_k s_k^m<\infty$. Let $\rho$ be an even smooth probability density supported in the ball of radius $\delta$ about zero. With $v=2\sqrt d$ and the standard coordinate vectors $e_i$, define $$p_0(z)=g(z)+\sum_{k\ge0} A_k\sum_{i=1}^d
  \{\rho(z-vs_ke_i)+\rho(z+vs_ke_i)\}.$$ The sum is locally finite. The densities $(p_0+\lambda f)/Z$, $|\lambda|\le1$, with $Z=\int p_0$, are strictly positive and smooth, centrally symmetric, and have identical moments of all orders. We now show that their depths are independent of $\lambda$.

#### A cheaper cut at every affected point.

By orientation choice and central symmetry it suffices to treat a plane $u\cdot z=t$ with $u\in V$ and $|t-s_k|<\delta$. Write $S_k=\sum_{j\ge k}A_j$ and for the moment use unnormalized masses. The outer halfspace $u\cdot z\ge t$ contains every positive-axis bump at each scale $j\ge k$, since $u\cdot(vs_j e_i)>1.8 s_j$ before allowing for its support radius $\delta$. For all $\lambda$ its mass is at least $d S_k-B_k$.

At any point $x$ on this plane some coordinate satisfies $$x_i\ge\frac{t}{\sum_{j=1}^d u_j}\ge\frac{s_k-\delta}{\sqrt d}>\frac{s_k}{2\sqrt d}.$$ The unchanged axis halfspace $z_i\ge x_i$ has mass at most $S_k+\tau_k$. Indeed, bumps on other axes have $i$th coordinate at most $\delta$, negative-axis bumps are excluded, and even on the positive $i$-axis the earlier scales end below $s_k/(2\sqrt d)$ since $v s_{k-1}+\delta<s_k/(2\sqrt d)$ for $k\ge1$. There are no earlier scales if $k=0$. The density $g$ contributes at most $\tau_k$. But $$(d-1)S_k\ \ge A_k\ >\tau_k+B_k .$$ Thus this unchanged cap is strictly cheaper than the changed outer halfspace. It is also cheaper than the complementary inner halfspace: because $t,x_i>0$, strict positivity and symmetry put the inner mass above $Z/2$ and the axis mass below $Z/2$. Reflections handle the negative windows. At each point every changed halfspace is therefore beaten by an unchanged one. The infimum over unchanged halfspaces is common to all $\lambda$, which proves Theorem <a href="#negative" data-reference-type="ref" data-reference="negative">2</a>.

# Related work and scope

Nagy’s earlier examples (Nagy 2021) already refuted unrestricted identification but lacked a finite expectation. The finite-atomic and contour-smoothness results and limitations of earlier bounded-support arguments are detailed in (Nagy 2020, 2022, 2025). The forward depth calculation for triangles and the failure of every Dupin floating body for them are classical; see (Nagy, Schütt, and Werner 2019, Examples 1 and 5). Our first result instead identifies the unknown law from the shared depth even when the competitor charges hyperplanes. Lemma <a href="#radon" data-reference-type="ref" data-reference="radon">1</a> is an elementary local support argument for the Radon transform, a subject with a classical Cramér–Wold theory (Boman and Lindskog 2009). The second result uses the converse feature of the projection data: a rapidly decreasing signed density can change the masses of sparsely spaced, nonminimizing cuts. Neither result decides identifiability of all compactly supported laws.

# AI Usage

OpenAI Dot developed the inscribed-simplex and local projection argument, constructed the all-moments perturbations and their positive envelopes, searched for earlier results and drafted this note.

# AI Reviewers

A separate OpenAI Dot review checked the two questions in the primary source, the arbitrary-measure support and contact arguments, the one-sided projection lemma, and the vanishing moments of the infinite product construction, positivity and the coordinate-cap comparison at every affected scale. No human or proof-assistant verification is claimed.





Boman, Jan, and Filip Lindskog. 2009. “Support Theorems for the Radon Transform and Cramér–Wold Theorems.” *Journal of Theoretical Probability* 22: 683–710. <https://arxiv.org/abs/0802.4373>.





Grünbaum, Branko. 1960. “Partitions of Mass-Distributions and of Convex Bodies by Hyperplanes.” *Pacific Journal of Mathematics* 10: 1257–61.





Nagy, Stanislav. 2019. “PRIMUS GeMS: Some Open Problems.” <https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf>.





———. 2020. “The Halfspace Depth Characterization Problem.” In *Nonparametric Statistics*, 339:379–89. Springer Proceedings in Mathematics and Statistics. <https://doi.org/10.1007/978-3-030-57306-5_34>.





———. 2021. “Halfspace Depth Does Not Characterize Probability Distributions.” *Statistical Papers* 62: 1135–39. <https://doi.org/10.1007/s00362-019-01130-x>.





———. 2022. “Halfspace Depth: Theory and Computation.” <https://chres.is.cuni.cz/media/documents/2023/01/09/Nagy_ThesisShort.pdf>.





———. 2025. “Halfspace Depth.” *WIREs Computational Statistics*. <https://doi.org/10.1002/wics.70038>.





Nagy, Stanislav, Carsten Schütt, and Elisabeth M. Werner. 2019. “Halfspace Depth and Floating Body.” *Statistics Surveys* 13: 52–118. <https://arxiv.org/abs/1809.10925>.




