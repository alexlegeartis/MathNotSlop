# Question

Let $K$ be a nonempty compact metrizable convex subset of a real locally convex Hausdorff space, and let $\mu=\alpha-\beta$ be the Jordan decomposition of a finite signed Borel measure with $M=\mu(K)>0$. Niculescu and Persson (Niculescu and Persson 2004, sec. 9, pp. 682–683) ask to characterize those $\mu$ for which

> $$\frac{1}{\mu(K)}\int_K f(x)\,d\mu(x)\le
>  \int_{\operatorname{Ext}K} f(x)\,d\lambda(x)$$ for some Borel probability measure $\lambda$ supported on $\operatorname{Ext}K$ and every continuous convex $f:K\to\mathbb R$.

We use $\mu(f)=\int f\,d\mu$ and the analogous notation for other measures.



**Theorem 1**. *The following are equivalent.*

1.  *The upper bound in the question holds.*

2.  *$\mu(g)\ge0$ for every nonnegative continuous concave $g$.*

3.  *There is a nonnegative measure $\pi$ on $K\times K$ whose second marginal is $\beta$, whose first marginal is at most $\alpha$, and such that $$\int \phi(x)a(y)\,d\pi(x,y)\le
     \int_K \phi(x)a(x)\,d\alpha(x)$$ for every nonnegative continuous $\phi$ and nonnegative continuous affine $a$.*

4.  *Every finite linear feasibility test described below has a solution.*



# Proof by reduction to positive-measure Choquet theory

From (i), apply the inequality to $-g$ for (ii). Conversely $\max_K f-f$ is nonnegative concave, so (ii) implies $\mu(f)\le M\max_K f$. The set of nonnegative measures $\eta$ on $K$ of mass $M$ is weak-\* compact. Every finite collection of constraints $\eta(f_i)\ge\mu(f_i)$ has a common solution: if not, separate the compact convex set of vectors $(\eta(f_i))_i$ from the translated positive orthant $(\mu(f_i))_i+\mathbb R_+^r$. The separating coefficients $c_i\ge0$ yield $M\max_K\sum_i c_i f_i<\mu(\sum_i c_i f_i)$, a contradiction. Compactness gives a single $\eta$ satisfying all convex tests. The classical maximal-measure theorem (Phelps 2001) gives a probability $\lambda$ supported on $\operatorname{Ext}K$ dominating $\eta/M$ in convex order. This proves (i).

To obtain (iii) from (i), rearrange the convex inequalities as $\alpha\preceq_{\mathrm{cx}}\gamma=\beta+M\lambda$. Cartier’s theorem (Cartier, Fell, and Meyer 1964; Davidson and Kennedy 2021) supplies a barycentric coupling $T$ of the two nonnegative measures of equal mass: its conditional output at $x$ has average $x$ for $\alpha$-almost every $x$. Set $$d\pi(x,y)=\frac{d\beta}{d\gamma}(y)\,dT(x,y).$$ Its second marginal is $\beta$ and $0\le\pi\le T$, proving the asserted affine inequalities and first-marginal domination.

Conversely, disintegrate $\pi=\alpha(dx)\kappa_x(dy)$ with subprobabilities $\kappa_x$. Put $r(x)=1-\kappa_x(K)$. The inequalities in (iii), tested against all $\phi$, give $a(x)-\kappa_x(a)\ge0$ almost everywhere for nonnegative affine $a$. By separability of $C(K)$ this holds simultaneously for the whole nonnegative affine cone outside one null set, using a countable dense subset and uniform approximation. If $r(x)=0$, the residual affine functional vanishes (test both signs after adding constants). Otherwise the residual divided by $r(x)$ is positive on nonnegative affine functions and equals 1 on constants. It is evaluation at a unique $z(x)\in K$: any inconsistent finite affine moment vector could be separated from the compact convex projected set $K$, contrary to positivity. Compactness gives existence for all affine coordinates, and they separate points. The resulting $z$ is measurable by a countable affine embedding of compact $K$ in $\mathbb R^\mathbb N$. Define it arbitrarily when $r=0$. The probability kernel $$\kappa_x+r(x)\delta_{z(x)}$$ has barycenter $x$. Jensen’s inequality gives $\alpha\preceq_{\mathrm{cx}}\beta+\int r(x)\delta_{z(x)}\,d\alpha(x)$. The added measure has mass $M$; applying the classical boundary dilation to it proves (i).

# Finite linear feasibility tests

Choose a dense sequence $a_l$ of continuous affine functions in the uniform norm and a compatible metric on $K$. For each $m\ge1$ take a finite Borel partition into nonempty cells $A_i$ of diameter at most $1/m$, on each of which every $a_l$ with $l\le m$ has oscillation at most $1/m$. Let $x_i\in A_i$, $p_i=\alpha(A_i)$ and $q_i=\beta(A_i)$. The test at level $m$ asks for nonnegative arrays $t_{ij},r_{ij}$ satisfying $$\sum_j(t_{ij}+r_{ij})=p_i,\qquad \sum_i t_{ij}=q_j,$$ $$\left|\sum_j(t_{ij}+r_{ij})(a_l(x_j)-a_l(x_i))\right|
 \le2p_i/m\quad(l\le m).$$ Necessity follows by recording the product-cell masses of $\pi$ and $T-\pi$ from the preceding proof. The exact conditional affine moment is zero; replacing both coordinates by representatives changes each difference by at most $2/m$.

Conversely, from feasible arrays take $$T_m=\sum_{ij}(t_{ij}+r_{ij})\delta_{(x_i,x_j)},\qquad
 \pi_m=\sum_{ij}t_{ij}\delta_{(x_i,x_j)}.$$ Extract a jointly weakly convergent subsequence to $T,\pi$. Then $0\le\pi\le T$, $T_1=\alpha,\ \pi_2=\beta$ by the shrinking meshes. Each fixed affine moment satisfies $$\left|\int\phi(x)(a_l(y)-a_l(x))\,dT_m\right|
 \le2\alpha(K)\|\phi\|_\infty/m$$ eventually. Passing to the limit and using density gives the martingale identities for all continuous affine functions. Disintegration and Jensen imply $\alpha\preceq_{\mathrm{cx}}T_2$. The nonnegative measure $T_2-\beta$ has mass $M$, and its boundary dilation supplies $\lambda$ in (i).

For a polytope $K=\operatorname{conv}\{v_1,\ldots,v_L\}$ with vertices $v_k$, and $\alpha=\sum_i p_i\delta_{x_i}$, $\beta=\sum_j q_j\delta_{y_j}$, there is a simpler exact test. Find nonnegative arrays satisfying $$\sum_jt_{ij}+\sum_kr_{ik}=p_i,\quad
 \sum_j t_{ij}y_j+\sum_k r_{ik}v_k=p_ix_i,\quad
 \sum_i t_{ij}=q_j.$$ Necessity follows by splitting the barycentric coupling as above, since $M\lambda$ lives at the vertices. Sufficiency follows row by row from Jensen with $\lambda=M^{-1}\sum_{ik}r_{ik}\delta_{v_k}$. This produces the boundary measure itself.

# Signed majorization

The next paragraph of (Niculescu and Persson 2004, sec. 9) asks about extending Hardy–Littlewood–Pólya majorization. For two signed measures $\mu,\nu$ normalized to total mass 1, the inequality $\mu(f)\le\nu(f)$ for every continuous convex $f$ holds exactly when a positive barycentric coupling exists from $\mu^++\nu^-$ to $\mu^-+\nu^+$. Indeed, rearranging gives classical positive convex order and Cartier’s theorem applies. For atomic measures this is a nonnegative matrix with prescribed marginals and row barycenters. This is a direct dilation formulation of signed comparison, not a new positive-measure dilation theorem.

# Related Work

The earlier signed Choquet theorem of Niculescu (Niculescu 2002, Theorem 4) assumes Steffensen–Popoviciu positivity on nonnegative *convex* functions. The upper bound alone admits the larger class in the question. Horváth (Horváth 2025, Theorem 3.4) completely characterizes dual Steffensen–Popoviciu measures on compact real intervals by a tent integral criterion in 2025; the interval case is therefore not new. The characterization above treats arbitrary compact metrizable convex sets. Its proof uses classical Choquet maximality and the Cartier–Fell–Meyer positive dilation theorem (Cartier, Fell, and Meyer 1964; Phelps 2001; Davidson and Kennedy 2021). Targeted checks of subsequent literature and public problem collections found no matching general signed characterization.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the characterization, transport construction and finite linear tests, and checked the cited literature and original question.

# AI Reviewers

A separate OpenAI Dot agent reviewed the compactness/separation proof, positive coupling split, affine disintegration and finite linear-program limit, and confirmed the exact original scope. No formal verification is claimed.





Cartier, Pierre, J. M. G. Fell, and Paul-André Meyer. 1964. “Comparaison Des Mesures Portées Par Un Ensemble Convexe Compact.” *Bulletin de La Société Mathématique de France* 92: 435–45. <https://doi.org/10.24033/bsmf.1615>.





Davidson, Kenneth R., and Matthew Kennedy. 2021. “Choquet Order and Hyperrigidity for Function Systems.” *Advances in Mathematics* 385: 107774. <https://doi.org/10.1016/j.aim.2021.107774>.





Horváth, László. 2025. “Characterization of Dual Steffensen–Popoviciu Measures on Compact Intervals.” *Archiv Der Mathematik* 124: 457–68. <https://doi.org/10.1007/s00013-024-02098-3>.





Niculescu, Constantin P. 2002. “Choquet Theory for Signed Measures.” *Mathematical Inequalities & Applications* 5: 479–89. <https://files.ele-math.com/articles/mia-05-47.pdf>.





Niculescu, Constantin P., and Lars-Erik Persson. 2004. “Old and New on the Hermite–Hadamard Inequality.” *Real Analysis Exchange* 29: 663–86. <https://doi.org/10.14321/realanalexch.29.2.0663>.





Phelps, Robert R. 2001. *Lectures on Choquet’s Theorem*. 2nd ed. Springer.




