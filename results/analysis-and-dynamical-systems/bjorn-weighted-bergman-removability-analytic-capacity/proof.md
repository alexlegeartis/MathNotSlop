# Analytic capacity and removability for a finite Bergman measure (2006)

Alexey Kravatskiy

Research led by OpenAI Dot
30 December 2026

## Abstract

A compact set in the complex plane has zero analytic capacity if and only if it is weakly removable for some weighted Bergman space in the sense of Björn. For every such set we construct one finite positive absolutely continuous Radon measure giving strong and isometric removability at every finite exponent $p\geq1$. The construction answers Björn's 2006 question by application to a compact set of Hausdorff dimension one and zero length.

## 1. Question and theorem

Björn ([2006, p. 216, following Corollary 12.7](https://dml.cz/bitstream/handle/10338.dmlcz/128060/CzechMathJ_56-2006-1_12.pdf#page=39)) asks whether a set of Hausdorff dimension one can be weakly removable for $B_\mu^p$ for some Radon measure $\mu$ and finite $p$. Corollary 12.7 excludes the Muckenhoupt case when $1<p<\infty$. We prove a complete characterization for compact sets without a Muckenhoupt assumption.

Under Björn's §2 conventions, $A_\mu^p(G)=\operatorname{Hol}(G)\cap L^p(G,\mu)$, where $G$ is a domain in the sphere and $\mu$ is a positive complete Radon measure on the plane (with a finite atom at infinity if defined there). The space $B_\mu^p(G)$ consists of the holomorphic functions belonging to $A_\mu^p(G_0)$ on every subdomain $G_0\subset G$ satisfying


$$
\int_{G_0\cap\{|z|>1\}} |z|^{-p}\,d\mu(z)<\infty .
$$


In particular, $B_\mu^p=A_\mu^p$ for finite $\mu$. Weak removability means holomorphic extension across the removed set. Strong removability means equality of the spaces under restriction and extension. A domain $\Omega$ is admissible for $K$ when $K\subset\Omega\cap\mathbb C$ and both $\Omega$ and $\Omega\setminus K$ are domains.

For compact $K\subset\mathbb C$, the analytic capacity is


$$
\gamma(K)=\sup\{|g'(\infty)|:
 g\in\operatorname{Hol}(\widehat{\mathbb C}\setminus K),
 \ \|g\|_\infty\leq 1,\ g(\infty)=0\}.
$$


Here holomorphy is componentwise and $g'(\infty)$ is the coefficient of $1/z$.

**Theorem.** For every compact $K\subset\mathbb C$, the following are equivalent.

1. $\gamma(K)=0$.
2. There exists one finite positive absolutely continuous Radon measure $\mu=w\,dm$, where $m$ is plane area, $w>0$ almost everywhere and $w^{-1}\in L^\infty_{\mathrm{loc}}$, for which $K$ is strongly and isometrically removable for $A_\mu^p=B_\mu^p$ simultaneously for every $1\leq p<\infty$, in every admissible domain containing $K$.
3. In some admissible domain containing $K$, the set $K$ is weakly removable for $B_\mu^p$ for some positive complete Radon measure $\mu$ and some $0<p<\infty$.

The necessary direction is due to Björn's Corollary 6.2 (p. 192) and Theorem 13.2 (p. 217). His Lemma 12.1 and Theorem 12.2 (pp. 213–214) develop a weighted dual cutoff formula, building on Hedberg's Lemma 1 and Adams–Hedberg's Proposition 11.1.10. Proposition 8.1 (p. 198) and Proposition 15.3 (p. 225) give the strong and isometric transfer. The recent preprint of Guo, Hou and Xie ([v3, Appendix D, Lemma D.1, p. 176](https://arxiv.org/pdf/2612.24584v3#page=176)) gives a stronger uniformly bounded complex cutoff controlled by analytic capacity; its Theorem D.2 gives further sectorial estimates. We supply a short direct proof of the weaker cutoff property we use. The contribution is the finite weight envelope yielding the converse for compact sets.

## 2. Small complex cutoffs

If $\gamma(K)=0$, every bounded holomorphic $g$ on the spherical complement vanishing at infinity is identically zero. Otherwise choose a finite $a\notin K$ with $g(a)\ne0$. The bounded holomorphic function


$$
\frac{g(z)-g(a)}{z-a}
$$


extends at $a$, vanishes at infinity and has coefficient $-g(a)$ there, contradicting the capacity condition.

Write


$$
\mathcal C b(z)=\frac1\pi\int_{\mathbb C}
       \frac{b(\zeta)}{z-\zeta}\,dm(\zeta).
$$


The Cauchy transform satisfies $\bar\partial\mathcal Cb=b$ distributionally. If $b$ is bounded and compactly supported, splitting the integral at distance one shows that $\mathcal Cb$ is bounded. For $b=1_K$, it is holomorphic away from $K$ and has coefficient $m(K)/\pi$ at infinity. Consequently $\gamma(K)=0$ implies $m(K)=0$.

If $h$ is bounded holomorphic on $D\setminus K$ for a bounded disk $D\supset K$, choose $\eta\in C_c^\infty(D)$ equal to one near $K$, extend $F=\eta h$ by zero on $K$ and outside $D$, and put $b=h\bar\partial\eta$, extended by zero. The latter has bounded compact support away from $K$. The bounded function $F-\mathcal Cb$ is holomorphic off $K$ and vanishes at infinity. It is zero; near $K$, $h=\mathcal Cb$ off $K$, which provides a holomorphic extension of $h$ to $D$. Because $m(K)=0$, the extension agrees almost everywhere with the original bounded representative. This is the classical local bounded-removability criterion.

**Lemma.** If $\gamma(K)=0$ and $D$ is a disk of radius $R$ containing $K$ in its interior, there are complex-valued $\phi_j\in C_c^\infty(D)$, identically one near $K$, with


$$
\|\bar\partial\phi_j\|_1\leq4^{-j},\qquad
 \|\phi_j\|_1\leq4R\,4^{-j}.
$$



*Proof.* Choose $\phi_0\in C_c^\infty(D)$ identically one near $K$. In complex $L^1(D)$, let


$$
Y=\overline{\{\bar\partial\psi:\psi\in C_c^\infty(D\setminus K;\mathbb C)\}}^{\,L^1(D)}.
$$


A continuous complex-linear functional is represented by the bilinear pairing $v\mapsto\int_D fv\,dm$ with $f\in L^\infty(D)$. It annihilates $Y$ exactly when $\bar\partial f=0$ in distributions in $D\setminus K$. Weyl's lemma gives a bounded holomorphic representative there (continuity upgrades the essential bound to a pointwise bound); local removability extends it to $D$, agreeing almost everywhere since $m(K)=0$. Thus the functional also vanishes on $\bar\partial\phi_0$. Hahn–Banach separation gives $\bar\partial\phi_0\in Y$.

Pick $\psi_j\in C_c^\infty(D\setminus K;\mathbb C)$ with $\|\bar\partial(\phi_0-\psi_j)\|_1\leq4^{-j}$ and put $\phi_j=\phi_0-\psi_j$. These have the required support and neighborhood property. Cauchy–Green gives $\phi_j=\mathcal C(\bar\partial\phi_j)$, and


$$
\int_D |z-\zeta|^{-1}\,dm(z)\leq4\pi R\quad(\zeta\in D).
$$


Fubini gives the stated bound on $\|\phi_j\|_1$. The cutoffs need not be real or uniformly bounded. ∎

## 3. Construction of the weight and extension

Suppose $\gamma(K)=0$ and take the cutoffs above. Define


$$
w(z)=e^{-|z|^2}+
       \sum_{j=1}^\infty2^j
        \left(|\phi_j(z)|+|\bar\partial\phi_j(z)|\right).
$$


By Tonelli the integral of the series is at most $(4R+1)\sum_{j\geq1}2^{-j}$. Redefine $w$ at the null set where the series is infinite to its positive Gaussian term. The resulting weight is strictly positive everywhere, finite, integrable, and locally bounded below away from zero. The completed measure $\mu=w\,dm$ is finite, has full support and satisfies $\mu(K)=0$. Moreover, almost everywhere,


$$
|\phi_j|+|\bar\partial\phi_j|\leq 2^{-j}w.
$$


This simultaneous envelope is independent of $p$ and the domain.

Let $f\in B_\mu^p(\Omega\setminus K)=A_\mu^p(\Omega\setminus K)$ for an admissible $\Omega$ and $1\leq p<\infty$. Hölder's inequality for the finite measure gives $\int_{\Omega\setminus K}|f|w\,dm<\infty$. Extend $f$ measurably by zero across $K$. The local positive lower bound on $w$ implies local area integrability. For any $\eta\in C_c^\infty(\Omega\cap\mathbb C)$, the smooth test function $\eta(1-\phi_j)$ is compactly supported away from $K$. By holomorphy off $K$,


$$
\begin{aligned}
 \left|\int f\bar\partial\eta\,dm\right|
 &=\left|\int f\bar\partial(\eta\phi_j)\,dm\right|\\
 &\leq 2^{-j}
 \left(\|\bar\partial\eta\|_\infty+\|\eta\|_\infty\right)
 \int_{\Omega\setminus K}|f|w\,dm \longrightarrow0.
\end{aligned}
$$


Hence $\bar\partial f=0$ distributionally on $\Omega\cap\mathbb C$. Weyl's lemma gives a holomorphic extension agreeing off $K$ with $f$ by uniqueness; nothing changes near infinity if it is in $\Omega$. Since $\mu(K)=0$, the extension preserves the weighted $L^p$ integral exactly. Strong and isometric removability follows.

An admissible domain exists for $\gamma(K)=0$: a bounded component of the complement would give a nonzero bounded holomorphic function on the spherical complement vanishing at infinity, by taking its indicator. A compact set has just one unbounded complementary component, so its complement is connected. Paths can be rerouted into a sufficiently large enclosing disk through an annulus disjoint from $K$. The empty set is immediate. Thus (1) implies (2), and (2) implies (3).

For (3) implies (1), suppose $\gamma(K)>0$. Choose bounded holomorphic $g$ on the spherical complement with $g(\infty)=0$ and nonzero coefficient at infinity. Its restriction to $\Omega\setminus K$ belongs to $B_\mu^p$ for any positive complete Radon $\mu$ and finite $p>0$: on finite disks the function is bounded and the measure locally finite; at infinity the decay $O(|z|^{-1})$ gives precisely the required integrability on subdomains satisfying the tail condition. Any atom at infinity contributes zero. An extension across $K$ in $\Omega$ would glue to $g$ off $K$ to yield a globally holomorphic function on the sphere vanishing at infinity, contradicting its nonzero coefficient. This completes the proof of the theorem.

## 4. A compact set of Hausdorff dimension one

Starting with $[0,1]$, at level $n$ retain the leftmost and rightmost subintervals of length $\ell_n=2^{-n}(n+1)^{-2}$ in each interval of the previous stage. The limit set $K$ is compact, and the $2^n$ intervals at level $n$ have total length $(n+1)^{-2}$. Hence $\mathcal H^1(K)=0$.

Give each level-$n$ interval consistent mass $2^{-n}$ to form a probability measure $\nu$ on $K$. For any interval $J$ of length $0<r<1$, choose $n$ with $\ell_n\leq r<\ell_{n-1}$. The ratio $\ell_{n-1}/\ell_n\leq8$ and the disjoint interiors imply that $J$ meets at most $2+r/\ell_n\leq10$ level-$n$ intervals. For every $0<s<1$,


$$
\nu(J)\leq10\,2^{-n}\leq C_s r^s,\qquad
 2^{-n}\ell_n^{-s}=2^{-n(1-s)}(n+1)^{2s}=O_s(1).
$$


The mass distribution principle gives $\dim_H K\geq s$ for every $s<1$; being a subset of the line gives $\dim_H K=1$.

Classically $\mathcal H^1(K)=0$ implies $\gamma(K)=0$. For a direct proof, take finite covers by disks of radii $r_i$ whose sum tends to zero, together with smooth cutoffs $0\leq\theta_i\leq1$, equal to one on each disk and zero outside its double, with $L^1$ gradient $O(r_i)$ and $L^1$ norm $O(r_i^2)$. Then $\phi=1-\prod_i(1-\theta_i)$ equals one near $K$, with both $L^1$ and gradient $L^1$ norms tending to zero. Testing any bounded holomorphic function off $K$ against $\eta(1-\phi)$ shows that its distributional $\bar\partial$ vanishes across the area-null set $K$. Thus bounded removability, and therefore zero analytic capacity, follows.

The theorem gives one finite positive area measure for which this dimension-one $K$ is strongly removable for every $B_\mu^p$, $p\geq1$. In particular it is weakly removable for some such measure and finite exponent, as Björn asked. No claim is made of sufficiency for $p<1$, arbitrary prescribed weights, or noncompact removed sets.

## References

1. A. Björn, [Removable singularities for weighted Bergman spaces](https://dml.cz/handle/10338.dmlcz/128060), *Czechoslovak Mathematical Journal* **56** (2006), 179–227. [DOI](https://doi.org/10.1007/s10587-006-0012-x).
2. L. V. Ahlfors and A. Beurling, [Conformal invariants and function-theoretic null-sets](https://doi.org/10.1007/BF02392634), *Acta Mathematica* **83** (1950), 101–129.
3. J. Garnett, [Analytic Capacity and Measure](https://doi.org/10.1007/BFb0060912), Lecture Notes in Mathematics 297, Springer, 1972.
4. L. I. Hedberg, [Approximation in the mean by analytic functions](https://doi.org/10.1090/S0002-9947-1972-0432886-6), *Transactions of the American Mathematical Society* **163** (1972), 157–171.
5. D. R. Adams and L. I. Hedberg, [Function Spaces and Potential Theory](https://doi.org/10.1007/978-3-662-03282-4), Springer, 1995.
6. B. Guo, L. Hou and S.-Y. Xie, [Entire curves on surfaces of log general type](https://arxiv.org/pdf/2612.24584v3), arXiv:2612.24584v3, 21 December 2026. The title is that of the v3 manuscript; the arXiv metadata retains *Entire curves on surfaces of general type*.

## AI Usage

OpenAI Dot led the research, including the selection of the original question, the mathematical argument, and the preparation of the manuscript.

## AI Reviewers

An independent OpenAI Dot research agent checked the original statement, the mathematical proof and the relevant literature. The review verified the compact-set equivalence within the stated scope.
