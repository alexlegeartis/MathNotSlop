# The conjectured constant

Write $I=[a,a+nh]$. Composite Simpson quadrature $S$ sums, over $n$ panels of width $h$, the values at their endpoints and midpoints with weights $h/6,2h/3,h/6$. Write $L(f)=\int_I f-S(f)$ and let $[f]_\alpha=\sup_{u\ne v}|f(u)-f(v)|/|u-v|^\alpha$. For $0<\alpha\le1$, Cruz-Uribe and Neugebauer (Cruz-Uribe and Neugebauer 2002, Theorem 1.1) proved $$|L(f)|\le C_{n,\alpha}(I)\inf_{P\in\mathcal P_3}[f-P]_\alpha,\qquad
 C_{n,\alpha}(I)=\frac{2(1+2^{\alpha+1})|I|^{1+\alpha}}
 {(1+\alpha)6^{1+\alpha}n^\alpha},                     \label{eq:est}$$ where $\mathcal P_3$ consists of polynomials of degree at most three. Their condition $P(0)=0$ leaves the infimum unchanged, since the seminorm ignores constants. Remark 1.2 of (Cruz-Uribe and Neugebauer 2002) asks:

> We conjecture that inequality (1.5) is sharp, but we have been unable to construct an example which shows this.

Their (1.5) is <a href="#eq:est" data-reference-type="eqref" data-reference="eq:est">[eq:est]</a>.

# The extremizer

Let $E=\{a+jh:0\le j\le n\}$ be the endpoint grid and $O=\{a+(j+\frac12)h:0\le j<n\}$ the midpoint grid. Write $d_E(t)$ and $d_O(t)$ for distances to those sets. More generally, fix $0<\lambda<1/2$ and let $Q_\lambda$ use weights $h(\lambda,1-2\lambda,\lambda)$ on each panel. Let $\omega$ be a continuous nondecreasing subadditive modulus with $\omega(0)=0$. Write $\mathcal H_\omega$ for the functions satisfying $|f(u)-f(v)|\le\omega(|u-v|)$.



**Theorem 1**. *The maximum of $|\int_I f-Q_\lambda(f)|$ on $\mathcal H_\omega$ is $$2n\left(\int_0^{\lambda h}\omega(u)\,du+
 \int_0^{(1/2-\lambda)h}\omega(u)\,du\right).$$ It is attained by $$F(t)=\min\{c+\omega(d_E(t)),\,\omega(d_O(t))\},\qquad
 c=\omega((1/2-\lambda)h)-\omega(\lambda h).$$*





*Proof.* Assign the three consecutive cells of lengths $h(\lambda,1-2\lambda,\lambda)$ to the left endpoint, midpoint and right endpoint. Integrate $|f(t)-f(v)|\le\omega(|t-v|)$ in each cell with node $v$.

Distance to a set is $1$-Lipschitz and subadditivity gives $|\omega(u)-\omega(v)|\le\omega(|u-v|)$. Both operands and their minimum therefore have the required modulus. On the first half-panel the operands increase and decrease, respectively, meeting at distance $\lambda h$ from its left endpoint; the right half is reflected. Since $F=c$ at endpoints and $F=0$ at midpoints, it saturates $F(t)-F(v)=\omega(|t-v|)$ on every assigned cell. ◻



Taking $\lambda=1/6$ and $\omega(u)=u^\alpha$ produces $C_{n,\alpha}(I)$ in <a href="#eq:est" data-reference-type="eqref" data-reference="eq:est">[eq:est]</a>. The function $F$ has $[F]_\alpha=1$ since it saturates the modulus on a node cell. As $L(F)=C_{n,\alpha}(I)$, <a href="#eq:est" data-reference-type="eqref" data-reference="eq:est">[eq:est]</a> forces $\inf_P[F-P]_\alpha=1$ as well.

# Equality modulo cubic polynomials

Every nontrivial equality case of <a href="#eq:est" data-reference-type="eqref" data-reference="eq:est">[eq:est]</a> is $P+kF$ with $P\in\mathcal P_3$ and $0\ne k\in\mathbb R$. To see necessity, minimize $[f-P]_\alpha$ first: modulo constants the polynomial subspace is finite-dimensional, and bounded subsets of it have compact closure, so a minimizer exists. After subtracting it, normalizing and choosing the sign, equality requires $g(t)-g(v)=|t-v|^\alpha$ on every assigned cell. Indeed the integral of each continuous nonnegative slack is zero. At a meeting point this forces the adjacent endpoint and midpoint data to differ by $c$. The cells cover a connected chain, so all nodal values, and then the function, agree with $F$ up to a common additive constant. Conversely $L$ annihilates $\mathcal P_3$, and the quotient seminorm of $F$ is one, proving sufficiency. Polynomials give the trivial equality $0=0$.

# Related work

Cruz-Uribe and Neugebauer proved the upper estimate, the trapezoid analogue, and the Lipschitz endpoint (Cruz-Uribe and Neugebauer 2002, Corollary 1.4 and Remark 1.11). The distance envelope is the classical Lipschitz extension construction (McShane 1934) applied with the modulus distance $\omega(|u-v|)$ (a pseudometric if it vanishes away from zero). The point here is the choice of two nodal heights making the envelope’s cells exactly match Simpson’s weights. We optimize the error of this prescribed rule, not the choice of quadrature nodes.

# AI Usage

OpenAI Dot derived the extremizer, modulus formula and equality class.

# AI Reviewers

A separate OpenAI Dot review checked the original conjecture, cell weights, saturation and equality classification. No human or formal review is claimed.





Cruz-Uribe, David, and C. J. Neugebauer. 2002. “Sharp Error Bounds for the Trapezoidal Rule and Simpson’s Rule.” *Journal of Inequalities in Pure and Applied Mathematics* 3 (4): Article 49.





McShane, E. J. 1934. “Extension of Range of Functions.” *Bulletin of the American Mathematical Society* 40: 837–42. <https://doi.org/10.1090/S0002-9904-1934-05978-0>.




