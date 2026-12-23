# Original question

A polygon is inscribed if all its vertices belong to the boundary. In 1994, Makeev proved that for prime $p<2n$, every interior point of a convex body in $\mathbb R^n$ lies in a plane section with an inscribed regular $p$-gon. Immediately afterwards he proposed the following extension (Makeev 1994, 129):

> For any cyclic $2n$-gon and any prescribed interior point, is there a plane section through that point with an inscribed similar copy of the polygon? *[Makeev (1994), Remark, p. 129, translated paraphrase](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&option_lang=eng&paperid=2185&what=fullt#page=2)*

Makeev explicitly asked the regular-hexagon instance in 2016 (Makeev 2016, 359). A regular hexagon is cyclic, so a counterexample to that instance refutes the 1994 conjecture.

# An explicit counterexample

Write $X=(x,y,z)$, $w=x+iy$, and put $$P(X)=z^2+\tfrac1{10}\operatorname{Re}(w^4)+z\operatorname{Im}(w^2).$$ Here and below $B$ is the closed Euclidean unit ball.



**Theorem 1**. *The convex body $$K=\{X\in 2B:\|X\|^2+10^{-6}P(X)\le1\}$$ has smooth positively curved boundary, contains $0$ in its interior, and has no inscribed regular hexagon in any plane through $0$.*



On $2B$, direct bounds give $|P|\le14$, $\|\nabla P\|\le25$, and $\|\nabla^2P\|\le20$. For the Hessian, the $z^2$ term has norm $2$, the planar quartic entries have absolute value at most $(12/10)|w|^2$ (row sums at most $9.6$), and the cubic $2xyz$ has Hessian row sums at most $8$ in absolute values. For the gradient, the three group bounds are $4$, $(4/10)|w|^3$, and $4\sqrt3$, respectively. Thus the defining function is strictly convex, with positive definite Hessian. It is $<1$ on $\tfrac12 B$ and $>1$ on $\partial(2B)$. Its unique critical point on $2B$ is $0$, so $K$ has a regular analytic boundary, and positive definiteness gives positive curvature there.

Let $\varepsilon=10^{-6}$. Suppose $X_j=c+r e_j$ are the six vertices of an inscribed hexagon in a plane through $0$, where $c$ is its center, $r>0$, and $e_j$ are its six equally spaced unit directions. Then $r\ge1/2$. Otherwise, any outward unit support normal $n$ at any vertex satisfies $$n\cdot c=h_K(n)-r n\cdot e_j\ge\tfrac12-r>0.$$ Thus $c\ne0$, and the planar projection of $n$ is nonzero and supports the hexagon at vertex $j$. Choose $e_j$ within $\pi/6$ of $-c/\|c\|$. Every planar supporting normal at that vertex is within $\pi/6$ of $e_j$, hence within $\pi/3$ of $-c/\|c\|$. This contradicts $n\cdot c>0$.

Comparing the boundary equations at opposite vertices now yields $4r|c\cdot e_j|\le28\varepsilon$ and hence $\|c\|\le28\varepsilon$ (some $e_j$ has angle at most $\pi/6$ with $c$). Their average yields $|r^2-1|\le14\varepsilon+\|c\|^2\le15\varepsilon$. Thus $\|X_j-e_j\|\le43\varepsilon$, whence $$\label{err}
 |P(X_j)-P(e_j)|\le1075\varepsilon .$$

For six samples define $V_k(g)=\tfrac16\sum_{j=0}^5 g_j e^{-ik\pi j/3}$. The squared norms $\|c+r e_j\|^2$ have only constant and first harmonics. The boundary equations imply that the samples $P(X_j)$ have both $V_2$ and $V_3$ zero. By <a href="#err" data-reference-type="eqref" data-reference="err">[err]</a>, the corresponding two coefficients of $P(e_j)$ have modulus at most $1075\varepsilon$.

# The spherical Fourier obstruction

Orient the plane normal as $(t\cos\phi,t\sin\phi,h)$, with $h\ge0$ and $t^2+h^2=1$. Choose its in-plane orthonormal basis $$(h\cos\phi,h\sin\phi,-t),\qquad(-\sin\phi,\cos\phi,0).$$ Write $a=(1+h)/2$, $b=(h-1)/2$. At angle $\psi$ in this basis, $$z=-t\cos\psi,\qquad
 w=e^{i\phi}(a e^{i\psi}+b e^{-i\psi}).$$ The angles sampled are $\psi=\theta+j\pi/3$. The continuous Fourier coefficients of $\operatorname{Re}(w^4)$ at frequencies 2 and 4 are $$A_2=2(a^3b e^{4i\phi}+ab^3 e^{-4i\phi}),\qquad
 A_4=\tfrac12(a^4 e^{4i\phi}+b^4 e^{-4i\phi}).$$ In six equally spaced samples, frequencies $2$ and $-4$ contribute to $V_2$. With $\delta=1/10$ this gives $$V_2=(t^2/4+\delta A_2)e^{2i\theta}
       +\delta\overline{A_4}e^{-4i\theta}.$$ Here $|A_2|\le t^2/2$ and $|A_4|\le1/2$, using $a+|b|=1$ and $a|b|=t^2/4$. The even terms give no third mode. The continuous positive third coefficient of the cubic $z\operatorname{Im}(w^2)$ is $it(a^2 e^{2i\phi}-b^2 e^{-2i\phi})/4$. Frequencies $3$ and $-3$ both contribute to the sampled coefficient. For $D=3\theta+2\phi$, we obtain $$|V_3|=\tfrac t2\big|a^2\sin D-b^2\sin(3\theta-2\phi)\big|.$$

For every plane and phase, $\max(|V_2|,|V_3|)\ge5/1024$. Indeed:

- If $t^2\ge1/3$, the triangle inequality gives $|V_2|\ge t^2/5-1/20\ge1/60$.

- Otherwise $a\ge3/4$, $|b|\le1/4$, so $\delta(a^4-b^4)/2\ge1/64$. If $t\le1/8$, then $|V_2|\ge1/64-(1/64)(1/4+\delta/2)=7/640$.

- If $t>1/8$ and $|\sin D|\ge1/4$, then $|V_3|\ge(1/16)(9/64-1/16)=5/1024$.

- In the last case $Z=e^{2iD}$ has $\operatorname{Re}Z\ge7/8$. Multiply $V_2$ by $e^{i(4\theta+4\phi)}$ to get $$Z(t^2/4+\delta A_2)+\tfrac{\delta}{2}(a^4+b^4e^{8i\phi}).$$ The real part is at least $t^2((7/8)/4-\delta/2)+\delta(a^4-b^4)/2\ge1/64$.

Since $1075\varepsilon<5/1024$, the two sample coefficients cannot both be as small as <a href="#err" data-reference-type="eqref" data-reference="err">[err]</a> requires. This proves the theorem.

# Related Work

The odd-prime theorem, including the regular pentagon (Karasev 2011), is unaffected. Makeev (Makeev 2000) proves existence of an *affine*-regular hexagon centered at the prescribed point; an affine image need not be regular. His 2016 paper (Makeev 2016) proves the regular-hexagon assertion for special cylinders and separately asks the octagon question for centrally symmetric bodies. Karasev (Karasev 2016) refutes a different Knaster-type conjecture on functions on the sphere. We found no exact earlier refutation of the 1994 Remark in targeted searches through December 2026. We do not address the octagon or unrestricted-plane hexagon questions.

# AI Usage

OpenAI Dot identified the two formulations, devised the polynomial perturbation and derived the exact Fourier obstruction. No numerical experiment was used.

# AI Reviewers

An independent OpenAI review checked the source and scope, support radius, perturbation estimates, Fourier aliases and all rational bounds.



9 V. V. Makeev, *Inscribed and circumscribed polyhedra of a convex body*, Mat. Zametki 55 (1994), 128–130; Math. Notes 55, 423–425, [doi:10.1007/BF02112484](https://doi.org/10.1007/BF02112484). V. V. Makeev, *On approximation of the plane sections of convex bodies*, Zap. Nauchn. Sem. POMI 246 (1997), 174–183; J. Math. Sci. 100 (2000), 2297–2302, [doi:10.1007/s10958-000-0013-5](https://doi.org/10.1007/s10958-000-0013-5). V. V. Makeev, *Planar sections of three-dimensional cylinders*, Vestnik St. Petersburg Univ. Math. 49 (2016), 359–360, [doi:10.3103/S1063454116040099](https://link.springer.com/article/10.3103/S1063454116040099). R. N. Karasev, *Solution of the pentagon inscription problem* (in Russian), Mat. Prosveshchenie ser. 3, 15 (2011), 206–211. R. N. Karasev, *A note on Makeev’s conjectures*, [arXiv:1002.4070](https://arxiv.org/abs/1002.4070), 2010; J. Math. Sci. 212 (2016), 521–526.







Karasev, Roman N. 2011. “Solution of the Pentagon Inscription Problem.” *Matematicheskoe Prosveshchenie* 15: 206–11. <https://old.mccme.ru/free-books/matpros/articles/%D0%9C%D0%9F-15/mp-15-pages-16.pdf>.





———. 2016. “A Note on Makeev’s Conjectures.” *Journal of Mathematical Sciences* 212: 521–26. <https://doi.org/10.1007/s10958-016-2679-3>.





Makeev, Vladimir V. 1994. “Inscribed and Circumscribed Polyhedra of a Convex Body.” *Mathematical Notes* 55: 423–25. <https://doi.org/10.1007/BF02112484>.





———. 2000. “On Approximation of the Plane Sections of Convex Bodies.” *Journal of Mathematical Sciences* 100: 2297–2302. <https://doi.org/10.1007/s10958-000-0013-5>.





———. 2016. “Planar Sections of Three-Dimensional Cylinders.” *Vestnik St. Petersburg University, Mathematics* 49: 359–60. <https://doi.org/10.3103/S1063454116040099>.




