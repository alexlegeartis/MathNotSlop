::: slopquestion
Do the extreme points of the uniform closed convex hull of associative bivariate copulas form a subset of the extreme points of the full class of copulas?
:::

# 1. An explicit three-radius copula {#an-explicit-three-radius-copula .unnumbered}

A bivariate copula $C$ is the joint distribution function of a measure $\mu_C$ on $[0,1]^2$ with both marginals uniform. Let $\mathcal A$ be the set of associative copulas, $K=\overline{\operatorname{conv}}\mathcal A$ its uniform closed convex hull, and $\mathcal D$ the full class of copulas. We show that $$\operatorname{ext}K\not\subseteq\operatorname{ext}\mathcal D.$$ Our example is even exposed in $K$ by a continuous linear functional on the ambient uniform-norm function space.

Take three radii $a=3/5$, $b=7/10$, and $1$. Write $$\psi(s)=\frac13\sum_{r\in\{a,b,1\}}(1-s/r)_+,\quad s\ge0,
 \qquad \phi=(\psi|_{[0,1]})^{-1}.$$ The continuous convex $\psi$ is strictly decreasing from one to zero on $[0,1]$ and vanishes beyond it; $\phi$ is a decreasing piecewise-linear homeomorphism of the unit interval. Define the Archimedean copula $$\tag{1}
 C_*(x,y)=\psi(\phi(x)+\phi(y)).$$ Indeed, draw $R$ uniformly from the three radii, and conditional on $R=r$ draw $T$ uniformly on $[0,r]$. The law $\mu$ of $(U,V)=(T,r-T)$ has joint survival $\psi(s+t)$ at $(s,t)$ and each marginal has survival $\psi$. Hence $(X,Y)=(\psi(U),\psi(V))$ has uniform marginals and CDF (1). Associativity follows since $\phi(\psi(w))=\min(w,1)$ and $\psi$ vanishes for $w\ge1$. The support of $\mu$ is precisely $$S=\{(u,v)\in[0,1]^2:u+v\in\{a,b,1\}\}.$$ The construction is a classical bivariate Williamson radial mixture [@mcneilneslehova]; the next steps address the extremality question.

# 2. Rigidity of associative copulas on the three lines {#rigidity-of-associative-copulas-on-the-three-lines .unnumbered}

For any copula $D$, push its measure forward by the fixed homeomorphism $(x,y)\mapsto(\phi(x),\phi(y))$, denoting the resulting law by $\mu'_D$. Its marginals have survival $\psi$, with strictly positive density on $(0,1)$, regardless of $D$. Suppose $D\in\mathcal A$ and $\mu'_D(S)=1$. We prove $D=C_*$.

#### No interior idempotent.

If $D(s,s)=s$ for some $s\in(0,1)$, then $\mathbb P(X\le s,Y>s)=0$. But when $u$ is sufficiently near one, $u>b$, the support $S$ forces $v=1-u$. Thus $x=\psi(u)$ is near zero and $y=\psi(1-u)$ near one. A positive-length interval of such $u$ has positive marginal mass, all with $x<s$ and $y>s$, a contradiction.

An associative copula is a continuous triangular norm; the absence of an interior idempotent is precisely its Archimedean case [@alsina; @chen]. Consequently $D$ has a continuous, strictly decreasing inverse additive generator $g$ on $[0,L_0]$, with $g(0)=1$, $g(L_0)=0$ (limit zero if $L_0=\infty$), extended by zero beyond its endpoint, so that $$D(x,y)=g(g^{-1}(x)+g^{-1}(y)).$$ For a bivariate Archimedean copula $g$ is convex. The classical radial representation [@mcneilneslehova] makes $(X,Y)$ equal in law to $(g(Z),g(W))$ where, conditional on positive radius $R'=r$, $Z$ is uniform on $[0,r]$ and $W=r-Z$. To see the representation directly, convexity, $g(0)=1$ and $g(\infty)=0$ imply $$g(t)=\int_{(0,\infty)}(r-t)_+\,g''(dr)
     =\mathbb E(1-t/R')_+.$$ Here $g''$ is the nonnegative distributional second derivative and $r g''(dr)$ is a probability law: the identity for $t>0$ follows by integrating the right derivative to infinity, and the normalization by monotone convergence at zero. Conditional uniform splitting of $R'$ produces joint survival $g(s+t)$ and yields the copula $D$ after taking $g$ of the two coordinates. If $L_0<\infty$ then $R'\le L_0$ almost surely, since otherwise the split would give an atom at $X=0$, contrary to the uniform marginal.

#### Finite radial support.

Set $h(u)=g^{-1}(\psi(u))$, increasing continuously from zero to $L_0$ (extended at one if infinite). Its inverse is $h^{-1}(z)=\phi(g(z))$. For almost every active radius $r$, the conditional curve $$z\longmapsto(h^{-1}(z),h^{-1}(r-z)),\quad 0\le z\le r$$ lies in $S$ almost everywhere, and hence everywhere by continuity and closedness. The sum of its coordinates is continuous and belongs to the finite set $\{a,b,1\}$, so it is constant, say $s$. At $z=0$, $h^{-1}(r)=s$. Thus possible $r$ are $h(a),h(b),h(1)$, the last possible only if $h(1)<\infty$. Since the marginal of $U$ has positive mass above $b$, the radius $h(1)$ must be finite and have strictly positive probability $\alpha_3$. The full curve corresponding to it lies on $u+v=1$ and gives $$\tag{2}
 h(u)+h(1-u)=h(1)\qquad(0\le u\le1).$$

Write $\alpha_i$ for the probabilities of $h(r_i)$, $(r_1,r_2,r_3)=(a,b,1)$, allowing $\alpha_1,\alpha_2$ to be zero. The known marginal survival of $U$ gives $$\tag{3}
 \psi(u)=\sum_{i=1}^3\alpha_i(1-h(u)/h(r_i))_+.$$ On each of $(0,a),(a,b),(b,1)$ the set of active terms on the right is fixed because $h$ is strictly increasing; the expression is affine in $h(u)$ with strictly negative slope because $\alpha_3>0$. The left side $\psi(u)$ is affine in $u$ on every such interval. Therefore $h$ is affine on each interval and continuous across their breakpoints. Possible slope changes occur only at $0.6,0.7$. Yet by reflection (2), a slope change at either would force one at $0.4$ or $0.3$, strictly inside the first affine interval. Equivalently, on a small neighborhood of either breakpoint the reflected argument remains in that interval, forcing $h$ to be affine across the breakpoint. Hence $h(u)=h(1)u$ globally. This gives $$g(z)=\psi(z/h(1)),\quad g^{-1}(x)=h(1)\phi(x)$$ with both inverse generators extended by zero beyond the proper cap. Substitution into the formula for $D$ shows $D=C_*$. This proves support rigidity without any assumed differentiability of a competing generator.

# 3. Exposed in the uniform closed convex hull {#exposed-in-the-uniform-closed-convex-hull .unnumbered}

The set $\mathcal A$ is compact: copulas are uniformly bounded and equi-Lipschitz in the sum norm, their defining inequalities are closed under uniform limits, and associativity passes to such limits by equicontinuity. Every element of $K$ is therefore a barycenter of a Borel probability measure on $\mathcal A$. Indeed the probability measures on the compact metric space $\mathcal A$ form a weakly compact space, discrete measures are dense, and their barycenters converge uniformly by common equicontinuity. The corresponding measure $\mu_C$ is the mixture of the component copula measures, as follows from their joint distribution functions, or by integrating continuous test functions; uniform convergence of copulas entails weak convergence of these measures.

Let $$Q(z)=(z-a)^2(z-b)^2(z-1)^2,\quad
 F(x,y)=Q(\phi(x)+\phi(y)),\quad \ell(C)=\int F\,d\mu_C.$$ Clearly $\ell(C)\ge0$ and $\ell(C_*)=0$. If $C\in K$ has $\ell(C)=0$, express it as a probability mixture of associative copulas. Nonnegativity forces almost every constituent to have cost zero and hence to be supported on $S$ after the fixed coordinate map. Section 2 says each such constituent equals $C_*$, so $C=C_*$. Thus $C_*$ uniquely minimizes the cost on $K$.

This cost even exposes in the usual ambient Banach-space sense. Since $\phi$ is piecewise linear and Lipschitz, the bounded mixed derivative of $F$ is $$F_{xy}(x,y)=Q''(\phi(x)+\phi(y))\phi'(x)\phi'(y)$$ almost everywhere, and integration twice yields $$F(x,y)=F(x,1)+F(1,y)-F(1,1)+\int_x^1\int_y^1 F_{st}(s,t)\,dt\,ds.$$ The first three terms have constant expectation for all copulas by uniform margins. Fubini gives $$\ell(C)=\mathrm{constant}+\int_0^1\int_0^1 C(s,t)F_{st}(s,t)\,dt\,ds.$$ The integral defines a bounded linear functional in the ambient uniform norm; its unique minimum is $C_*$. In particular $C_*\in\operatorname{ext}K$.

# 4. Not extreme among all copulas {#not-extreme-among-all-copulas .unnumbered}

Return to $\mu$, the generator-coordinate law on the three lines. Its density with respect to the first coordinate $du$ along each line of radius $r$ is $1/(3r)\ge1/3$. For $t\in I=(2/5,41/100)$ let $$\begin{array}{lll}
 x_0=t,&x_1=t+1/10,&x_2=t-3/10,\\
 y_0=3/5-t,&y_1=9/10-t,&y_2=1-t.
 \end{array}$$ All coordinates lie strictly between zero and one. The following six cells lie on the three support lines: $$\begin{array}{c|ccc}
 + &(x_0,y_0)&(x_1,y_1)&(x_2,y_2)\\
 - &(x_1,y_0)&(x_2,y_1)&(x_0,y_2).
 \end{array}$$ The positive sums are respectively $a,1,b$ and the negative sums $b,a,1$. Define a signed measure $\nu$ by integrating over $t\in I$ the sum of the three plus point masses minus the three minus point masses. Each row and column has equal signed mass for every $t$, so $\nu$ has zero marginals. On each line its plus and minus pieces have disjoint first-coordinate intervals (their shifts differ by $0.3,0.4,0.1$, each larger than $|I|$), so $\nu\ne0$. All its nonzero densities relative to $du$ are $+1$ or $-1$. Thus $$\mu_+=\mu+\nu/6,\qquad \mu_-=\mu-\nu/6$$ are nonnegative probability laws with the same marginals as $\mu$, and are distinct. Transforming them back by $(u,v)\mapsto(\psi(u),\psi(v))$ produces two distinct copulas $D_+,D_-$ with $C_*=(D_++D_-)/2$. Therefore $C_*\notin\operatorname{ext}\mathcal D$. Together with Section 3 this disproves the requested inclusion. $\square$

# 5. Scope and prior work {#scope-and-prior-work .unnumbered}

The question answered is the explicit second inclusion question of Durante's Problem 2.6, rather than a complete classification of all extreme points. Šeliga [@seliga] answered preceding Problem 2.5 and proved that every extreme point of $K$ is associative; Trutschnig and Úbeda-Flores [@trutschnigubeda] report this and reformulate the second question of Problem 2.6. Chen [@chen], Corollary 7.2, rules out nontrivial combinations of two distinct associative copulas being associative, but that does not settle decomposition into arbitrary members of the closed convex hull. Our rigidity argument rules out arbitrary mixtures with this support, and our signed perturbation proves nonextremality in the full class. The three-line example uses familiar radial and zero-marginal cycle constructions; the new mechanism is their combination via generator rigidity.

The exact original question and the October 2026 primary reformulation were checked. Targeted modern literature and public solution indices were screened and no matching prior resolution recovered. Šeliga's full text could not be opened from its DOI, but the stated scope is corroborated by the direct 2026 Trutschnig--Úbeda-Flores article. No exhaustive historical priority is asserted.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot. An AI research agent developed the independent three-line support-rigidity mechanism and alternating six-cycle decomposition, and checked the original and modern problem statements. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot mathematical reviewer checked the no-idempotent/Archimedean reduction, active radial curves and maximal radius reflection, piecewise affine marginal rigidity, compact barycentric representation and ambient exposing functional, and exact signed-cycle marginal cancellation. No human or Lean verification claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
