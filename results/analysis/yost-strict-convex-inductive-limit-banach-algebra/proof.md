::: slopquestion
Is the completed binary inductive limit of the strictly convex finite-dimensional algebras strictly convex? Is the rms-plus-diameter norm submultiplicative on continuous functions or finite coordinate algebras?
:::

# The inductive limit

Let $E_0=E$ be strictly convex. Define $E_{n+1}=E_n^2$ with $$N_{n+1}(x_0,x_1)=\sqrt{(N_n(x_0)^2+N_n(x_1)^2)/2}+N_n(x_0-x_1).$$ Use diagonal isometric inclusions and let $X$ be the completed union. In the source $E=\mathbb C$ (coordinatewise multiplication), and the algebra estimates on finite levels are known [@y84; @y21].

::: theorem
**Theorem 1**. *The completion $X$ is strictly convex for every strictly convex initial Banach space $E$.*
:::

Each level is strictly convex: equality in the triangle inequality forces equality in the rms term and in the two child norms, making the two child-norm vectors positively proportional and the child pairs proportional by strict convexity. Their ratios agree, so the parent vectors are positively proportional. The norm dominates the maximum child norm by the reverse triangle inequality, and is bounded above by three times this maximum. The useful gap is $G_n(x,y)=(N_n(x)+N_n(y))^2-N_n(x+y)^2$. For children put $a_i=N_n(x_i)$, $b_i=N_n(y_i)$, $c_i=N_n(x_i+y_i)$, and $s_i=a_i+b_i$. Write $R(v)=\sqrt{(v_0^2+v_1^2)/2}$ and $D=N_n(x_0-x_1)+N_n(y_0-y_1)$. Minkowski gives $$G_{n+1}(x,y)\ge (R(s)+D)^2-(R(c)+D)^2
\ge\tfrac12\bigl(G_n(x_0,y_0)+G_n(x_1,y_1)\bigr).$$ Here $R(s)\ge R(c)$ and the difference term for $x+y$ is at most $D$. Represent level $n$ by $E$-valued cylinder functions on $\Omega=\{0,1\}^{\mathbb N}$, splitting at the last coordinate. The maximum-child estimate extends the inclusion continuously into $C(\Omega;E)$ in the uniform norm. This map is injective: the restriction $P_m$ that fixes all coordinates beyond $m$ to zero is a contraction from each finite level to $E_m$, hence extends to $X$. Since it is the identity on $E_m$, $P_mx\to x$ in $X$ by density. If the uniform representation vanishes, all these finite restrictions vanish, and hence $x=0$. Let $f,g\in X$ and for any tail $\omega=(\omega_{m+1},\ldots)$ write $f_\omega,g_\omega\in E_m$ for their slices on the first $m$ binary coordinates. They are continuous in $\omega$ in the $E_m$ norm, equivalent to the finite maximum norm. Approximate $f,g$ in $X$ by cylinder functions of increasing levels. Iterating the gap inequality gives the average of all squared gaps of level-$m$ slices. The approximations converge uniformly on $\Omega$, hence uniformly on all level-$m$ slices, so passage to the limit yields $$G_X(f,g)\ge\int_{\Omega_{\rm tail}}G_m(f_\omega,g_\omega)\,d\beta(\omega)$$ for fair Bernoulli product measure $\beta$. If $G_X=0$, the nonnegative continuous integrand is zero for every tail (full support). For nonzero $f,g$ choose $p$ with $f(p)\ne0$ and $q$ sharing a tail with $p$ with $g(q)\ne0$, possible since this tail-equivalence class is dense. At a level containing all differing coordinates, both slices are nonzero and strict convexity forces them to be positively proportional. In particular $g(p)=\lambda f(p)$ for $\lambda>0$. Every other point sharing a tail with $p$ lies in one such slice, and the ratio is determined by the value at $p$. Continuity gives $g=\lambda f$ globally; injectivity gives equality in $X$. This proves the theorem. The known finite algebra norms extend pointwise multiplication and the unit to completion. When $E=\mathbb C$, evaluations are characters separating all elements by injectivity; thus this gives an infinite-dimensional strictly convex semisimple algebra.

# Two submultiplicativity conjectures

For $f=(2,1,\ldots,1)\in\mathbb C^n$ put $p=1/n$ and $N=\|\cdot\|_2+\operatorname{diam}$. Then $$N(f)=\sqrt{1+3p}+1,\qquad N(f^2)=\sqrt{1+15p}+3.$$ Writing $x=\sqrt{1+3p}$, the desired strict $N(f^2)>N(f)^2$ is equivalent to $\sqrt{5x^2-4}>x^2+2x-2$. The positive-side squared difference factors as $-(x-1)(x^3+5x^2-8)>0$ for $n\ge10$: $x^2\le13/10$ and $x<15/13$ give $x^3+5x^2<8$. This refutes Problem 2. For Problem 1 take $f=2$ on $[0,1/16]$, decrease linearly to 1 over the next $1/128$, then take $f=1$. Exact integration yields $\int f^2=115/96$, $\int f^4=633/320$, and diameters 1 and 3. Thus $$N(f)^2<1+6/5+2(137/125)=4.392<4.4<N(f^2).$$

# A repaired norm

For continuous functions or finite vectors with uniform probability measure let $a=\|f\|_2$, $b=\|g\|_2$, $D=\operatorname{diam}f$, $E=\operatorname{diam}g$. If $m\le|f|\le M$ and $M-m\le D$, expanding $(M^2-|f|^2)(|f|^2-m^2)\ge0$ gives $\operatorname{Var}(|f|^2)\le(M^2+m^2)a^2-M^2m^2-a^4\le a^2D^2$ by AM--GM. Cauchy--Schwarz then gives $\|fg\|_2\le ab+DE/2$. For any two points set $s=|f(x)-f(y)|/D$, $t=|g(x)-g(y)|/E$ (constant cases immediate). By the parallelogram identity using a point where $|f|\le a$, $|(f(x)+f(y))/2|\le a+D\sqrt{1-s^2/4}$, and analogously for $g$. Decomposing the product difference into average times difference gives $$\operatorname{diam}(fg)\le aE+bD+\sqrt3DE,$$ since $t\sqrt{1-s^2/4}+s\sqrt{1-t^2/4}=2\sin(\arcsin(s/2)+\arcsin(t/2))\le\sqrt3$. Therefore for $\lambda\ge(\sqrt3+\sqrt5)/2$, in particular $\lambda=2$, $$\|fg\|_2+\lambda\operatorname{diam}(fg)\le(a+\lambda D)(b+\lambda E).$$ This norm is strictly convex by equality in the rms triangle inequality and equivalent to the uniform norm. The optimal coefficient is not claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the squared-gap propagation, completed-space injectivity, and explicit counterexamples and norm repair. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked finite and infinite strictness, tail projection and integral argument, exact witness comparisons and repaired product bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
