## The question

For planar convex bodies $K,L$, the joint covariogram is $g_{K,L}(x)=|K\cap(L+x)|$. The trivial ambiguities are simultaneous translation and reflected interchange followed by translation. Bianchi (Bianchi 2005, Problem 3) asks:

> *"Solve the joint covariogram problem in the class $C^2_+$ of convex plane bodies. Are there negative examples in this class?"* *[Original question, 2005, p. 253](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/148/127/543#page=7)*

Here $C^2_+$ means $C^2$ boundary with everywhere positive curvature.

::: theorem
**Theorem 1**. *If $A,B,C,D$ are planar convex bodies of class $C^2_+$ and $\mathbf1_A*\mathbf1_B=\mathbf1_C*\mathbf1_D$, then $(C,D)=(A+a,B-a)$ or $(C,D)=(B+a,A-a)$ for some $a$. Taking $B=-L$ gives the affirmative uniqueness answer to Problem 3.*
:::

## Leading stationary phase at two derivatives

For a body $X$ let $h_X(u)=\max_X x\cdot u$, $w_X(u)=h_X(u)+h_X(-u)$, and $r_X(u)>0$ be the radius of curvature at the support point of normal $u$. Write $F_X(\zeta)=\int_X e^{i\zeta\cdot x}\,dx$ with the complex bilinear dot product; this is entire. For $z=t+iy$ with $t\to+\infty$ and $|y|\le Y$ fixed, uniformly in $u\in S^1$, $$\begin{aligned}
 F_X(zu)=\sqrt{2\pi}\,t^{-3/2}\big[&
 \sqrt{r_X(u)}e^{izh_X(u)-3\pi i/4}\notag\\
 &+\sqrt{r_X(-u)}e^{-izh_X(-u)+3\pi i/4}+o(1)\big].
 \label{eq:phase}
\end{aligned}$$ To justify the uniformity at $C^2$, parameterize the boundary by arclength $s$. The divergence theorem gives $$F_X(zu)=(iz)^{-1}\int_{\partial X}
            (u\cdot n(s))e^{it\phi(s)}e^{-y\phi(s)}\,ds,
 \qquad \phi(s)=u\cdot x(s).$$ The two critical points have normal $\pm u$, phase $h_X(u),-h_X(-u)$, second derivative $-\kappa_+,+\kappa_-$, and normal factor $+1,-1$. Compactness, positive continuous curvature, and the continuous Gauss-map inverse give uniformly separated critical points and fixed-size arclength neighborhoods with $|\phi''|\ge c>0$ and fixed sign. Smooth translated cutoffs separate them. Outside, $|\phi'|$ is uniformly bounded below and one integration by parts yields $O(t^{-1})$ in the boundary integral, since the amplitude is $C^1$. Near each critical point shift to zero. For $|s|\le M/\sqrt t$ rescale $s=x/\sqrt t$; the common modulus of continuity of $\phi''$ gives uniform convergence to the quadratic phase on $|x|\le M$. On the tails $M/\sqrt t\le |s|\le\delta$, integrate by parts using $|\phi'(s)|\ge c|s|$. The bound is $$O\left(\frac1{M\sqrt t}+
 \frac1t\int_{M/\sqrt t}^{\delta}(s^{-1}+s^{-2})\,ds\right)
 =O((M\sqrt t)^{-1}+t^{-1}\log t).$$ Thus after rescaling and then $M\to\infty$, the Gaussian Fresnel integral gives the leading coefficient uniformly in $u,y$. Multiplying by $(iz)^{-1}=(it)^{-1}(1+O(t^{-1}))$ yields [\[eq:phase\]](#eq:phase){reference-type="eqref" reference="eq:phase"}. No derivative of curvature is used.

## Near-real zero branches

For $X$ put $a=\sqrt{r_X(u)},b=\sqrt{r_X(-u)},w=w_X(u)$. The leading bracket in [\[eq:phase\]](#eq:phase){reference-type="eqref" reference="eq:phase"} factors as $e^{-izh_X(-u)-3\pi i/4}(a e^{izw}-ib)$, with zeros $$z^0_{j,X}(u)=\frac{2\pi j+\pi/2}{w_X(u)}
     +\frac{i}{2w_X(u)}\log\frac{r_X(u)}{r_X(-u)} .$$ Their real spacing is uniformly positive and imaginary parts uniformly bounded. Choose a strip $|\operatorname{Im}z|\le Y$ with margin two beyond all such imaginary parts for the four bodies, and disjoint small fixed-radius disks about the centers. On each boundary of a disk of radius $\delta>0$ sufficiently small, the bracket has a positive uniform lower bound: the factor $a e^{izw}-ib=ib(e^{i(z-z^0)w}-1)$ and $w$ ranges in a compact positive interval. Apply Rouché with analytic comparison $\sqrt{2\pi}z^{-3/2}$ times the bracket (the change from $t^{-3/2}$ costs $o(1)$ in the strip). For all large $j$ there is exactly one simple zero $$z_{j,X}(u)=z^0_{j,X}(u)+o(1)$$ uniformly in $u$, by applying the same argument to any smaller fixed radius. There are no other zeros for sufficiently large real part in the strip: off the disks, reduce the real part of $w(z-z^0)$ to $[-\pi,\pi]$ using the nearest center; on the resulting bounded set separated from zero the bracket is bounded away from zero. The maps $z_{j,X}(u)$ are globally real-analytic in the angular variable: the transform evaluated on $z(\cos\theta,\sin\theta)$ is jointly analytic, roots are simple, and their isolated labels are locally constant by continuity of the centers. Local implicit functions therefore patch around the circle.

## Width and global branch matching

Convolution equality gives $F_AF_B=F_CF_D$. The support of the convolution is the Minkowski sum, so the sums of support functions coincide. For fixed $u$ write $H=h_A+h_B=h_C+h_D$. For real $t$, inserting [\[eq:phase\]](#eq:phase){reference-type="eqref" reference="eq:phase"} and multiplying by $t^3/(2\pi)$ gives exponential polynomials up to $o(1)$. The endpoint frequencies are $H$ and $H-w_A-w_B$, and coincide on both sides. The middle frequencies are $H-w_A,H-w_B$, with strictly positive coefficients $b_Aa_B,a_Ab_B$. If they coincide their coefficients add. Every coefficient of the difference must vanish by multiplication by the corresponding conjugate exponential and Cesàro integration. Hence $$\{w_A(u),w_B(u)\}=\{w_C(u),w_D(u)\}.$$ If $w_A\ne w_B$ somewhere, relabel both pairs so at some $u_0$, $w_A=w_C>w_B=w_D$. The number of zeros in the strip at $u_0$ with large real part at most $T$ is $w_X(u_0)T/(2\pi)+O(1)$, by the root asymptotics and exclusion. Infinitely many $A$ roots at $u_0$ are not $D$ roots, so are $C$ roots. For each such $j$ the analytic functions $F_C(z_{j,A}(u)u)$ and $F_D(z_{j,A}(u)u)$ have identically zero product. On the connected circle one factor vanishes identically; since the second is nonzero at $u_0$, it must be the first. If $w_A=w_B$ everywhere, all four widths coincide; the same analytic product argument and pigeonhole principle give infinitely many whole $A$ branches of one comparator, which we call $C$. In either case $w_A(u_0)=w_C(u_0)$ and infinitely many $j$ have $z_{j,A}(u)=z_{k_j,C}(u)$ for every $u$. Here the index $k_j$ is locally constant, hence global, by isolation and continuity of the roots. At $u_0$, the real-part asymptotics imply $k_j-j=o(1)$, so $k_j=j$ for large selected $j$. Comparing real parts divided by $j$ and then imaginary parts at arbitrary $u$ gives $$w_A(u)=w_C(u),\qquad
 \frac{r_A(u)}{r_A(-u)}=\frac{r_C(u)}{r_C(-u)}.$$

## Planar curvature and conclusion

The support function in normal angle is $C^2$ and satisfies $h_X''+h_X=r_X$, by differentiating $h_X=x(u)\cdot u$ using the $C^1$ Gauss-map inverse. Thus $w_X''+w_X=r_X(u)+r_X(-u)$. Equality of positive ordered ratios and sums gives $r_A=r_C$. Hence $(h_C-h_A)''+
(h_C-h_A)=0$, which means $C=A+a$ for some vector $a$. Cancel $F_A$ near zero in the transform identity and extend analytically to get $F_D=e^{-i\zeta\cdot a}F_B$. Fourier uniqueness gives $D=B-a$ first almost everywhere and then exactly, since convex bodies are closures of their interiors. Undo relabeling to obtain the theorem.

## Related Work

Bianchi's own Theorem 6.3 (Bianchi 2016) proves precisely this pair uniqueness for $C^8_+$, using analytic branches of Fourier zeros. His 2023 survey (Bianchi 2023, Theorem 3.31) explicitly states that regularity despite introductory shorthand. We adapt the established method: only the leading stationary phase on bounded strips and the elementary frequency comparison are needed. The 2009 polygonal exception classification concerns a different class. Recent work of Chen (Chen 2026) addresses ordinary covariograms and individual Fourier zero sets, not this cross-covariogram product decomposition. Later searches found no exact matching $C^2_+$ pair theorem. No new general phase-retrieval method or absolute priority is claimed.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including uniform C² stationary phase, simple analytic radial zeros, middle-frequency positivity, global branch matching and curvature reconstruction. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bianchi05 .csl-entry}
Bianchi, Gabriele. 2005. "[Some open problems regarding the determination of a set from its covariogram]{.nocase}." *Le Matematiche* 60: 247--57.
:::

::: {#ref-bianchi16 .csl-entry}
---------. 2016. "[The covariogram and Fourier--Laplace transform in complex n-space]{.nocase}." *Proceedings of the London Mathematical Society* 113: 1--23. <https://doi.org/10.1112/plms/pdw020>.
:::

::: {#ref-survey .csl-entry}
---------. 2023. "[The covariogram problem]{.nocase}." In *Harmonic Analysis and Convexity*, 9:37--82. Advances in Analysis and Geometry. <https://doi.org/10.1515/9783110775389-002>.
:::

::: {#ref-chen .csl-entry}
Chen, Sihan. 2026. "[Solutions to Bianchi's covariogram problem and Kobayashi's Fourier zero-set problem for C2+ convex bodies]{.nocase}." Hexagon preprint. <https://hexagonmath.org/pdf/2611.00679v2>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
