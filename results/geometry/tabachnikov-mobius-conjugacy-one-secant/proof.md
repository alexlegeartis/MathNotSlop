# The questions

For a smooth strictly convex oval $\gamma$ and a center $P$ off $\gamma$, write $I_P$ for the involution that takes a point of $\gamma$ to the other intersection with its line through $P$, fixing it when that line is tangent. Write $F_{P,Q}=I_PI_Q$. Tabachnikov’s Conjecture 2 assumes that $F_{P,Q}$ is $C^\infty$-conjugate to a real Möbius map for all pairs of exterior centers whose joining line crosses $\gamma$, and all pairs of interior centers. The conclusion is that $\gamma$ is an ellipse. He also asks whether the centers may be “confined to one line that intersects the curve $\gamma$.” (Tabachnikov 2022, Conjecture 2 and the paragraph immediately following, preprint pp. 6–7). See also his Problem 2, Question 2 in the workshop collection (Bialy et al. 2022, 419).



**Theorem 1**. *Fix a secant of a smooth strictly convex planar oval. If all compositions from pairs of centers on either one exterior ray, or the open interior segment, are $C^1$-diffeomorphism conjugate to real Möbius transformations, the oval is an ellipse. In either case, it suffices to use two distinct fixed centers and, for each, a sequence of other centers from the same interval converging to the same boundary endpoint.*



Here $C^1$ conjugacy means a conjugating diffeomorphism with $C^1$ inverse. On an ellipse the involutions are projective in the conic parameter, so the asserted property does hold (Tabachnikov 2022, preprint pp. 5–6).

# Let one center approach the boundary

Change affine coordinates so that the secant meets the oval at $A=(0,0)$, $B=(1,0)$, with tangent $x=0$ at $A$. In the exterior case $A$ is the endpoint adjacent to the chosen ray. Strict convexity gives $x>0$ on $\gamma\setminus\{A\}$. Use $y$ as a local coordinate at both endpoints and write $x=\alpha(y)$ near $A$; then $\alpha(0)=\alpha'(0)=0$. Put $L(X)=X_2/X_1$ for $X\ne A$.

Fix a center $(p,0)$, with $p<0$ or $0<p<1$, and let $s\to0$ on the same side of zero as $p$ along one of the assumed sequences. Abbreviate the corresponding involutions by $I_p,I_s$. For fixed $X\ne A$, the $y$-coordinate $v$ of $I_s(X)$ near $A$ solves $$v(X_1-s)=X_2\bigl(\alpha(v)-s\bigr).$$ The derivative in $v$ at $v=s=0$ is $X_1>0$. The implicit function theorem gives $v=-sL(X)+O(s^2)$. The branch is the other intersection, since it remains distinct from $X$. This expansion is uniform with two derivatives in $X$ on a fixed chart about $B$. Differentiating the secant slope for $I_p$ at $A$ gives its $y$-coordinate derivative $k=(p-1)/p$ from $A$ to $B$.

Writing $F_s=I_pI_s$, we obtain $$\begin{aligned}
 y(F_s(X))&=-skL(X)+O(s^2) &&(X\ne A),\\
 y(F_s^{-1}(X))&=-sL(I_p(X))+O(s^2) &&(X\ne B).
\end{aligned}$$ The first expansion is in the chart at $B$, with uniform $C^2$ error when $X$ is near $B$; the second is in the chart at $A$, with the same uniformity when $X$ is near $A$. In the second case $I_p$ is smooth near $A$, maps $A$ to $B$, and $dL/dy=1$ at $B$. The two attracting germs therefore have derivative $-sk+O(s^2)>0$ at their fixed points. The relevant maps are $F_s$ at $B$ and $F_s^{-1}$ at $A$.

Postcompose each conjugacy by a projectivity so that $h_s(B)=0$ and $h_s(A)=\infty$. The Möbius map is then $r\mapsto
\lambda_s r$, with $0<\lambda_s<1$. Normalize $h_s$ at $B$ and $1/h_s$ at $A$ to have $y$-derivative $1$, obtaining coordinates $\Phi_{B,s},\Phi_{A,s}$. Each scales by $\lambda_s$ under its attracting map. Their product is constant on *both* open arcs together.

The normalized coordinates satisfy $\Phi_{*,s}(y)=y(1+O(|y|))$ near their respective endpoints, uniformly in $s$. Indeed, either germ $g_s$ satisfies $$g_s(y)=\lambda_s y(1+O(|y|)),\qquad
 |g_s(y)|\le |y|/2$$ on a fixed small interval. The uniform $C^2$ expansions give the first estimate since $\lambda_s$ is comparable to $|s|$. The product formula for $\lambda_s^{-j}g_s^j(y)$ has factors $1+O(|g_s^i(y)|)$, whose logarithms have absolute sum $O(|y|)$. Its limit is the normalized coordinate, by the scaling identity and derivative $1$ at the endpoint. Thus the estimate does not require a continuous choice of the conjugacies as $s\to0$.

For $X\ne A,B$, apply the endpoint estimates at $F_s(X)$ and $F_s^{-1}(X)$, then divide by $\lambda_s$. The two coordinates converge respectively to $L(X)$ and $L(I_p(X))/k$. Their product is constant for each $s$; comparing two fixed points before taking the limit yields $$L(X)L(I_p(X))=\text{a nonzero constant independent of }X.$$ This uses the smooth matching of the two endpoint coordinates. Topological conjugacy alone supplies no such matching, as noted by Tabachnikov (Tabachnikov 2022, Remark 2.1).

# Two centers force a quadratic

Parameterize $\gamma\setminus\{A,B\}$ by $t=x/y$, with $t\in\mathbb R\setminus\{0\}$: each corresponding line through $A$ has a unique other intersection. Put $u(t)=1/y$. The preceding product identity says that $I_p$ sends $t$ to $c_p/t$ for some nonzero $c_p$. Collinearity through $(p,0)$ gives $$u(t)-u(c_p/t)=\frac{t-c_p/t}{p}.$$ Indeed the chord slope condition is equality of $t-pu(t)$ at the two ends, also for a vertical chord.

At $A$, write $\alpha(y)=a y^2+O(y^3)$ with $a\ge0$, so $tu(t)\to a$ as $t\to0$. At $B$, writing $x=1+b y+O(y^2)$ gives $u(t)=t-b+O(1/t)$ as $t\to\pm\infty$. Divide the chord identity by $t$ and take $t\to+\infty$: $$c_p=\frac{a}{1-1/p}.$$ In particular $a>0$, even though positive curvature was not assumed. Subtract the function $t+a/t$ from $u(t)$. The remainder $G$ is invariant under $t\mapsto c_p/t$. For the two distinct centers these constants are distinct and have the same sign, so $G$ is invariant under a nontrivial positive dilation. Iterating that dilation or its inverse and using the same limit $-b$ at both ends gives $G(t)=-b$.

Consequently the oval lies on $$x^2+a y^2-bxy-x=0.$$ This conic is an ellipse: $t^2-bt+a=tu(t)=x/y^2>0$ for $t\ne0$, and the value at zero is $a>0$, so the quadratic part is positive definite. The oval is the entire ellipse, since its parameterization meets every nontangent line through $A$ in the other point of the conic, including $B$.

# Related work

The two-endpoint linearization obstruction is recorded by Tabachnikov (Tabachnikov 2022, Remark 2.1, crediting M. Lyubich). Here a center tending to an endpoint makes the two linear coordinates explicit in the limit. Goel’s proof of the parallel-chord rotation conjecture addresses a different question; its expanded version explicitly leaves the present interior and secant Möbius problem open (Goel 2026, final discussion).

# AI Usage

OpenAI Dot identified the boundary-center degeneration, derived the uniform limits of the two normalized conjugacies, and used the two reciprocal chord laws to obtain the conic. It drafted the proof and checked the original sources and recent literature.

# AI Reviewers

An independent OpenAI reviewer checked the implicit intersection expansions, uniform contracting products, the matching across both arcs, and the projective and affine steps that force the ellipse. The reviewer checked both original question formulations.

An additional independent AI reviewer checked the exact smooth conjugacy source and Goel’s latest open-problem distinction, the uniform Koenigs germ, both arcs, and the two-center reciprocal algebra.  
par  
bibliographystyleplain





Bialy, Misha, Corentin Fierobe, Alexey Glutsyuk, Mark Levi, Alexander Plakhov, and Serge Tabachnikov. 2022. “Open Problems on Billiards and Geometric Optics.” *Arnold Mathematical Journal* 8: 411–22. <https://doi.org/10.1007/s40598-022-00198-y>.





Goel, Dave. 2026. “Expanded Version of the Genin–Khesin–Tabachnikov (2007) Conjecture Is True.” <https://hexagonmath.org/pdf/2611.01480v3#page=24>.





Tabachnikov, Serge. 2022. “Remarks on Rigidity Properties of Conics.” *Regular and Chaotic Dynamics* 27 (1): 18–23. <https://doi.org/10.1134/S156035472201004X>.




