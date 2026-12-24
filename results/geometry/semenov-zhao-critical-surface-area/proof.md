# The conjecture

Let $C$ be a closed pointed convex cone with nonempty interior in $\mathbb R^n$. Write $\Omega$ for the interior on the sphere of its negative polar and $$\omega_\alpha=\{v\in\Omega:\operatorname{dist}_{S}(v,\partial\Omega)>\alpha\}.$$ A closed convex set $K\subset C$ is $C$-asymptotic if its recession cone is $C$ and the distance of boundary points to $\partial C$ tends to zero at infinity. Write $S_K$ for its surface-area measure, obtained by pushing forward boundary area by the exterior unit normal. Semenov and Zhao [@sz Conjecture 5.3] ask whether every such $K$ satisfies $$J_{n-1}(S_K):=\int_0^{\pi/2} S_K(\omega_\alpha)^{1/(n-1)}\,d\alpha<\infty.$$ The question first appeared in September 2024, and was repeated in the Oberwolfach report [@owr]. Their Theorem 1.2 establishes the two-dimensional result, Corollary 5.2 gives integrability at powers $1/(n-1+\varepsilon)$ for every $\varepsilon>0$, and Proposition 5.8 gives divergence at powers larger than $1/(n-1)$ in dimension three. Proposition 5.7 concerns failure of sufficiency and does not decide the necessary condition above. We disprove precisely the endpoint necessary condition, not the entire higher-dimensional Minkowski characterization.

# A smooth counterexample

Set $d=n-1\ge2$, write coordinates $(s,y)\in\mathbb R\times\mathbb R^d$, and take $C=\{s\le-|y|\}$. Then $\Omega$ is the spherical cap of radius $\pi/4$ centred at $(1,0)$.

For integers $j\ge5$, let $I_j$ be the closed middle half of $[1/(j+1),1/j]$. Define $$U_j=\{(t,\sqrt{1-t^2}w):t\in I_j,\ 
 w\in S^{d-2},\ w\cdot e\ge9/10\},$$ where $e$ is a fixed unit vector (for $d=2$, take $w=e$). The spherical measure of $U_j$ is at least $c_d j^{-2}$: the coordinate density is proportional to $(1-t^2)^{(d-3)/2}$ and bounded above and below in the stated range. The bands are pairwise separated, with $$\eta_j=\operatorname{dist}(I_j,\bigcup_{i\ne j}I_i)>0.$$ Any two vectors in their union have positive dot product, since their transverse unit vectors have dot product at least $2(9/10)^2-1$.

Put $h_j=1/\log(j+1)$. Choose positive $\varepsilon_j$ recursively with $$\varepsilon_j<\min\{\varepsilon_{j-1}/4,h_j^2/4096,h_j\eta_j^2/256\},$$ omitting the first term for $j=5$. Choose a finite Euclidean $\sqrt{\varepsilon_j}$-net $B_j\subset U_j$. With $x_{j,b}=(1-\varepsilon_j)b$, define $$F(y)=\max\big\{|y|,\sup_{j,b\in B_j}(h_j+x_{j,b}\cdot y)\big\}.$$ It is convex and $1$-Lipschitz, with $0\le F(y)-|y|\le1$. In fact each plane contributes at most $h_j-\varepsilon_j|y|$ above $|y|$. Given $\delta>0$, finitely many stages have $h_j>\delta$, and these cease contributing for large $|y|$. Consequently $F(y)-|y|\to0$ uniformly as $|y|\to\infty$.

#### Separated slope bands.

Consider the sectors $$A_j=\{rq:q\in U_j,\ h_j/(8\varepsilon_j)\le r\le h_j/(4\varepsilon_j)\}.$$ At $y=rq\in A_j$, choose a closest $b\in B_j$. Then $q\cdot b\ge1-\varepsilon_j/2$. The plane $L(y)=h_j+x_{j,b}\cdot y$ satisfies $$L(y)-|y|\ge h_j-\tfrac32r\varepsilon_j\ge5h_j/8.$$ For $i\ne j$ and $b'\in B_i$, $q\cdot b'\le1-\eta_j^2/2$ and $q\cdot b'>0$. Hence $$q\cdot(x_{j,b}-x_{i,b'})\ge\eta_j^2/2-3\varepsilon_j/2
 \ge\eta_j^2/4.$$ The gap relative to any other-stage plane is at least $h_j-1+r\eta_j^2/4\ge7$. Thus only stage $j$ can be active.

These gaps persist on the unit ball about $y$. Other-stage planes have relative Lipschitz constant at most two. For $|z|\le1$ and $r>2$, the norm remainder obeys $$0\le|y+z|-|y|-q\cdot z
 =\frac{|z|^2-(q\cdot z)^2}{|y+z|+r+q\cdot z}\le\frac1r.$$ Also $|x_{j,b}-q|\le\varepsilon_j+\sqrt{\varepsilon_j}$. Therefore the gap over the cone term is at least $$5h_j/8-\varepsilon_j-\sqrt{\varepsilon_j}-1/r>0$$ by the choice of $\varepsilon_j$. On this unit ball, $F$ is the maximum of finitely many affine functions whose slopes all have norm $1-\varepsilon_j$.

#### Smoothing.

Choose a nonnegative even smooth mollifier $\rho$ of integral one supported in the open unit ball, and set $G=F*\rho$. Jensen's inequality gives $G\ge F$. It is smooth, convex and $1$-Lipschitz. The preceding local slope estimate and the gradient convolution formula imply $$|\nabla G(y)|\le1-\varepsilon_j\quad(y\in A_j).$$ Moreover $G(y)-|y|\to0$ uniformly: the convolution of $F-|\cdot|$ tends uniformly to zero at infinity, and the convolution of the norm differs from the norm by $O(1/|y|)$ using the zero first moment and the norm remainder above.

Define $$F_*(y)=\tfrac12\big(G(y)+\sqrt{1+|y|^2}\big),\qquad
 K_* = \{(s,y):s\le-F_*(y)\}.$$ The radial summand has positive Hessian, with radial eigenvalue $(1+|y|^2)^{-3/2}$ and transverse eigenvalue $(1+|y|^2)^{-1/2}$. Thus $K_*$ has smooth strictly convex boundary with positive principal curvatures. Since $F_*$ is $1$-Lipschitz, $K_*+C\subset K_*$; the reverse inclusion for recession cones follows from $K_*\subset C$. As $F_*(y)-|y|\to0$, the graph approaches $\partial C$ in distance, so $K_*$ is $C$-asymptotic. The origin is outside $K_*$.

#### The divergent endpoint.

The outward unit normal of the graph at $y$ is $$v(y)=\frac{(1,\nabla F_*(y))}{\sqrt{1+|\nabla F_*(y)|^2}}.$$ At $y\in A_j$ we have $|\nabla F_*(y)|\le1-\varepsilon_j/2$, and hence the spherical distance to $\partial\Omega$ is at least $\varepsilon_j/4$, by $\arctan'(u)\ge1/2$ on $[0,1]$. Graph area dominates projected volume, and $$|A_j|\ge c'_d j^{-2}(h_j/\varepsilon_j)^d.$$ For every $\alpha\in(\varepsilon_j/8,\varepsilon_j/4)$ this entire patch contributes to $S_{K_*}(\omega_\alpha)$. The intervals of $\alpha$ are disjoint. Consequently $$J_d(S_{K_*})\ge c''_d\sum_{j\ge5}j^{-2/d}h_j
 =c''_d\sum_{j\ge5}\frac{j^{-2/d}}{\log(j+1)}=\infty.$$ This includes $d=2$, and completes the counterexample in all $n\ge3$.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot's research agent developed the separated-slope-band construction, smoothing argument and area estimate, and drafted the proof. The result is analytical; no computation or formal verification is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review verified the original endpoint statement, uniform asymptotic condition, protected smoothing neighborhoods and divergent tail estimate. The broader Minkowski problem remains separate.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
