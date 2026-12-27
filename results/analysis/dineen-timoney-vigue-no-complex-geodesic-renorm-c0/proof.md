::: slopquestion
Must a complex geodesic exist between any two points in the open unit ball of an arbitrary complex Banach space?
:::

# The norm and the two points

Write $\mathbb D$ for the open unit disk with Poincaré distance $\rho(0,r)=\operatorname{atanh}r$, and $B_2$ for the Euclidean unit ball in $\mathbb C^2$. On $X=\mathbb C^2\oplus c_0$ put $$N(v,w)=\max\left\{\|v\|_2,\ \sup_{i\ge1}
 \left[(1-\varepsilon_i)\|v\|_2+\varepsilon_i|Lv+w_i|\right],
 \ \|w\|_\infty/3\right\},$$ where $\varepsilon_i=1/(i+1)$ and $Lv=v_1+(5/8)v_2$. Each term is an absolutely homogeneous seminorm, and the first and last terms ensure positive definiteness. The displayed norm is equivalent to the product norm, so $X$ is complete and complex-linearly isomorphic to $c_0$. Its open unit ball $D$ is bounded, balanced and convex, and projection $P(v,w)=v$ maps $D$ holomorphically to $B_2$.

Let $a=3/5$, $b=4/5$, $r=1/5$, and $$v(\zeta)=(a,b\zeta),\quad Lv(\zeta)=3/5+\zeta/2,\qquad
 x=(v(0),0),\quad y=(v(r),0).$$ The two points belong to $D$: their Euclidean norms and the absolute values of their $L$-coordinates are strictly less than one.

# Approximation and nonattainment

The Euclidean ball automorphism $$\Psi(z_1,z_2)=
 \left(\frac{a-z_1}{1-az_1},\frac{-bz_2}{1-az_1}\right)$$ sends $v(\zeta)$ to $(0,-\zeta)$. The identity $1-\|\Psi(z)\|_2^2=(1-a^2)(1-\|z\|_2^2)/|1-az_1|^2$ and direct substitution show it is an involutive ball automorphism. The scalar map $-\Psi_2\circ P$ takes $x$ to zero and $y$ to $r$. Moreover, any map $g:\mathbb D\to B_2$ with $g(0)=v(0)$ and $g(r)=v(r)$ must be $v$. Indeed, Schwarz equality applied to the second coordinate of $\Psi\circ g$ gives $-\zeta$ everywhere. Its first coordinate is bounded by $\sqrt{1-|\zeta|^2}$, so the maximum modulus principle on circles tending to the unit circle forces it to vanish. Invert $\Psi$.

Define the scalar disk $$H(\zeta)=\frac{3/5+(25/29)\zeta}{1+(3/5)(25/29)\zeta}.$$ It maps $\mathbb D$ into itself, and $H(0)=3/5$, $H(r)=7/10$. Thus $W=H-Lv$ vanishes at $0,r$ and satisfies $|W|\le21/10$. For $r<s<1$, put $A_s=\sqrt{a^2+b^2s^2}<1$. Choose $M_s$ so large that $(11/10)\varepsilon_i\le(1-A_s)/2$ for $i>M_s$. The finite-coordinate holomorphic lift $$F_s(\zeta)=(v(s\zeta),w(\zeta)),\qquad
 w_i(\zeta)=\begin{cases}W(s\zeta),&i\le M_s,\\0,&i>M_s\end{cases}$$ takes values in $D$. In fact the first norm term is bounded by $A_s$; for $i\le M_s$ the middle terms are bounded by $(1-\varepsilon_i)A_s+\varepsilon_i\le(1+A_s)/2$, and for $i>M_s$ by $A_s+(11/10)\varepsilon_i\le(1+A_s)/2$. The final term is bounded by $7/10$. All bounds are strictly below one.

Since $F_s(0)=x$ and $F_s(r/s)=y$, the preceding scalar map and these disks imply, with $C_D,K_D,\delta_D$ denoting the Carathéodory and Kobayashi distances and the Lempert function, $$\rho(0,r)\le C_D(x,y)\le K_D(x,y)
 \le\delta_D(x,y)\le\rho(0,r/s).$$ Letting $s\uparrow1$ proves equality with $\rho(0,r)$ throughout.

Suppose a complex geodesic joins $x$ and $y$. Normalize its endpoint parameters to $0,t$ with $t>0$ using a disk automorphism. By its Carathéodory isometry property and the proved distance equality, $t=r$. In fact there is no holomorphic disk $F:\mathbb D\to D$ with $F(0)=x,F(r)=y$. Such a disk must satisfy $P\circ F=v$ by the uniqueness above, so $F=(v,w)$ with $w(\zeta)\in c_0$. For fixed $i$ and $|\zeta|=t<1$, the defining norm gives $$|Lv(\zeta)+w_i(\zeta)|\le
 \frac{1-(1-\varepsilon_i)\sqrt{a^2+b^2t^2}}{\varepsilon_i}.$$ For this fixed $i$, the right-hand side tends uniformly to one as $t\uparrow1$. The maximum modulus principle now gives $|Lv(\zeta)+w_i(\zeta)|\le1$ throughout $\mathbb D$. At each fixed $\zeta$, pass to $i\to\infty$ using $w(\zeta)\in c_0$. This forces $|Lv(\zeta)|\le1$, contradicted by $Lv(9/10)=21/20$. Hence no complex geodesic joins the two points, and the Lempert function is not attained there.

# Related work and scope {#related-work-and-scope .unnumbered}

The global equality of the three invariant pseudodistances on convex domains was proved in [@dtv Theorem 2.5]. Their Theorem 4.3 establishes geodesic existence in reflexive spaces and in open unit balls of dual spaces, among other cases; the standard norm on $c_0$ also has the existence property. The present example separates equality of the invariant distances from attainment on a Banach unit ball, using an equivalent norm on $c_0$. It also disproves the relevant implication from convexity to complex geodesic connectedness in [@dt92 Conjecture 1.5], a later equivalence already known to fail in other directions (e.g. the symmetrized bidisc [@costara]). We count only the original 1985 conjecture.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the equivalent norm on $c_0$ and the finite-coordinate lift and nonattainment proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact original question and the norm, automorphism, lift estimates, invariant-distance equality and coordinate-limit contradiction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
