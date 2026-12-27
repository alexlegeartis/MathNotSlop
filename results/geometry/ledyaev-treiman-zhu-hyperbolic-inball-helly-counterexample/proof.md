::: slopquestion
In a simply connected manifold of nonpositive curvature of dimension N, if every N+1 closed convex sets have a common ball of radius r, must the entire family have such a ball under the stated compactness hypotheses?
:::

# Hyperbolic halfspaces

Use the hyperboloid model $\mathbb H^N$ with Lorentz form $\langle x,y\rangle_L=-x_0y_0+x'\cdot y'$. Points satisfy $\langle x,x\rangle_L=-1$, $x_0>0$, and $\cosh d(x,y)=-\langle x,y\rangle_L$. For a spacelike Lorentz unit vector $n$, the hyperplane $L_n=\{x:\langle x,n\rangle_L=0\}$ bounds the closed convex halfspace $S_n=\{x:\langle x,n\rangle_L\ge0\}$. Convexity follows also from the Klein chart, in which geodesic segments are Euclidean segments.

The signed distance, positive inside $S_n$, to $L_n$ is $\operatorname{arsinh}\langle x,n\rangle_L$. Indeed, if $s=\langle x,n\rangle_L$, the point $p=(x-sn)/\sqrt{1+s^2}$ belongs to $L_n$ on the future sheet. For any $z\in L_n$, $$-\langle x,z\rangle_L=\sqrt{1+s^2}\,(-\langle p,z\rangle_L)
 \ge\sqrt{1+s^2},$$ with equality at $p$. In particular the closed radius-$r$ ball about $x$ is contained in $S_n$ precisely if $\langle x,n\rangle_L\ge\sinh r$.

# Arbitrarily many essential halfspaces

Fix an integer $m\ge4$. In dimension two, take the regular directions $$u_i=(\cos(2\pi i/m),\sin(2\pi i/m)),\qquad 1\le i\le m .$$ Choose $a>0$ with $\cos(2\pi/m)<\tanh a<\cos(\pi/m)$, and fix any $r>a$. Use inward unit normals $n_i=(-\sinh a,-\cosh a\,u_i)$ and the corresponding halfspaces $S_i$. Write $$s_i(x)=\langle x,n_i\rangle_L=\sinh a\,x_0-\cosh a\,u_i\cdot x'.$$ Every direction in the plane is within $\pi/m$ of a direction $u_i$, so $$\begin{aligned}
 \min_i s_i(x)&\le\sinh a\,x_0-\cosh a\cos(\pi/m)\sqrt{x_0^2-1}\\
 &\le\sinh a,
\end{aligned}$$ using $\sqrt{x_0^2-1}\ge x_0-1$ and the strict choice of $a$. Equality holds at $o=(1,0,0)$. Thus the full intersection has inradius exactly $a$, and contains no radius-$r$ ball.

If the $i$-th side is omitted, choose $x_i(t)=(\cosh t,\sinh t\,u_i)$. For every $j\ne i$, $$s_j(x_i(t))\ge\sinh a\cosh t-\cosh a\cos(2\pi/m)\sinh t.$$ The right-hand side tends to infinity since $\tanh a>\cos(2\pi/m)$. One finite $t$ therefore gives $s_j(x_i(t))>\sinh r$ simultaneously for all distinct $i,j$. Hence every proper subfamily contains a radius-$r$ ball.

To obtain compact convex sets, cut all halfspaces by a common closed ball: take $R=t+r+a+1$ and $C_i=S_i\cap\overline B(o,R)$. The truncated sets are compact and geodesically convex. Each omitted-side witness ball remains inside this cut by the triangle inequality, and $\overline B(o,a)$ remains in the full intersection, so the exact full inradius is unchanged.

# Every higher dimension

Embed the plane as a totally geodesic $P\subset\mathbb H^N$ and extend $n_i$ by zero components. Intersect all sets with $T_r=\{x:d(x,P)\le r\}$, a convex tube since distance to a convex set in a Hadamard manifold is convex. A radius-$r$ ball in this tube must have center on $P$: otherwise extend the normal minimizing geodesic from $P$ through its center by $r$, leaving the tube. Conversely a radius-$r$ ball centered on $P$ lies in the tube. Thus $S_i\cap T_r\cap\overline B(o,R)$ retain every omitted-side witness, but a common radius-$r$ center must lie in $P$ and fails the planar bound. Take $m>N+1$.

The smooth simply connected $\mathbb H^N$ satisfies (CC) because finite hulls in Klein coordinates are compact polytopes. Ordinary Helly still holds (the intersection contains $o$). The radius can vary with $m$, so no common fixed-radius claim across family sizes is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the cyclic hyperboloid construction and convex-tube extension. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source question, exact inradius, omitted-halfspace witnesses and compact extension.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
