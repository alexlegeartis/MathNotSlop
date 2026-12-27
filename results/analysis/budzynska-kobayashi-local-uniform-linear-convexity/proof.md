::: slopquestion
Does uniform convexity of a complex Banach space imply local uniform convexity in the linear sense for its open unit ball with the Kobayashi distance?
:::

# Statement

Let $X$ be a uniformly convex complex Banach space, $B$ its open unit ball, and $k=k_B$ normalized by the disk formula $k_{\mathbb D}(0,r)=\operatorname{atanh}r$. The norm's ball modulus is $$d_X(t)=\inf_{\substack{\|u\|,\|v\|\le1\\\|u-v\|\ge t}}
          \left(1-\left\|\tfrac12(u+v)\right\|\right)>0
 \quad(0<t\le2).$$ Fix $R_1>0$, $0<R_2\le R_3<\infty$, and $e_1>0$. We prove there is $D>0$ depending only on these parameters and $d_X$ such that $$k(0,z)\le R_1,\quad k(z,x),k(z,y)\le R,\quad
 k(x,y)\ge e_1R,\quad R\in[R_2,R_3]$$ imply $k(z,(x+y)/2)\le(1-D)R$. This is precisely local uniform linear convexity in the source definition, with basepoint zero; a different fixed basepoint changes $R_1$ by its distance to zero.

# Proof and explicit modulus

Norming complex-linear functionals and the radial disk give $k(0,x)=\operatorname{atanh}\|x\|$. An affine disk of radius $1-\|u\|$ centered at $u$ gives $$k(u,v)\le\operatorname{atanh}\frac{\|u-v\|}{1-\|u\|}
 \quad\text{if }\|u-v\|<1-\|u\|.$$ Set $\rho=\tanh(R_1+R_3)$, $d=(1-\rho)\tanh(e_1R_2)$, and $\delta=d_X(d)>0$. The hypotheses and triangle inequality give $\|x\|,\|y\|\le\rho$; the affine disk estimate forces $\|x-y\|\ge d$.

Uniform convexity implies reflexivity, so the Banach-space Lempert theorem of Dineen, Timoney and Vigué [@dtv Theorems 2.5 and 4.3] gives equality of the Carathéodory and Kobayashi distances and attained complex geodesic disks between pairs. Put $r=\tanh R$, $b=\tanh R_3$. There are holomorphic disks $f,g:\mathbb D\to B$ with $$f(0)=g(0)=z,\qquad f(r)=x,\quad g(r)=y .$$ For instance, take the normalized geodesic attaining the pair $z,x$ at parameter $r_x=\tanh k(z,x)\le r$ and compose with the dilation $r_x/r$; use a constant if $x=z$. Let $H=(f+g)/2$. Convexity ensures that $H$ maps into $B$.

Define the explicit constants $$\begin{gathered}
 M=R_1+\operatorname{atanh}(1-\delta),\qquad
 s=\tfrac12(1+\max\{b,\tanh M\}),\qquad a=\tanh M/s,\\
 q=(b+s)/(1+bs),\qquad
 \lambda=(a+q)/(1+aq),\qquad D=1-\lambda>0.
\end{gathered}$$ Since $0<d<1$ and $0<\delta\le d/2$, these are finite and $b<s<1$, $a,q,\lambda<1$.

Apply a norming functional to the nonzero vector $f(r)-g(r)$. The scalar maximum modulus principle gives a point $\xi$ on the circle $|\xi|=s$ with $\|f(\xi)-g(\xi)\|\ge d$. At this point uniform convexity gives $\|H(\xi)\|\le1-\delta$, hence $$k(z,H(\xi))\le k(z,0)+k(0,H(\xi))\le M .$$ This is a norm contraction at a point of the larger complex circle, with no boundary smoothness assumption.

For any holomorphic scalar function $\psi:B\to\mathbb D$ normalized by $\psi(z)=0$, the function $F(\zeta)=\psi(H(\zeta))/\zeta$ is holomorphic with removable singularity at zero. Schwarz's lemma gives $|F|\le1$, and holomorphic contractivity at $\xi$ gives $|F(\xi)|\le\tanh M/s=a<1$. Thus $F$ actually maps into the open disk. Schwarz--Pick and the pseudohyperbolic triangle inequality imply $$\left|\frac{F(r)-F(\xi)}{1-\overline{F(\xi)}F(r)}\right|
 \le\frac{|r-\xi|}{|1-\overline\xi r|}
 \le\frac{r+s}{1+rs}\le q ,
 \qquad |F(r)|\le\lambda.$$ The middle inequality is maximized over the circle at $\xi=-s$. It follows that $|\psi((x+y)/2)|\le\lambda r$ for every such $\psi$. Taking the supremum defining the Carathéodory distance and using its equality with $k$ gives $$k(z,(x+y)/2)\le\operatorname{atanh}(\lambda\tanh R)
 \le\lambda R=(1-D)R,$$ where the final inequality uses convexity of $\operatorname{atanh}$ with value zero at zero. This proves the claimed property and the positive explicit modulus. In particular a common lower norm modulus gives the same conclusion uniformly for a family of uniformly convex spaces.

# Related work and scope {#related-work-and-scope .unnumbered}

Budzyńska [@bud Theorem 4.1] proved the reverse implication; her strict convexity result and examples in finite dimensions and mixed spaces do not establish this uniform assertion. The equality and attainment theorem used here is the classical reflexive-space result [@dtv]. No existence assertion for geodesic disks on arbitrary nonreflexive unit balls is needed. The result is a quantitative local statement, not an assertion of metric uniform convexity without any local distance restrictions.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the explicit midpoint-disk contraction and Schwarz--Pick propagation of slack. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source definition, reflexive-space geodesic theorem, separation and norm estimates, and the explicit Schwarz--Pick modulus.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
