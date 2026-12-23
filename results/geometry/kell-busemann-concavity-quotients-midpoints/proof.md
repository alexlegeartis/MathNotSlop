# The two questions

For geodesics $\gamma,\eta$ from a common origin, the radial Busemann-concavity condition is that $d(\gamma(t),\eta(t))/t$ is nonincreasing on $0<t\le1$. In (Kell 2016), p. 4, Kell asks if checking the midpoint inequality is sufficient; p. 7 asks preservation under quotients by isometric actions. Both questions also appear in the later version (Kell 2019). We give a simultaneous counterexample even for the weaker radial condition, hence also for full concavity of the distance function in the earlier wording.

# Midpoint inequality in every translation quotient

Let $V$ be a finite-dimensional strictly convex normed space and $\Lambda$ a discrete translation subgroup. The quotient metric is $$d_Q([x],[y])=\inf_{\lambda\in\Lambda}\|x-y+\lambda\|.$$ If $\Lambda\ne\{0\}$, its shortest nonzero vector has positive norm $\delta$; the quotient is locally isometric on sufficiently small balls (e.g. radius $\delta/4$). Every geodesic from $[0]$ lifts continuously to a path from $0$, preserving length by local subdivision. Its endpoint $u$ satisfies $\|u\|\le\mathrm{length}=d_Q([0],[u])\le\|u\|$. Thus it is a shortest representative and the lift is a straight constant-speed segment by strict convexity. Conversely any shortest representative gives a quotient geodesic. Translation handles other origins, and arbitrary midpoints may be represented by concatenating shortest paths. For any two such lifts $tu,tv$, $$2d_Q([u/2],[v/2])=\inf_{\lambda\in\Lambda}\|u-v+2\lambda\|
 \ge\inf_{\lambda\in\Lambda}\|u-v+\lambda\|.$$ In fact the same argument works for all contractions by reciprocals of integers.

# A two-dimensional counterexample

Take the $\ell^3$ norm on $\mathbb R^2$, $e=(1,4)$, $h=(2,-1)$ and $\Lambda=\mathbb Ze$. Put $u=h+(3/5)e=(13/5,7/5)$, $v=-u$. The strictly convex function $F(s)=\|h+se\|_3$ has unique minimum at zero: the derivative of its cube vanishes there since $4-4=0$. It strictly decreases before zero and increases after it. Since $$F(3/5)^3=\frac{2540}{125}<\frac{2709}{125}=F(-2/5)^3,$$ $u$ and $v$ are shortest representatives of their respective cosets. Thus $\gamma(t)=[tu],\eta(t)=[tv]$ are geodesics from the common origin. At $t_0=5/6$, the lattice shift $-e$ cancels the longitudinal displacement: $$\frac{d_Q([t_0u],[t_0v])}{t_0}=\|2h\|_3
 <d_Q([u],[v]).$$ The strict inequality holds because at $t=1$ the coefficient $6/5$ of $e$ in $u-v$ cannot be cancelled by an integer. This contradicts radial Busemann concavity. The normed plane itself is Busemann concave since every geodesic is straight.

The quotient can even be made compact by adding $100\mathbb Zh$ to $\Lambda$. The functional $L(x,y)=(4x-y)/9$ satisfies $L(e)=0,L(h)=1$ and $|L(z)|\le(5/9)\|z\|_3$. For $u,v,t_0(u-v),u-v$ we have $|L(z)|\le2$ and unshifted norm less than $6$, whereas a shift by any nonzero multiple of $100h$ has norm at least $(9/5)(100-2)$. The same shortest representatives and strict inequality therefore hold on the compact torus.

# Exact classification for rank-one quotients



**Theorem 1**. *For a finite-dimensional strictly convex normed space $V$ and $e\ne0$, the quotient $V/\mathbb Ze$ is Busemann concave in the radial sense if and only if some linear reflection reversing $e$ and fixing a complementary hyperplane is an isometry.*



Let $H$ be the set of $h$ such that $s\mapsto\|h+se\|$ is uniquely minimized at zero. Each line parallel to $e$ contains exactly one such point, by strict convexity and coercivity. The set is homogeneous under real scalar multiplication.

Suppose the quotient is Busemann concave. If $H$ fails to be additive, take $h_1,h_2\in H$ such that the continuous longitudinal minimum of $h_1-h_2$ is attained at nonzero parameter $a$. Scale both points so that $1<|a|<2$. They remain shortest lattice representatives of their own cosets. At $t_0=1/|a|$, a lattice shift realizes the continuous minimum for their radial distance ratio, but $t=1$ cannot. This contradicts concavity. Hence $H$ is a linear hyperplane complementary to $\mathbb Re$.

For $h\in H$, $F_h(s)=\|h+se\|$ is strictly monotone away from zero on each side. Shortest lattice representatives on that line are exactly $h+ae$ with $a$ in $[U(h)-1,U(h)]$, where $U(h)\in(0,1)$ uniquely solves $F_h(U)=F_h(U-1)$. Because $U(-h)=1-U(h)$, if any $U\ne1/2$ we may choose $h$ with $U(h)>1/2$. Put $u=h+U(h)e$ and $v=-u$; both are shortest representatives. At $t_0=1/(2U(h))$ the lattice shift cancels the longitudinal displacement in their radial distance ratio; at one it cannot, since $2U(h)\in(1,2)$. Thus $U(h)=1/2$ for every $h$. This implies $F_h(1/2)=F_h(-1/2)$ for all $h$, and homogeneity yields $F_h(s)=F_h(-s)$ for all real $s$. The required reflection is an isometry.

Conversely let this reflection exist. For shortest endpoint representatives $h_i+a_ie$ with $h_i\in H$ we have $|a_i|\le1/2$. Write $b=a_1-a_2$, so $|b|\le1$. The distance ratio of their lifted geodesics equals $$F_{h_1-h_2}\bigl(\min\{|b|,1/t-|b|\}\bigr).$$ This is nonincreasing on $0<t\le1$ because $F_h$ increases in the absolute longitudinal coordinate. The lifting argument handles every geodesic, proving sufficiency. $\square$

As a corollary, all rank-one translation quotients are radially Busemann concave exactly for inner-product norms. Average an inner product over the compact linear isometry group. Every required reflection is orthogonal for that inner product; since one exists for each $e$, all orthogonal hyperplane reflections preserve the original norm. Hence it is radial in the invariant inner product.

# Scope and related work

The two explicit questions are answered by the same example; the rank-one classification strengthens the quotient counterexample. No claim is made about arbitrary nontranslation actions or unrelated splitting questions. The standard geodesic-lifting facts and invariant inner product construction are classical. Targeted modern literature and Left to Solve did not reveal a previous exact counterexample to either question. Priority remains provisional.

# AI Usage

An OpenAI research agent selected the primary questions and constructed the normed-plane counterexample and reflection classification. OpenAI Dot prepared this note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked both exact questions in the 2016 preprint, the quotient geodesic lifting, midpoint inequality and classification. No proof-assistant verification is claimed.





Kell, Martin. 2016. “Sectional Curvature-Type Conditions on Finsler-Like Metric Spaces.” arXiv:1601.03363v1. <https://arxiv.org/abs/1601.03363v1>.





———. 2019. “Sectional Curvature-Type Conditions on Metric Spaces.” *Journal of Geometric Analysis* 29: 616–55. <https://doi.org/10.1007/s12220-018-0013-7>.




