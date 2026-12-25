# The conjecture

Ghandehari and Martini [Ghandehari and Martini, 2020, p. 29](https://www.irishmathsoc.org/bull85/Martini-wef.pdf#page=9), final conjecture and Figure 6, consider nested confocal ellipses in a Minkowski plane with smooth unit circle. From an outer point $p$, take the tangents contacting the inner ellipse at $a,b$ and let $L$ be the tangent at $p$ to the outer ellipse. Their conjecture asserts that the norm reflection property holds for $a,b,p,L$. In the paper's Section 4 this means that $p$ minimizes $\|z-a\|+\|z-b\|$ over $z\in L$. This is separate from the reflection property for the two foci of a single ellipse (their Theorem 4.2).

**Theorem 1**. For every $1<q<\infty$, $q\ne2$, the proposed assertion fails in the plane with norm $F(x,y)=(|x|^q+|y|^q)^{1/q}$, even for strictly nested ellipses with distinct common foci.

# A concentric construction

Put $c=2^{q-1}>1$, $m=1+2c$, $a=(1,2)$, $b=(-2,1)$, and $R=(1+2^q)^{1/q}$. First take the two coincident foci at the origin. The inner circle $F=R$ has supporting tangents 

$$
x+cy=m,\qquad -cx+y=m
$$

 at $a,b$ respectively, with intersection 

$$
p=\frac{m}{1+c^2}(1-c,1+c).
$$

 Strict convexity implies these are distinct unique contacts, with $p$ outside the inner disk. The outer circle is $F=F(p)$. Direct substitution gives 

$$
p-a=\frac{3c-1}{1+c^2}(-c,1),\qquad
p-b=\frac{3+c}{1+c^2}(1,c).
$$

 The norm gradient at a nonzero vector $z$ has coordinates $\operatorname{sgn}(z_i)|z_i|^{q-1}/F(z)^{q-1}$, and is invariant under positive rescaling. Consequently the gradient of $H(z)=F(z-a)+F(z-b)$ at $p$ is proportional, with positive factor, to 

$$
(1-c^{q-1},1+c^{q-1}).
$$

 The outer normal is proportional to $(-(c-1)^{q-1},(c+1)^{q-1})$. Minimizing $H$ along the outer tangent would require parallel gradients; hence 

$$
\frac{c^{q-1}-1}{c^{q-1}+1}
=\left(\frac{c-1}{c+1}\right)^{q-1}.
$$

 If $q-1>1$, the left side exceeds $(c-1)/(c+1)$ and the right side is smaller. If $0<q-1<1$, both inequalities reverse. Thus the equation is impossible for $q\ne2$.

For example, at $q=4$, one obtains $p=17(-7,9)/65$. The two normals reduce after positive rescaling to $(-511,513)$ and $(-343,729)$ respectively. The former has nonzero tangent product $(-511,513)\cdot(729,343)=-196560$. Thus a concrete smooth norm already contradicts the property.

# Distinct common foci

Let $e_1=(1,0)$ and $G_\varepsilon(z)=F(z-\varepsilon e_1)+F(z+\varepsilon e_1)$. Fix $p$ as above. The levels $G_\varepsilon=2R$ and $G_\varepsilon=G_\varepsilon(p)$ are strictly nested for all sufficiently small $\varepsilon>0$, with $2R>2\varepsilon$. The levels lie away from the foci and are regular: a zero gradient of a differentiable convex function would be a global minimum, which here is $2\varepsilon$. Their sublevel sets are compact; they are strictly convex since equality for distinct boundary points would require collinearity of both points with each focus by strict convexity of the norm. On the focal line the two endpoint solutions of either level are on opposite sides of the focal segment, and their midpoint has strictly smaller value.

To continue the inner tangencies, consider the two equations 

$$
\Phi_\varepsilon(z)=
\big(G_\varepsilon(z)-2R,\;\nabla G_\varepsilon(z)\cdot(p-z)\big)=0.
$$

 At $\varepsilon=0$ they hold at $a,b$. At either point $z$, the vector $v=p-z\ne0$ is tangent to the level. The derivative of the first component is nonzero and the derivative of the second along $v$ is 

$$
v^\top\nabla^2G_0(z)v>0.
$$

 Indeed $G_0=2F$ and $Q(z)=|z_1|^q+|z_2|^q$ has positive definite Hessian at $a,b$, which have nonzero coordinates. On the tangent kernel of $\nabla Q$, the Hessian of $F=Q^{1/q}$ is exactly $Q^{1/q-1}\nabla^2Q/q$. Thus the Jacobian of $\Phi_0$ is nonsingular at both contacts, and local smoothness and the implicit function theorem give distinct continuous contacts $a_\varepsilon,b_\varepsilon$ for small $\varepsilon$. By convexity they are supporting contacts of the inner ellipse with tangent lines passing through $p$; exactly two such tangents exist from an exterior point of a strictly convex planar disk.

Take the outer tangent vector $t_\varepsilon=J\nabla G_\varepsilon(p)$, where $J$ is the rotation through $90^\circ$. The directional derivative at $p$ of $F(z-a_\varepsilon)+F(z-b_\varepsilon)$ along $t_\varepsilon$ varies continuously in $\varepsilon$ and is nonzero at zero by Section 2. It stays nonzero for sufficiently small positive $\varepsilon$. Hence $p$ is not even stationary along the outer tangent. The asserted reflection fails with distinct foci, as claimed. At $q=4$, the unit circle is the regular algebraic curve $x^4+y^4=1$ and is $C^\infty$.

# Related work

The classical single-ellipse reflection property was proved for norm ellipses in [Ghandehari and Martini, Theorem 4.2](https://www.irishmathsoc.org/bull85/Martini-wef.pdf). Artstein-Avidan et al. [Artstein-Avidan et al., 2017](https://arxiv.org/abs/1707.04007) study dual caustics in normed billiards and exhibit different failures in that setting. We address only the final two-confocal-ellipse conjecture in [Ghandehari and Martini, 2020](https://www.irishmathsoc.org/bull85/Martini-wef.pdf), with the reflection property interpreted as defined there. A targeted literature and catalogue screen did not identify this exact counterexample; exhaustive priority is not claimed.

# AI Usage

OpenAI Dot developed the construction and checked the original problem and related literature.

# AI Reviewers

An independent OpenAI Dot review checked the exact tangent and gradient calculations, the strict convexity and implicit-function argument, and the original statement on page 29. No external peer review or formal kernel verification is claimed.
