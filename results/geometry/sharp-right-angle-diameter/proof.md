# The question

For a planar convex body $K$, write $D_0(K)$ for its ordinary diameter and $D_{\pi/2}(K)$ for the maximum length of a chord between supporting faces with perpendicular outward normals. Contacts on a supporting segment may be chosen anywhere on that segment. These are precisely the chords associated to right supporting wedges in Klee’s convention.

> “In particular, determine the greatest lower bound of the quotient $D_{\pi/2}/D_0$.” *Klee (1960), [Problem K19, p. 52](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56) (Klee 1960).*

# An integral for the diameter

Put the diameter endpoints at $(\pm s,0)$, and let $L$ be the Minkowski average of the four images of $K$ under reflections in the two coordinate axes, including the identity and their composition. All four copies contain the diameter endpoints, so $D_0(L)=D_0(K)=2s$ by the triangle inequality. Likewise $D_{\pi/2}(L)\le D_{\pi/2}(K)$: a support face of a Minkowski sum is the sum of corresponding support faces. Accordingly each perpendicular-support chord vector of $L$ is the average of four such vectors, all of length at most $D_{\pi/2}(K)$. It suffices for the bound to treat a body symmetric in both axes. Rescale such a body to $D_{\pi/2}=1$, and again denote its horizontal half-diameter by $s$.

Let $h(t)$ be the support function in direction $u(t)=(\cos t,\sin t)$ and let $H=h(\pi/2)$. The two axis points $(s,0)$ and $(0,H)$ are perpendicular support contacts by symmetry, so $s^2+H^2\le1$. The support function is Lipschitz. At every angle where it is differentiable the support point is unique and equals $$p(t)=(x(t),y(t))=h(t)u(t)+h'(t)u'(t).$$ Indeed each point of the face has $u$-coordinate $h(t)$, and the two one-sided support inequalities give its $u'$-coordinate as $h'(t)$ when the derivative exists. For a first-quadrant normal, both coordinates are nonnegative by symmetry.

Write $T=\pi/4$ and $t'=\pi/2-t$. For almost every $t\in(0,T)$, the two points $p(t)$ and $(-x(t'),y(t'))$ are perpendicular support contacts. Thus with $$A(t)=x(t)+x(t'),\qquad B(t)=y(t')-y(t)$$ we have $A(t)^2+B(t)^2\le1$ and $B(t)\le H\le\sqrt{1-s^2}$. Changing variables in the primed terms gives the identity $$\begin{aligned}
 \int_0^T \bigl(\sin(2t)A(t)+\cos(2t)B(t)\bigr)\,dt
 &=\int_0^{\pi/2}\bigl(\sin(2t)x(t)-\cos(2t)y(t)\bigr)\,dt\\
 &=\int_0^{\pi/2}\bigl(\sin t\,h(t)-\cos t\,h'(t)\bigr)\,dt
 =s.
\end{aligned}$$ The last step is integration of $-[h(t)\cos t]'$. In particular no boundary smoothness is used.

# The sharp estimate and its extremizer

Set $a_s=\arcsin(s)/2$. The unit disk cut by $B\le\sqrt{1-s^2}$ has a unique support point in direction $(\sin 2t,\cos 2t)$ for every $0<t\le T$. If $t\ge a_s$, it is the unit vector itself, since its height obeys the cut. For $0<t<a_s$, the cut is active and the support point is $(s,\sqrt{1-s^2})$: the positive horizontal coefficient selects the right end of the cut. Its support value is $\cos(2(a_s-t))$. The integral therefore yields $$s\le \int_0^{a_s}\cos(2(a_s-t))\,dt+T-a_s
      =\frac{s}{2}+\frac{\pi}{4}-\frac{\arcsin s}{2}.$$ It follows that $s+\arcsin s\le\pi/2$, or $s\le\cos s$, hence $s\le c$. This proves $D_{\pi/2}\ge D_0/(2c)$.

For equality put $a=(\pi/2-c)/2$, $b=\pi/2-a$ and $H_*=\cos 2a=\sin c$. Thus $b-a=c$ and $\sin 2a=c$. On $a\le t\le b$, set $$p_*(t)=
 \left(c-t+a+\frac{\sin 2t-\sin 2a}{2},\
       \sin^2 t-\sin^2 a\right).$$ It runs from $(c,0)$ to $(0,H_*)$ and has derivative $2\sin t\,u'(t)$. Let $K_*$ be the convex hull of this arc and its three reflections in the two axes. It has interior since it contains $(\pm c,0),(0,\pm H_*)$. For a first-quadrant normal $u(t)$, reflections reduce maximization of the supporting linear functional to this arc. On its interior the derivative of $\langle p_*(\phi),u(t)\rangle$ has the sign of $\sin(t-\phi)$. Hence its unique support point is $p_*(t)$ when $a\le t\le b$, with the corresponding endpoint when $t<a$ or $t>b$. This extends by symmetry to all directions and defines the full support trace.

For $0\le t\le T$, there are two perpendicular pairings up to reflection and endpoint reversal, with component lengths up to sign given by $$\bigl(x(t)+x(t'),y(t')-y(t)\bigr),
 \qquad
 \bigl(x(t)-x(t'),y(t)+y(t')\bigr).$$ In fact one may reduce a first normal to $t$ or $t'$ in the first quadrant, and the second is then obtained by adding or subtracting $\pi/2$. For $0\le t\le a$ both lengths are $1$. For $a\le t\le T$, the vectors displayed above become, respectively, $$(\sin 2t,\cos 2t),\qquad (\pi/2-2t,H_*).$$ The first has length $1$, and the second at most $1$ because $0\le\pi/2-2t\le c$ and $c^2+H_*^2=1$. Thus $D_{\pi/2}(K_*)=1$. Its diameter is at least $2c$ by the horizontal pair and at most $2c$ by the bound just proved.

# Uniqueness

Suppose $K$ is extremal, normalized by $D_{\pi/2}(K)=1$ and the centered horizontal diameter. The symmetric average $L$ also satisfies $D_{\pi/2}(L)=1$, since its ordinary diameter is still $2c$. Thus the support estimate in the integral is an equality for almost every $t$. Its unique disk maximizer shows that the *directed* vectors $C_L(t)=p_L(t)-p_L(t+\pi/2)$ and $C_*(t)$ agree for almost every $t\in(0,T)$, and then on $(0,\pi/2)$ by reflection in the vertical axis and endpoint reversal.

To recover $L$, put $f(t)=p_L(t)-p_*(t)$ and $G=h_L-h_*$. With $S_y(x,y)=(-x,y)$, the directed equality gives $f(t)=S_y f(t')$ on the first quadrant almost everywhere. Since $S_yu(t')=u'(t)$, $$G'(t)=G(t')\quad\text{for almost every }t\in(0,\pi/2).$$ The right hand side is continuous, so this holds classically and differentiating gives $G''=-G$. Now $G(0)=0$, and $B(t)=H_*$ almost everywhere on $0<t<a$ implies $H_*\le H\le\sqrt{1-c^2}=H_*$. Thus $G(\pi/2)=0$ as well. The differential equation gives $G=0$ on the first quadrant and hence $L=K_*$ by symmetry.

Since every support face of $L$ is a singleton, so is every support face of $K$. The support traces are therefore continuous. On the first and third open quadrants, $C_*(t)$ is a unit vector and is the average of the four corresponding vectors from the reflected copies of $K$, all of length at most $1$. All four vectors must equal $C_*(t)$. For $f=p_K-p_*$ this gives $f(t)=f(t+\pi/2)$ on these two quadrants. Taking the two normal coordinates of this identity gives $G'(t)=G(t+\pi/2)$ and $G'(t+\pi/2)=-G(t)$ for $G=h_K-h_*$. Thus $G''=-G$ there. Consequently $f(t)=G(t)u(t)+G'(t)u'(t)$ is constant on each of these quadrants, and hence on the next quadrant as well by the shift identity. Continuity matches the constants at the axes. The constant vector is a translation, proving uniqueness up to the initial normalization.

# Related Work

Klee records Green’s earlier lower bound $(\sqrt 7-1)/3$ (Green 1952; Klee 1960). Santaló later related lengths of these chords to perimeter and minimum radius of curvature (Santaló 1955). The sharp result of Jerónimo-Castro and Yee-Romero (Jerónimo-Castro and Yee-Romero 2019) has *minimum width*, rather than ordinary diameter, in the denominator. Later work on bisoptics concerns constant lengths, not the extremal ratio studied here (Aguilar-Arteaga et al. 2025).

# AI Usage

OpenAI Dot developed the support-function integral, the disk support bound, the explicit extremizer, and the equality analysis. The proof is analytic and uses no computer certificate.

# AI Reviewers

An independent OpenAI reviewer checked the Minkowski reduction, the integral and its sharp bound, both perpendicular pairings on the extremizer, and the equality classification.





Aguilar-Arteaga, V. A., R. I. Ayala-Figueroa, J. Jerónimo-Castro, and F. G. Jimenez-Lopez. 2025. “Some Results on Bisoptic Curves.” *Journal of Geometry* 116: 11. <https://doi.org/10.1007/s00022-025-00750-z>.





Green, John W. 1952. “On the Chords of a Convex Curve, II.” *Portugaliae Mathematica* 11: 51–55.





Jerónimo-Castro, Jesús, and Carlos Yee-Romero. 2019. “An Inequality for the Length of Isoptic Chords of Convex Bodies.” *Aequationes Mathematicae* 93: 619–28. <https://doi.org/10.1007/s00010-018-0611-2>.





Klee, Victor. 1960. “Unsolved Problems in Intuitive Geometry.” <https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56>.





Santaló, Luis A. 1955. “Sobre Las Cuerdas de Una Curva Convexa.” *Revista de La Unión Matemática Argentina* 17: 217–22. <https://inmabb.criba.edu.ar/revuma/pdf/v17/p217-222.pdf>.




