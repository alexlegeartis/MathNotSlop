# The question

An umbilic is a point at which the two principal curvatures agree. Melzak asked:

> What is the smallest number of umbilic points on a smooth (class $C^3$) surface in $E^3$ of constant width? *Melzak, Problem 17, p. 568 (1965) (Melzak 1965)*



**Theorem 1**. *The minimum is two. It is attained by a real-analytic surface whose principal curvatures are everywhere positive.*



# Umbilics occur in pairs

Let $K$ be a convex body of constant width $b>0$ with $C^3$ boundary. Every chord has length at most $b$, by projecting it in its own direction. Points in opposite supporting planes with outward normals $u,-u$ must differ by exactly $bu$, so each supporting plane has a unique contact point. Thus, writing $\nu$ for the outer unit normal, the map $$J(p)=p-b\nu(p)$$ is a differentiable fixed-point-free involution on the boundary and $\nu(J(p))=-\nu(p)$. Identify the two tangent planes as vector planes in $\mathbb R^3$. For the shape operator $S_p=d\nu_p$, differentiation gives $$S_{J(p)}(I-bS_p)=-S_p.$$ The factor $I-bS_p=dJ_p$ is invertible. Therefore a scalar $S_p$ implies a scalar $S_{J(p)}$, without assuming strict positivity of the principal curvatures.

The boundary is diffeomorphic to $S^2$ by radial projection from an interior point, since each ray meets the boundary transversely. Without an umbilic the first principal direction would give a continuous line field on $S^2$. Its unit-vector double cover is trivial because $S^2$ is simply connected. A continuous unit vector field would then contradict the hairy-ball theorem. There is at least one umbilic, and its partner is distinct.

# A polynomial support function with only two umbilics

Write $u=(x,y,z)\in S^2$ and $w=x+iy$, and define $$\begin{aligned}
 P(u)&=\tfrac18(1-z^2)
  \big[(1+2z^2)\operatorname{Re}(w^3)
          +(1-2z^2)\operatorname{Im}(w^3)\big],\\
 Q(u)&=-\tfrac1{24}z\operatorname{Im}(w^6),\\
 f_\varepsilon(u)&=z^3+\varepsilon P(u)+\varepsilon^2 Q(u).
\end{aligned}$$ Choose $\varepsilon>0$ sufficiently small, as below. Then for sufficiently small $\lambda>0$, the function $h=1+\lambda f_\varepsilon$ is positive and $R_h=\nabla^2 h+hI$ is positive definite on $S^2$. This is the standard support-function criterion: the positively homogeneous extension of $h$ is convex because its tangential Hessian is positive definite away from zero, and its slope is nondecreasing on lines through zero. The gradient map $u\mapsto h(u)u+\nabla h(u)$ parametrizes the boundary by its outer normal. Its differential on the tangent plane is $R_h$, the inverse shape operator. Thus the boundary is real-analytic and positively curved. The function $f_\varepsilon$ is odd, so the width is $2$. Umbilics occur exactly where $\nabla^2 f_\varepsilon$ has zero trace-free part.

Off the poles write $z=\tanh s$ and $w=\operatorname{sech}(s)e^{i\phi}$. The round metric is $e^{2\omega}(ds^2+d\phi^2)$, where $e^\omega=\operatorname{sech}(s)$. For a function $f=e^\omega F$, the difference of the orthonormal Hessian diagonal entries and twice its off-diagonal entry are $e^{-\omega}A,e^{-\omega}B$, where $$A=F_{ss}-F_{\phi\phi}-F,\qquad B=2 F_{s\phi}.$$ Indeed the respective coordinate components are $f_{ss}-f_{\phi\phi}-2\omega'f_s$ and $2(f_{s\phi}-\omega'f_\phi)$; use $\omega''-(\omega')^2=-1$ and rescale to an orthonormal frame.

For $f=z^3$, direct differentiation gives $A_0=6z(1-z^2)^{3/2}$ and $B_0=0$. Its only zeros off the poles are on the equator. To remove them, use the following expansions at $s=0$: $$\begin{aligned}
 e^{-\omega}P
 &=\big(\tfrac18+O(s^4)\big)\cos3\phi
    +\big(\tfrac18-\tfrac12s^2+O(s^4)\big)\sin3\phi,\\
 e^{-\omega}Q
 &=\big(-\tfrac{s}{24}+O(s^3)\big)\sin6\phi .
\end{aligned}$$ The corresponding contributions obey $$A_1(0,\phi)=\cos3\phi,\quad
 B_1(s,\phi)=-6s\cos3\phi+O(s^3),\quad
 B_2(s,\phi)=-\tfrac12\cos6\phi+O(s^2).$$ All errors are uniform in $\phi$. In a fixed narrow equatorial belt, $|A_0|$ is bounded below by a positive constant times $|s|$, and $A_1,A_2$ are bounded. Hence any zero of $A=A_0+\varepsilon A_1+\varepsilon^2 A_2$ there has $s=O(\varepsilon)$. Since $A_0=6s+O(s^3)$, substitution gives $s=-\tfrac16\varepsilon\cos3\phi+O(\varepsilon^2)$. At any such point, $$B = \varepsilon^2\big(\cos^2 3\phi-\tfrac12\cos6\phi\big)
       +O(\varepsilon^3)
   = \tfrac12\varepsilon^2+O(\varepsilon^3)>0.$$ Thus there are no umbilics in the belt.

On a compact set away from the equator and the poles, the trace-free Hessian of $z^3$ is bounded away from zero. Near each pole use smooth coordinates $(x,y)$, with $r=|w|$. The perturbations $P,Q$ vanish to orders $5,6$, respectively, so their Hessians are $O(r^3),O(r^4)$. The unperturbed trace-free Hessian has norm comparable to $r^2$, by its orthonormal diagonal difference $6z(1-z^2)$. Thus no additional zeros occur near the poles for small $\varepsilon$. At the poles themselves the unperturbed Hessian is scalar by rotational symmetry, and both perturbative Hessians vanish. This leaves exactly the two poles.

# Related work

The lower bound is classical in substance: the existence of an umbilic and the complementary radii at opposite support points are discussed in the monograph of Martini, Montejano and Oliveros (Martini, Montejano, and Oliveros 2019, secs. 11.2–11.3). Our proof of pairing uses the normal involution directly. Support-function constructions for smooth constant-width surfaces occur, for example, in Guilfoyle and Klingenberg (Guilfoyle and Klingenberg 2009, sec. 3). Here the polynomial perturbation attains the lower bound. This does not address the unrestricted Carathéodory problem for convex surfaces without the constant-width hypothesis.

# AI Usage

OpenAI Dot developed the polynomial support function and the equatorial cancellation, and wrote the proof of the sharp count. The construction and the zero exclusion are analytic.

# AI Reviewers

An independent OpenAI reviewer checked the original question, the involution argument without a curvature nondegeneracy assumption, the Hessian calculation and uniform equatorial estimate, and the exclusion of extra umbilics near both poles.





Guilfoyle, Brendan, and Wilhelm Klingenberg. 2009. “On $C^2$-Smooth Surfaces of Constant Width.” *Tbilisi Mathematical Journal* 2: 1–17. <https://doi.org/10.32513/tbilisi/1528768838>.





Martini, Horst, Luis Montejano, and Déborah Oliveros. 2019. “Bodies of Constant Width in Differential Geometry.” In *Bodies of Constant Width: An Introduction to Convex Geometry with Applications*, 247–77. Cham: Birkhäuser/Springer. <https://doi.org/10.1007/978-3-030-03868-7_11>.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.




