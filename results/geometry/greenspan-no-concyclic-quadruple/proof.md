# The question

Problem B2 of Croft, Falconer, and Guy (Croft, Falconer, and Guy 1991, 52) attributes to Greenspan the question whether every simple closed curve in space has four concyclic or three collinear points.

> “Greenspan asks whether $C$ must contain either four concyclic points or three collinear points”. *Croft, Falconer and Guy (Croft, Falconer, and Guy 1991, 52, B2).*

Their citation identifies Problem 4774 in the February 1958 *American Mathematical Monthly* (Greenspan 1958); the question here is the documented B2 formulation. Points in a triple or quadruple must be distinct. The adjacent questions about parallelograms and square-like quadrilaterals are not considered.



**Theorem 1**. *For $0<b<1$ and $a=\sqrt{1-b^2}$, let $$G_b(t)=\frac{(a\cos t,\ a\sin t,\ b\sin 2t)}{1-b\cos 2t},
 \qquad t\in\mathbb R/2\pi\mathbb Z.$$ Every $G_b$ is an analytic unknotted embedded circle in $\mathbb R^3$. It has no four concyclic points, and it has no three collinear points if and only if $b\le1/3$. In particular, $b=1/4$ answers Greenspan’s question negatively.*



# The two exclusions

Identify $\mathbb R^4=\mathbb C^2$. The curve $p(t)=(a e^{it},b e^{2it})$ is an analytic embedding on the unit $3$-sphere, and $G_b$ is its stereographic projection from $P=(0,1)$, which does not lie on it. In real coordinates $(w,s)=(\operatorname{Re}u,\operatorname{Im}u,\operatorname{Im}v,\operatorname{Re}v)$ for $(u,v)\in\mathbb C^2$, the projection is $x=w/(1-s)$.

An ordinary circle in the target can be written as $n\cdot x=d$, $|x-c|^2=R^2$, with $n\ne0$ and $c$ the center. Its inverse image satisfies two affine equations: $$\begin{aligned}
 n\cdot w-d(1-s)&=0,\\
 1+s-2c\cdot w+(|c|^2-R^2)(1-s)&=0 .
\end{aligned}$$ For the second, use $|w|^2=(1-s)(1+s)$. The equations are independent: the first is nonzero and vanishes at $P$, whereas the second has value $2$ there. Thus the inverse image lies in an affine $2$-plane. Likewise, a line in the target lies in two independent affine planes, and pulling back their equations gives an affine $2$-plane through $P$.

Now suppose four distinct lifted curve points were affinely dependent, with real coefficients $c_j$ in an affine dependence. For $z_j=e^{it_j}$ the affine dependence gives $\sum_j c_j z_j^k=0$ for $k=0,1,2$ and, by conjugation, also for $k=-1$. The Vandermonde matrix at the distinct $z_j$ annihilates the vector $(c_j z_j^{-1})_{j=1}^4$. It is invertible, so all $c_j$ vanish. No affine $2$-plane contains four distinct lifted curve points, and no circle contains four points of $G_b$.

If three points of $G_b$ lie on a line, their lifts and $P$ lie in an affine $2$-plane. Three distinct points on a sphere are not collinear, so $P=\sum_{j=1}^3 c_jp(t_j)$ for real affine coefficients. With $m_k=\sum_j c_jz_j^k$ this means $$m_0=1,\qquad m_1=m_{-1}=0,\qquad m_2=1/b .$$ Let $e_1,e_2,e_3$ be the elementary symmetric functions of the three $z_j$. Divide their monic cubic by $z_j$, evaluate at each root, and average with the coefficients $c_j$. This gives $$m_2-e_1m_1+e_2m_0-e_3m_{-1}=0,\qquad \frac1b=-e_2 .$$ But $|e_2|=|z_1+z_2+z_3|<3$ for distinct unit complex numbers. This rules out a collinear triple when $b\le1/3$.

# Sharp parameter range and unknot

If $1/3<b<1$, put $c=(1/b-1)/2\in(0,1)$, $\theta=\arccos c$, and take $t=\pi/2,\pi/2-\theta,\pi/2+\theta$. Their second coordinates agree, since $$\frac{c}{1+b(2c^2-1)}=\frac{1}{1+b}.$$ The two off-center points have opposite first and third coordinates, and the central point has first and third coordinates zero. It is the midpoint of the other two, so this is a collinear triple.

For every $b<1$ the first two coordinates of $G_b$ form a smooth simple polar oval, with positive radius. Thus the curve is a graph of a smooth height over an embedded planar circle. Extending the height smoothly to the plane and subtracting it continuously in the vertical direction gives an ambient isotopy to that planar circle.

# Related Work

Lin and Swanepoel use the classical stereographic method in their study of ordinary hyperspheres of finite point sets (Lin and Swanepoel 2021); Purdy and Smith work with finite point sets under related general-position conditions (Purdy and Smith 2010). Those results concern incidence counts on finite sets rather than the two simultaneous exclusions on an entire embedded closed curve. The construction above uses this classical projection with a two-harmonic lift; the affine dependence obstructions are explicit.

# AI Usage

OpenAI Dot selected the two-harmonic lift and derived the Vandermonde and cubic-moment exclusions, including the exact parameter threshold.

# AI Reviewers

An independent OpenAI reviewer checked the stereographic equations, both incidence exclusions, the sharp threshold example and unknot, and the original question’s documented scope.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Problem Books in Mathematics. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Greenspan, Donald. 1958. “Problem 4774.” American Mathematical Monthly 65(2), p. 125, Problems for Solution: 4773–4777. <https://doi.org/10.2307/2308900>.





Lin, Aaron, and Konrad Swanepoel. 2021. “Ordinary Hyperspheres and Spherical Curves.” *Advances in Geometry* 21: 15–22. <https://doi.org/10.1515/advgeom-2020-0031>.





Purdy, George B., and Justin W. Smith. 2010. “Lines, Circles, Planes and Spheres.” *Discrete & Computational Geometry* 44 (4): 860–82. <https://doi.org/10.1007/s00454-010-9270-3>.




