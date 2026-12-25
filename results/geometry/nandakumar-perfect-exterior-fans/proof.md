# Perfect exterior fans with arbitrarily many dissimilar pieces

Original question: [Nandakumar (2012)](https://arxiv.org/pdf/1208.6508v1#page=7).

## The historical questions

Nandakumar Nandakumar (2012), Section 4, pp. 7–8, asks in Question 3 about a finite universal bound on the number of equal-area, equal-perimeter pieces made by a fan with finite exterior origin. The second clause of Question 4 asks for every $n$ whether a perfectly fair fan can yield pairwise dissimilar pieces. We address those two clauses, not the first clause of Question 4 on universally bad shapes.

#### Theorem.

For every integer $n\ge2$ there is a convex polygon of positive area cut by $n-1$ rays from one strictly exterior point into $n$ convex quadrilaterals, all with equal area and equal perimeter and pairwise nonsimilar.

## Analytic construction

Fix constants $a,L>0$, set $C=L(2a+L)$ and $u_i=i/n$. For small positive $\varepsilon$ let $\theta_i=\varepsilon t_i$ and $t_0=0,t_n=1$. The unknowns are $t_1,\ldots,t_{n-1}$ and $q_1,\ldots,q_n$ with $q_0=0$. Define $$e_i=(\cos\theta_i,\sin\theta_i),\quad
 r_i=a\sec\theta_i,\quad d_i=L+\varepsilon q_i,\quad R_i=r_i+d_i.$$ The inner vertices $A_i=r_ie_i=(a,a\tan\theta_i)$ lie on a line; outer vertices are $B_i=R_ie_i$. The quadrilateral $A_iB_iB_{i+1}A_{i+1}$ has signed area and perimeter $$\begin{aligned}
 V_i&=\tfrac12\sin(\theta_{i+1}-\theta_i)(R_iR_{i+1}-r_ir_{i+1}),\\
 p_i&=d_i+d_{i+1}+|A_{i+1}-A_i|+|B_{i+1}-B_i|.
\end{aligned}$$ Solve the $n-1$ equations $(V_i-V_{n-1})/\varepsilon=0$ and the $n$ equations $$q_i+q_{i+1}+\left|\frac{A_{i+1}-A_i}{\varepsilon}\right|
 +\left|\frac{B_{i+1}-B_i}{\varepsilon}\right|=\frac{2a+L}{n}.$$ At $\varepsilon=0$, all divided differences have analytic extensions because the coordinate differences vanish identically there. At $t_i=u_i,q_i=0$, the scaled chords are nonzero, so their Euclidean norms are analytic locally. The first equations become equality of $C(t_{i+1}-t_i)/2$; the second left sides become $$q_i+q_{i+1}+a\Delta t_i+
 \sqrt{(\Delta q_i)^2+(a+L)^2(\Delta t_i)^2}.$$ The baseline $t=u,q=0$ solves these equations. In the linearization the area equations force all increments of $\delta t_i$ equal and hence zero because the endpoints are fixed. The perimeter equations then give $\delta q_i+\delta q_{i+1}=0$, so $\delta q_0=0$ implies all are zero. The square Jacobian is invertible. The real-analytic implicit function theorem supplies $t_i(\varepsilon),q_i(\varepsilon)$.

At the fixed baseline the partial derivatives of the residuals with respect to $\varepsilon$ at zero vanish: the area divided by $\varepsilon$ is even, and in each scaled chord the horizontal component is odd and the vertical component even, so its norm is even. Differentiating the implicit equations gives $t_i'(0)=q_i'(0)=0$. Thus for constants $w_i$ we have $$t_i=u_i+\varepsilon^2w_i+O(\varepsilon^3),\qquad d_i=L+O(\varepsilon^3).$$

## Convexity and dissimilarity

The $\theta_i$ are strictly increasing for sufficiently small positive $\varepsilon$. Under the affine coordinate change $$(x,y)\mapsto ((x-a-L)/\varepsilon^2,y/\varepsilon),$$ the $B_i$ converge to $(-Lu_i^2/2,(a+L)u_i)$, points on a strictly concave graph of the horizontal coordinate against the vertical coordinate. Every consecutive outer edge therefore supports the other outer vertices strictly to its left for sufficiently small $\varepsilon$. The transformed inner vertices tend horizontally to $-\infty$ with bounded vertical coordinates, so are also strictly to the left of these supporting edges. The line $x=a$ and the first and last rays supply the other supporting edges of the convex polygon. Its boundary is $A_0B_0B_1\cdots B_nA_nA_0$, and each successive angular sector cuts out precisely the desired quadrilateral. The origin is outside since $x\ge a>0$. The solved equations enforce exact equality of areas and full perimeters.

Write $m_i=(u_i+u_{i+1})/2$. Expanding the area formula yields $$V_i=\frac{\varepsilon C}{2n}
 +\varepsilon^3\left[\frac C2\left(\Delta w_i-\frac1{6n^3}\right)
 +\frac{aL}{4n}(u_i^2+u_{i+1}^2)\right]+O(\varepsilon^4).$$ Consequently equal areas imply $$\Delta w_i-\Delta w_j=-\frac{aL}{nC}(m_i^2-m_j^2).$$ The inner edge lengths are $s_i=a(\tan\theta_{i+1}-\tan\theta_i)$. Using the cubic Taylor coefficient of the tangent and $u_{i+1}^3-u_i^3=3m_i^2/n+1/(4n^3)$ gives $$s_i-s_j=\frac{a(a+L)}{n(2a+L)}\varepsilon^3(m_i^2-m_j^2)
 +O(\varepsilon^4).$$ Since the $m_i^2$ are pairwise distinct, all $s_i$ differ for sufficiently small $\varepsilon$. Each is the unique shortest edge of its quadrilateral: inner chords are asymptotic to $a\varepsilon/n$, outer chords to $(a+L)\varepsilon/n$, and radial sides tend to $L$. Equal positive areas would force any similarity to have scale one, whereas the shortest edges differ. Thus the quadrilaterals are pairwise nonsimilar. The theorem follows.

The host depends on $n$; we do not claim one fixed host works for all $n$. Scaling realizes any specified positive host area. The motivating assertion about impossibility of equal-length radial chords in Question 3 is also false: the curved wedge swept by segments from $a\sec\theta\,e(\theta)$ to $(a\sec\theta+L)e(\theta)$ for $0\le\theta\le\varepsilon$ is convex for sufficiently small $\varepsilon$, as its outer graph $x=a+L\cos\theta$, $y=a\tan\theta+L\sin\theta$ is strictly concave in $y$ near zero. Every intersecting ray has length $L$ inside this wedge. The polygon construction above ensures exact finite fair pieces.

## AI Usage

OpenAI Dot selected and screened the historical questions and developed the implicit perturbation, convexity argument, and distinctness expansion.

## AI Reviewers

The root independently checked the primary Questions 3 and 4, the invertible Jacobian, convexity and area and shortest-edge Taylor coefficients. No human peer review or formal verification is claimed.

Bibliographic details and citations are in the [TeX source](note.tex) and [references](refs.bib).
