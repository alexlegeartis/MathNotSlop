# The question

The third question in Alfonseca’s contribution to the 2007 AIM workshop (Alfonseca 2007, 3, §A.1) asks whether, in dimensions five and higher, there are zonoids with a symmetric facet whose polars are also zonoids. Lonke (Lonke 1997) constructed such examples in dimensions three and four; in any dimension at least three, his theorem rules out proper faces other than vertices and facets for a zonoid with zonoid polar.



**Theorem 1**. *For every $n\ge2$ there is an origin-symmetric zonoid $K\subset\mathbf R^n$ with a round disk facet such that $K^\circ$ is also a zonoid.*



# A single latitude

First let $n=2\alpha+4$ with integer $\alpha\ge0$. Write $(x,z)\in\mathbf R^{n-1}\times\mathbf R$. Let $\omega$ be uniform on $S^{n-2}$, with first coordinate $W$ of density $c_n(1-w^2)^\alpha$ on $(-1,1)$. Define $P$ by $$h_P(x,z)=\gamma\,\mathbb E|z+\langle\omega,x\rangle|,
 \qquad \gamma=(2c_n)^{-1}.$$ It is a full-dimensional zonoid, since this is an average of centered segment supports and is positive in every nonzero direction. Set $K=P^\circ=\{h_P\le1\}$. The inequality $h_P(x,z)\ge\gamma|z|$ has equality precisely for $|x|\le|z|$: otherwise the integrand before taking the absolute value has both signs on sets of positive measure. Hence the top facet of $K$ is the disk at $z=\gamma^{-1}$ with radius $\gamma^{-1}$. It remains to show that $K$ is a zonoid.

Write $f(t)=h_P(e_1,t)$ and $g(s)=h_K(e_1,s)$. The density gives $f''(t)=(1-t^2)^\alpha$ for $0<t<1$, while $f(t)=\gamma
t$ for $t\ge1$. Also $f'(0)=0$ and $f(1)=f'(1)=\gamma$. Put $A=f-t f'$. For $0\le t<1$, the normal to $h_P=1$ at $(e_1,t)/f$ is $(A e_1,f')$. Thus the support of $K$ in direction $(e_1,s)$ is $$s=f'/A,\qquad g(s)=\frac{1+s t}{f}.$$ Here $A(1)=0$, $A'=-t f''$, and $s'=f f''/A^2>0$; the parameter $s$ runs from zero to infinity. Differentiation using its inverse gives $$g'=\frac{t}{f},\qquad g-sg'=\frac1f,\qquad
 g''=\frac{A^3}{f^3 f''}.$$

# Positive derivatives in the polar profile

Put $v=1-t^2$, $F(v)=f(t)$, $\nu=2\alpha+3$, and $$B(v)=\int_0^1(1-u^2+v u^2)^\alpha\,du .$$ Then $f'=tB(v)$, $F'(v)=-B(v)/2$, $A=v^{\alpha+1}/(2\alpha+2)$, and $F,B>0$ on $0<v\le1$. The polynomial $B$ has degree $\alpha$ and nonnegative coefficients. With $X=s^2$ and $Q(X)=g''(\sqrt X)$ we have $$Q(X)=c\,v^\nu F^{-3},
 \qquad -\frac{d}{dX}=c\,\frac{v^\nu}{F B}\frac{d}{dv},
 \qquad c=(2\alpha+2)^{-3}.$$ Indeed $dv/dX=-t/(s s')=-A^3/(f B f'')$. At $s=0$ the formulas extend by the odd analytic inverse $t=t(s)$, whose derivative is nonzero at zero.

Consider nonnegative sums of functions $v^m R(v)/(B^jF^k)$, with $R$ a polynomial with nonnegative coefficients, $j,k\ge0$, and $m\ge \alpha j$. The derivative operator $v^\nu(FB)^{-1}d/dv$ preserves these sums. In the derivative, group $v^m B^{-j}$ as one factor; this gives the polynomial $mB-jvB'$, with nonnegative coefficients. Differentiating $R$ or $F^{-k}$ gives a nonnegative numerator $R'$ or $kB/2$, respectively. In each term the exponent $m$ increases by at least $\nu-1=2\alpha+2$, and $j$ increases by at most two, so $m\ge\alpha j$ persists. Since $v^\nu F^{-3}$ starts in this cone, $(-1)^jQ^{(j)}\ge0$ for every $j$. Moreover $Q(X)\to0$ as $X\to\infty$, because $v\to0$ and $F(0)=\gamma$.

# Positive segment representation

Write $Q_j=(-1)^j Q^{(j)}$. These functions are nonnegative and nonincreasing; all tend to zero at infinity. For $j\ge1$, a positive limit of $Q_j$ would force $Q_{j-1}'=-Q_j$ to take $Q_{j-1}$ below zero. Repeated integration gives $$Q(X)=\frac1{\alpha!}\int_X^\infty (Y-X)^\alpha Q_{\alpha+1}(Y)\,dY.$$ Let $g_Y(s)=\mathbb E|s+\sqrt Y W|$, $Y>0$. Its second derivative is $2c_nY^{-1/2}(1-s^2/Y)^\alpha$ for $0<s<\sqrt Y$ and zero above. Thus $$g''(s)=\int g_Y''(s)\,d\lambda(Y),\qquad
 d\lambda(Y)=\frac{Y^{\alpha+1/2} Q_{\alpha+1}(Y)}{2c_n\alpha!}\,dY .$$ This is a nonnegative measure. Since $g_Y'$ starts at zero and $g_Y(s)=s$ for $s\ge\sqrt Y$, integrating the kernels and their first moments gives $1$ and $g_Y(0)$, respectively. By Tonelli and the exact formulas for $g'$ and $g-sg'$, $$\int d\lambda=\gamma^{-1},\qquad
 \int g_Y(0)\,d\lambda=g(0)-\gamma^{-1}.$$ In particular $\int\sqrt Y\,d\lambda<\infty$. Integrating the second derivatives from zero with vanishing initial slope and using these constants gives the support representation $$h_K(x,z)=\gamma^{-1}|x|+
     \int_0^\infty \mathbb E|z+\sqrt Y\langle\omega,x\rangle|\,
          d\lambda(Y).$$ The representation extends continuously to $x=0$. The first term is an equatorial Euclidean disk support (a zonoid), and the rest is a positive finite-first-moment integral of centered segment supports. This proves that $K$ is a zonoid.

#### Odd dimensions.

Take an axial hyperplane $H$ of the next even-dimensional example. The two bodies are reflection invariant in $H$; each section equals its orthogonal projection by averaging reflected points, and hence is a zonoid. The sections are polar in $H$: restricting $h_P$ to $H$ gives the support of $\operatorname{proj}_H P=P\cap H$. The disk facet cuts down to a codimension-one disk in $H$. Dimension two follows by the same projection argument, or from the planar zonoid theorem.

# Related work and scope

Ryabogin and Zvavitch (Ryabogin and Zvavitch 2026) use the polar slope reparametrization and complete monotonicity for a Gaussian zonoid and its polar to answer the adjacent AIM Banach–Mazur question. Their Lemma 4.1 turns complete monotonicity and a nonnegative intercept into a zonoid representation; our direct finite-dimensional inversion gives the same implication. Their apparently flat pole is explicitly a singleton, not a facet. Lonke’s rotational-norm criterion (Lonke 2026) likewise characterizes complete monotonicity for profiles lifting to zonoids in all dimensions. Here the single-latitude profile and the positive-coefficient derivative argument produce an actual facet. We do not claim new answers to the other AIM questions or absolute priority.

# AI Usage

OpenAI Dot developed the single-latitude construction and the positive-coefficient proof, checked the exact workshop question and adjacent literature, and drafted the note. No computer certificate or formal proof language is used.

# AI Reviewers

An independent OpenAI reviewer checked the polar slope and derivatives, invariance of the positive polynomial cone, positive cosine inversion and its moments, and projection to odd dimensions.





Alfonseca, María Ángeles. 2007. “Participant Contribution, Section a.1.” Fourier analytic methods in convex geometry, American Institute of Mathematics workshop, August 20–24, p. 3. <https://www.aimath.org/~aimath/WWN/fourierconvex/fourierconvex.pdf#page=3>.





Lonke, Yossi. 1997. “On Zonoids Whose Polars Are Zonoids.” *Israel Journal of Mathematics* 102: 1–12. <https://doi.org/10.1007/BF02773792>.





———. 2026. “On Rotationally Symmetric Norms.” arXiv:2609.14554. <https://arxiv.org/abs/2609.14554>.





Ryabogin, Dmitry, and Artem Zvavitch. 2026. “Zonoids Whose Polars Are Zonoids: The Banach–Mazur Distance Need Not Tend to One.” arXiv:2609.10852. <https://arxiv.org/abs/2609.10852>.




