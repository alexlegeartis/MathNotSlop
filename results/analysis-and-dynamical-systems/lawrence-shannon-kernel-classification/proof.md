# The original questions

An information function is a function $f:[0,1]\to\mathbb R$ satisfying $f(0)=f(1)$, $f(1/2)=1$, and $$f(x)+(1-x)f\left(\frac{y}{1-x}\right)
 =f(y)+(1-y)f\left(\frac{x}{1-y}\right)$$ for $0\leq x,y<1$, $x+y\leq1$. Write $S(x)=-x\log_2 x-(1-x)\log_2(1-x)$ with the continuous endpoint convention. Lawrence [@lawrence1981] introduced the Shannon kernel $\{x:f(x)=S(x)\}$ for $f\geq0$ and conjectured that these sets are exactly $L\cap[0,1]$ for subfields $L\subset\mathbb R$ relatively algebraically closed in $\mathbb R$, as stated in Gselmann and Maksa [@gselmann2009 p. 242]. The latter paper proves that every kernel is the interval of a subfield closed under positive square roots; it identifies the universal intersection up to algebraic numbers of degree at most three and conjectures the full algebraic criterion on p. 248. Their conjecture was repeated in [@gselmann2014]. In contrast, Brindza and Maksa [@brindza2003 p. 32] conjectured that some globally nonnegative information function differs from $S$ at a real algebraic point in $[0,1]$. Their partial result concerns an inequality restricted to a ring of algebraic integers; it is not a global example.

::: theorem
**Theorem 1**. *Every nonnegative information function is of the form $$f(x)=S(x)+\frac{\|U(x)\|^2}{x(1-x)}\quad(0<x<1),
 \qquad f(0)=f(1)=0,$$ where $U:\mathbb R\to K$ is an additive derivation with values in a real Hilbert space $K$, that is, $$U(xy)=xU(y)+yU(x).$$ Conversely, every such $U$ gives a nonnegative information function.*
:::

# A positive semidefinite cocycle

We start with the following known representation [@gselmann2009 Theorem 2.1], based on Daróczy--Maksa and Lawrence--Mess--Zorzitto [@lawrence1979]: $f\geq0$ is an information function if and only if there is a subadditive $\phi:[0,\infty)\to\mathbb R$ vanishing on nonnegative rationals and satisfying $$\phi(xy)=x\phi(y)+y\phi(x),\qquad
 f(x)=S(x)+\phi(x)+\phi(1-x).$$ The function $\phi$ is positively rationally homogeneous by the product rule, hence rationally convex on the positive half-line.

For fixed real $x$, $g(q)=\phi(1+qx)$ on rational $q$ in its positivity interval has a continuous convex extension, locally Lipschitz. Its product rule gives $$(1-qx)g(q)+(1+qx)g(-q)
 =\phi(1-q^2x^2)=O(q^2),$$ where the last bound uses the local Lipschitz property along the rational line in direction $x^2$. Thus the one-sided derivatives at zero are equal. Denote their common value by $D(x)$. Midpoint convexity of $\phi$ gives $D(x+y)\leq D(x)+D(y)$, using the points $1+2qx$ and $1+2qy$ and taking $q\downarrow0$ rational. The identity $D(-x)=-D(x)$ follows from two-sided differentiation, so the reverse inequality also holds and $D$ is additive. Since $\phi(1+q)=0$, $D(1)=0$.

Expanding the product rule again gives $$g(q)+g(-q)=q^2(2xD(x)-D(x^2))+o(q^2)\geq0.$$ The kernel $A(x,y)=xD(y)+yD(x)-D(xy)$ is therefore positive semidefinite: it is symmetric rational-bilinear, and the diagonal inequality extends to all finite real Gram coefficients by rational approximation. Moreover $$A(xy,z)+z A(x,y)=A(x,yz)+x A(y,z).
\tag{2}$$ This is an immediate expansion of the definition; it is the same cocycle identity as in the known near-derivation representations [@maksa1981] and [@gselmann2009 Theorem 2.2].

# A Hilbert-valued derivation

Let $V(x)$ be a Gram representation in a real Hilbert space with dense real span and $\langle V(x),V(y)\rangle=A(x,y)$. The map $V$ is additive and rationally homogeneous, and $V(1)=0$. On the span define $$T_xV(y)=V(xy)-yV(x).$$ The cocycle (2) implies $$A(xy,z)-yA(x,z)=A(y,xz)-zA(x,y).$$ Thus $T_x$ is symmetric, and well defined: the image of a zero linear combination is orthogonal to all $V(z)$ and belongs to their span, so is zero. Direct expansion shows $T_x$ is additive in $x$, $T_xT_y=T_{xy}$, and $T_q=qI$ for rational $q$. For rational $r<x<s$, $$T_x-rI=T_{\sqrt{x-r}}^2,\qquad
 sI-T_x=T_{\sqrt{s-x}}^2.$$ Both right sides are nonnegative quadratic forms on the common invariant span, by symmetry. Rational squeezing gives $\langle T_x h,h\rangle=x\|h\|^2$ for every $h$ there; polarization implies $T_x=xI$. No operator extension or spectral theorem is needed. We have proved $$\begin{aligned}
 V(xy)&=xV(y)+yV(x),\\
 D(xy)&=xD(y)+yD(x)-\langle V(x),V(y)\rangle .
 \end{aligned}$$

The explicit candidate $$\widetilde\phi(t)=D(t)+\frac{\|V(t)\|^2}{2t}\quad(t>0)$$ has the product rule by cross-term cancellation, is subadditive by convexity of the squared-norm perspective, and vanishes on positive rationals. Its derivative at one along rational lines is $D(x)$. For any $x>0$, let $z_s=1+s(x-1)$ and extend $h(s)=\phi(z_s)$ continuously and convexly from rational $s\in[0,1]$. The product rule and the directional derivative give, for rational interior $s$, $$h'(s)=z_s D((x-1)/z_s)+\frac{x-1}{z_s}h(s).$$ The explicit candidate along this same line is the restriction of a smooth function, since $D(z_s)=sD(x-1)$ and $V(z_s)=sV(x-1)$ for rational $s$. Its derivative obeys the same displayed identity. Consequently the first term on the right has a continuous extension to the full interval, by subtracting the second term from the explicit candidate's derivative. Nearby rational derivatives squeeze the one-sided convex derivatives everywhere in the interior, so the extension solves the same linear ODE. Both have initial value zero, whence $\phi(x)=\widetilde\phi(x)$.

It follows that, for $0<x<1$, $$\phi(x)+\phi(1-x)=\frac{\|V(x)\|^2}{2x(1-x)}$$ since $D(1)=V(1)=0$. Set $U=V/\sqrt2$. Conversely, given any Hilbert-valued derivation $U$, the function $F_U(x)=\|U(x)\|^2/[x(1-x)]$ with zero endpoints satisfies the fundamental equation. Indeed, for $x,y,z>0$ with $x+y+z=1$, the Leibniz rule and $U(x)+U(y)+U(z)=0$ give $$F_U(x)+(1-x) F_U(y/(1-x))
 =\frac{\|U(x)\|^2}x+\frac{\|U(y)\|^2}y+\frac{\|U(z)\|^2}z.$$ The right side is symmetric, and the endpoint cases follow directly from the zero convention. Adding $S$ preserves the equation, nonnegativity and the normalization at $1/2$, since $U$ vanishes on rationals. This proves the theorem.

# The complete classification of Shannon kernels

::: corollary
**Corollary 1**. *The Shannon kernels are exactly $L\cap[0,1]$ where $L$ is a relatively algebraically closed subfield of $\mathbb R$. Their universal intersection is $\overline{\mathbb Q}\cap\mathbb R\cap[0,1]$.*
:::

::: proof
*Proof.* For the function in the theorem the kernel is $\ker U\cap[0,1]$. The derivation identities show that $\ker U$ is a subfield. If $x$ is algebraic over it, differentiate the minimal polynomial of $x$; separability in characteristic zero gives $U(x)=0$. Thus this field is relatively algebraically closed in $\mathbb R$.

Conversely let $L\subset\mathbb R$ be relatively algebraically closed and choose a transcendence basis $\mathcal T$ of $\mathbb R$ over $L$. The partial derivations $\partial_t$ on $L(\mathcal T)$ uniquely extend through its algebraic extension $\mathbb R$ by differentiating minimal polynomials. Define $U(x)=(\partial_t x)_{t\in\mathcal T}\in\ell^2(\mathcal T)$. For every $x$ only finitely many coordinates are nonzero, because $x$ is algebraic over a field generated by finitely many basis elements. This is a Hilbert-valued derivation. Its common constants are precisely the elements algebraic over $L$: if $x$ is transcendental over $L$, extend $\{x\}$ to another transcendence basis and obtain an $L$-derivation $\delta$ with $\delta x=1$. If all $\partial_t x$ vanished, implicit differentiation of a separable polynomial of $x$ over a finite transcendence subfield would give $\delta x=\sum_t(\partial_t x)\delta t=0$, a contradiction. Relative algebraic closedness therefore gives $\ker U=L$. Taking $L$ to be the field of real algebraic numbers proves the intersection assertion. ◻
:::

The two original questions are thus answered, including a refutation of the opposite algebraic-point conjecture. The known scalar-derivation examples and the earlier near-derivation/cocycle representations are credited. The contribution is necessity of the Hilbert-valued derivation form and exact kernel realization. Targeted literature and catalogue checks, including the official 83,799-entry Left to Solve export, found no exact matching classification. No exhaustive novelty claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot autonomously derived the cocycle argument, full classification, and kernel construction; checked the 2003 and 2009 primary sources and priority.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI mathematical review checked the known representation, derivative and Gram argument, derivation reconstruction, and field classification. No claim of external peer review or formal verification.
