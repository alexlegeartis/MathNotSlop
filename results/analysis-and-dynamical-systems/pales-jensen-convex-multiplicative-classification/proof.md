# The original problem and the result

In the 2014 meeting report, Páles [@pales2014 pp. 111--113, Problem 1] proved that a nonzero multiplicative $m:\mathbb R_+\to\mathbb R$ is Jensen-convex if and only if there is an additive $a:\mathbb R\to\mathbb R$ satisfying $$m(t)\geq 1+a(t-1) \quad(t>0).
\tag{1}$$ He asked to classify all such pairs and whether $a$ and $m$ mutually determine each other. The classification question was repeated by Maksa and Páles [@maksa2015 after Theorem 5]. Maksa's 1992 construction, based on an additive Leibniz derivation, and the sufficient construction using a subadditive function satisfying a Leibniz identity in the 2014 report are prior.

::: theorem
**Theorem 1**. *Let $(a,m)$ satisfy (1) with $m$ nonzero and multiplicative and $a$ additive. Put $p=a(1)$. Then $p\leq 0$ or $p\geq1$. If $p\leq0$, necessarily $a(x)=px$ and $m(t)=t^p$. If $p\geq1$, write $a=pb$ and $m=M^p$. All possible $(b,M)$ are of one of the following forms.*

1.  *For a unital field embedding $\sigma:\mathbb R\to\mathbb C$ and $c\geq0$, $$b(x)=(1+c)\operatorname{Re}\sigma(x)-cx, \qquad
     M(t)=t^{-c}|\sigma(t)|^{1+c}.$$*

2.  *For a real Hilbert space $K$, an additive map $U:\mathbb R\to K$, and an additive $D:\mathbb R\to\mathbb R$ satisfying $$\begin{aligned}
     U(xy)&=xU(y)+yU(x),\\
     D(xy)&=xD(y)+yD(x)-\tfrac12\langle U(x),U(y)\rangle,
     \end{aligned}$$ one has $$b(x)=x+D(x),\qquad
     M(t)=t\exp\!\left(\frac{D(t)}t+\frac14\left\|\frac{U(t)}t\right\|^2\right).$$*

*Conversely, every displayed pair satisfies (1). The function $a$ determines $m$ uniquely and $m$ determines $a$ uniquely. The auxiliary parameters need not be unique.*
:::

The ordinary derivation construction is recovered by taking $U=0$. New forms are possible: for an additive derivation $\delta$ and $k\geq0$, take $U=2\sqrt k\,\delta$ and $D=-k\delta\circ\delta$. Nonreal field embeddings exist by mapping a transcendence-basis element to itself plus $i$, fixing the other basis elements, and extending into the algebraically closed field $\mathbb C$.

# Normalization and a positive semidefinite kernel

Since $m$ is nonzero and multiplicative, $m(1)=1$ and $m(t)=m(\sqrt t)^2>0$. For positive rational $q$ the inequality and its inverse sandwich $m(q)$ near $q=1$ between $1+p(q-1)$ and $1/[1+p(q^{-1}-1)]$. Hence the multiplicative restriction to $\mathbb Q_+$ is continuous, extends to a continuous multiplicative function on $\mathbb R_+$, and has the form $q^r$. Tangency of the two bounds gives $r=p$, and the tangent inequality forces $p\leq0$ or $p\geq1$.

For $t>0$ and positive rational $q$, (1) gives $$q^p m(t)\geq1-p+q a(t).$$ If $p\leq0$, taking $q\to\infty$ gives $a(t)\leq0$, so $a$ is monotone and $a(x)=px$. Taking $q\to1/t$ gives $m(t)\geq t^p$, with equality by inversion. Assume henceforth $p\geq1$ and set $M=m^{1/p}$ and $b=a/p$. Taking rational $q\to1/M(t)$ gives $M(t)\geq b(t)$. Conversely $M(t)\geq b(t)$ implies (1) by the tangent inequality for the power $p$. Also $M(q)=q$ on positive rationals, $b(1)=1$, and $$M(x)+M(y)=M(x+y)
 [M(x/(x+y))+M(y/(x+y))]\geq M(x+y)$$ for $x,y>0$. Thus $M$ is subadditive and rationally homogeneous.

For fixed $x\in\mathbb R$ the function $f(s)=M(1+sx)$ on the rationals in its positivity interval is rationally convex; it extends uniquely to a continuous convex function there, locally Lipschitz. The support $b$ gives $f(s)\geq1+s b(x)$. The identity $f(s)f(-s)=M(1-s^2x^2)=1+O(s^2)$ for rational $s$ shows the right and left derivatives at zero agree; the support gives $f'(0)=b(x)$. This in particular recovers $b$ from $M$ uniquely. Expanding the product again with the derivative at zero along $x^2$ yields $$f(s)+f(-s)-2=s^2\big(b(x)^2-b(x^2)\big)+o(s^2)\geq0.$$ Consequently the symmetric rational-bilinear kernel $$B(x,y)=b(x)b(y)-b(xy)$$ is positive semidefinite: its quadratic form for rational coefficients is nonnegative by the diagonal inequality, then for real coefficients by density.

# A bounded field representation of index one

Construct Gram vectors $u_x$ in a real Hilbert space $H_-$ with dense real span and $\langle u_x,u_y\rangle=B(x,y)$. Set $H=\mathbb Re\oplus H_-$, $\|e\|=1$, $j(x)=b(x)e+u_x$, with the indefinite form $$[re+u,se+v]=rs-\langle u,v\rangle.$$ Then $j(1)=e$, $[j(x),j(y)]=b(xy)$. Define $T_xj(y)=j(xy)$ and extend linearly on the real span of $j(y)$. This is well defined: the image of any zero linear combination is orthogonal in $[\cdot,\cdot]$ to all $j(z)$, hence zero. It is selfadjoint with respect to $[\cdot,\cdot]$. Additivity, multiplicativity, $T_1=I$ and $T_q=qI$ for rational $q$ follow on this invariant dense span.

Each $T_x$ is bounded. For $v$ in the span orthogonal to $e$, choose rational $r<x<s$, $z=\sqrt{x-r}$ and $w=\sqrt{s-x}$. Then $$[T_xv,v]=-r\|v\|^2+[T_zv,T_zv]
 \leq(-r+\|u_z\|^2)\|v\|^2,$$ using $[h,h]\leq|[h,e]|^2$ and selfadjointness. The identity $T_x=sI-T_w^2$ gives the analogous lower bound $(-s-\|u_w\|^2)\|v\|^2$. Polarization bounds the symmetric compression to $H_-$, and the off-diagonal part is determined by $T_xe=j(x)$. Thus the operators extend to all of $H$, with block matrix $$T_x=\begin{pmatrix} b(x)&-u_x^*\\u_x&A_x\end{pmatrix},$$ where $A_x$ is bounded selfadjoint in the usual Hilbert sense. All field identities continue to hold. We use complexifications when speaking of nonreal spectrum.

::: lemma
**Lemma 1**. *A bounded operator selfadjoint for the above index-one form has a nonnegative eigenvector in the complexification; if its spectrum is real it has a real nonnegative eigenvector.*
:::

::: proof
*Proof.* Compress to $\mathbb Ce\oplus F$ for finite-dimensional negative complex subspaces $F$ which are complexifications of real subspaces. Every finite-dimensional compression has a nonnegative eigenvector. A nonreal eigenvalue has a neutral eigenvector; if the spectrum is real and a Jordan chain is nontrivial, its first vector is neutral by selfadjointness. Otherwise the eigenspaces are mutually orthogonal for the form and span the space, so not all can be negative. Normalize the $e$-component to one; the negative component has norm at most one. The eigenvalues are bounded by the operator norm. Along the directed family of finite $F$, take a weakly convergent subnet of eigenvectors and a convergent subnet of eigenvalues. Orthogonal projections onto $\mathbb Ce\oplus F$ converge strongly to the identity. Passing to the limit in the compression eigenvector equations gives an eigenvector with $e$-component one and negative norm at most one. If its eigenvalue is real, take its real part. ◻
:::

On any common invariant negative Hilbert summand, or on a negative Hilbert quotient with the induced action, each $T_y$ acts as $yI$: the action is selfadjoint, positivity for $y>0$ follows by taking a square root in the field, and rational comparisons squeeze the operator between rational multiples of the identity. Any nonreal spectral point of $T_x$ is an eigenvalue, since the negative selfadjoint block $A_x$ has real spectrum and the scalar Schur complement characterizes invertibility off the real axis.

# Nonreal spectrum: the complex-embedding case

Suppose $T_x$ has a nonreal eigenvalue $\lambda$ with eigenvector $v$. Its eigenspace is totally neutral and therefore one-dimensional; every commuting $T_y$ preserves it. The eigenvectors $v$ and $\overline v$ are independent and cannot be orthogonal (a totally neutral subspace has dimension at most one). Hence the real space $W=\operatorname{span}_{\mathbb R}(\operatorname{Re}v,\operatorname{Im}v)$ is nondegenerate of signature $(1,1)$. It and its negative orthogonal complement are invariant for the family. On $W$ the operators commute with a nonreal $2\times2$ block, so they act by complex multiplication through a unital field embedding $\sigma$. On $W^\perp$ they are $yI$.

Write $e=e_W+e_N$, with $c=\|e_N\|_-^2\geq0$. Since $[e_W,e_W]=1+c$ and $b(y)=[T_ye,e]$, for a real constant $\nu$, $$b(y)=(1+c)\operatorname{Re}\sigma(y)+\nu\operatorname{Im}\sigma(y)-cy.$$

Let $x>0$, initially with $\sigma(x)$ not on the negative real axis. Put $z_s=1+s(x-1)$. The function $g(s)=M(z_s)$ on rational $s\in[0,1]$ has a continuous convex extension. Multiplicativity and the directional derivative already proved show, for rational interior $s$, $$g'(s)=g(s)b((x-1)/z_s).$$ The coefficient extends continuously to $[0,1]$: use the displayed formula for $b$, replacing $\sigma(z_s)$ by $1+s(\sigma(x)-1)$, a nonzero quantity. Convex secant slopes squeeze the one-sided derivatives at every interior $s$ by the nearby rational derivatives. Thus the extension satisfies the same differential equation throughout. Integrating from $g(0)=1$ gives $$M(x)=x^{-c}|\sigma(x)|^{1+c}\exp(\nu\operatorname{Arg}\sigma(x)),$$ where the argument is principal. Choose $t$ with $\sigma(t)$ nonreal. The map from rational triples $(q_0,q_1,q_2)$ to $$(q_0+q_1t+q_2t^2,\ q_0+q_1\sigma(t)+q_2\sigma(t)^2)$$ has dense image in $\mathbb R\times\mathbb C$ by invertibility of the real Vandermonde map at the distinct points $t,\sigma(t),\overline{\sigma(t)}$. Hence choose $y>0$ with $\theta=\operatorname{Arg}\sigma(y)\in(\pi/2,\pi)$. Applying multiplicativity at $y^2$, whose principal argument is $2\theta-2\pi$, forces $\exp(-2\pi\nu)=1$, so $\nu=0$. For $x$ with negative real $\sigma(x)$ the formula then follows by multiplying $x$ by this $y$. This is family I. Its sufficiency follows from multiplicativity and $$t\left(|\sigma(t)|/t\right)^{1+c}
 \geq(1+c)|\sigma(t)|-ct\geq b(t).$$

# Real spectrum: the derivation case

Assume every $T_y$ has real spectrum. If all $T_y=yI$, then $b$ is the identity and the preceding rational-line differential equation gives $M(t)=t$. Otherwise choose $T_x\ne xI$. It has no positive-norm eigenvector. Indeed, the corresponding real eigenspace $W$ at $\lambda$ would be closed and nondegenerate (split off the positive line and its uniformly negative orthogonal complement). Both $W$ and the negative $W^\perp$ are invariant under all commuting operators. On $W^\perp$ every $T_y=yI$. On $W$, for rationals $r<x<s$, the invariant square roots $T_{\sqrt{x-r}}$ and $T_{\sqrt{s-x}}$ square respectively to $(\lambda-r)I,(s-\lambda)I$. A negative scalar square would force nonreal spectrum on the invariant summand, contradicting the hypothesis. Thus $r\leq\lambda\leq s$, so $\lambda=x$; it follows that $T_x=xI$, a contradiction.

The lemma supplies a real neutral eigenvector $v$. Its eigenspace $E$ is contained in $v^\perp$ (otherwise a linear combination would be positive); the radical of $E$ is the neutral line $L=\mathbb Rv$. Every $T_y$ preserves $E$ and $L$. The action on $L$ is a real field homomorphism, hence the identity by order and rational comparison. On the negative Hilbert quotient $L^\perp/L$ it is likewise $T_y=yI$. Thus $N_y=T_y-yI$ lowers the flag $$H\longrightarrow L^\perp\longrightarrow L\longrightarrow0.$$ Normalize $[v,e]=1/\sqrt2$ and put $w=\sqrt2e-v$. Then $v,w$ are neutral, $[v,w]=1$, and $e=(v+w)/\sqrt2$. The orthogonal complement $K$ of their span carries the Hilbert inner product $-[\cdot,\cdot]$. Write the selfadjoint $N_x$ in this decomposition: $$N_xv=0,\qquad N_xw=U(x)+d_xv,\qquad
 N_x k=-\langle k,U(x)\rangle v\quad(k\in K).$$ Additivity and $N_{xy}=xN_y+yN_x+N_xN_y$ give $$\begin{aligned}
 U(xy)&=xU(y)+yU(x),\\
 d_{xy}&=xd_y+yd_x-\langle U(x),U(y)\rangle .
 \end{aligned}$$ Since $b(x)=[T_xe,e]=x+d_x/2$, put $D(x)=d_x/2$. The resulting functions satisfy the identities in family II.

Define $\widetilde M(t)=t\exp(D(t)/t+\|U(t)/t\|^2/4)$. Direct substitution into $D(xy)$ and $U(xy)$ cancels the cross terms and proves multiplicativity. Also $\widetilde M(t)\geq t+D(t)=b(t)$ by the exponential tangent inequality. The same normalization therefore makes it subadditive and rationally homogeneous. Along rational $s$ the explicit function $\widetilde M(1+s(x-1))$ is the restriction of a smooth positive real function because $D,U$ are additive and vanish at one. Its log derivative at rational $s$ is $b((x-1)/z_s)$ by the earlier directional derivative lemma. Consequently that coefficient has a continuous extension, and the original convex extension of $M(z_s)$ solves the same differential equation, with initial value one. It equals $\widetilde M(z_s)$ and in particular $M(x)=\widetilde M(x)$. This proves necessity and sufficiency.

# Mutual determination and scope

We have already recovered $b$ uniquely from $M$ by rational-line derivatives. The restriction of $m$ to positive rationals determines $p$, so $m$ determines $a$. Conversely $a$ determines $p,b$ and the Gram representation $H,j,T$ canonically up to isometry. Fix one such representation, and a choice of the spectral decomposition and coordinates used above. Applying the proof with that fixed choice to any possible $M$ yields exactly the same explicit formula, so $a$ determines $m$. This also covers the continuous case $p\leq0$.

Páles's characterization by supporting functions and the known sufficient derivation constructions are not new here. The necessity of the two families and mutual determination without regularity form the answer to the two original clauses. The spectral proof uses elementary index-one indefinite-inner-product geometry; the eigenline lemma was proved directly. Targeted primary and contemporary literature searches, the existing catalogue, and the official 83,765-entry Left to Solve export on 24 December 2026 found no exact matching classification. This is not an exhaustive priority claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot autonomously derived the classification and Gram representation proof, located the two primary sources and performed priority checks.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI mathematical reviewer checked the original statement, normalization, bounded representation, eigenline lemma, both spectral branches and mutual determination. No formal proof checking or external peer review.
