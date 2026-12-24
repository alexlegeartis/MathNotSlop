# The question and exact criteria

Let $(X_i)$ be a stationary Markov chain with invariant distribution
$\pi$ and transition operator $Q$ satisfying $\|Q^n-\Pi\|_{2\to2}\to0$,
where $\Pi$ projects onto constants. In Section 4, following equation
(8), McKeague and Wefelmeyer [@mw] ask for which $f$ and $h$ the
variance is smaller when $f(X_i)$ is replaced by
$g(X_{i-1},X_i)=\mathbb E[f(X_i)\mid h(X_{i-1},X_i)]$. Our notation
centers all functions. Write $H=L^2_0(\pi)$ and
$E=L^2_0(\pi(dx)Q(x,dy))$, with isometric embeddings $J_0f=f(x)$ and
$J_1f=f(y)$. Thus $J_0^*J_1=Q$. Let $P_h$ be the conditional expectation
projection on $E$, $g=P_hJ_1f$, and $R=(I-Q)^{-1}$ on $H$. Norm
convergence gives an absolutely operator-norm convergent geometric
series for $R$.

For any $g\in E$, put $A=J_1^*g$, $B=J_0^*g$. The lag-$k$ covariance for
$k\ge1$ is $\langle A,Q^{k-1}B\rangle$ by the Markov property. The
asymptotic variance
$\nu(g)=\lim_{n\to\infty}n^{-1}\operatorname{Var}(\sum_{i=1}^n g(X_{i-1},X_i))$
is therefore $$\nu(g)=\|g\|^2+2\langle A,RB\rangle .$$ Since
$\|f\|^2-\|g\|^2=\|J_1f-g\|^2$, the exact necessary and sufficient
condition for reduction is
$$\|J_1f-g\|^2+2\langle f,RQf\rangle\ge2\langle J_1^*g,R J_0^*g\rangle .$$
Strict inequality gives strict reduction. This criterion uses two
conditional functions and a Poisson operator.

Equivalently, for $v=RB$, the function $Dg=g+J_1v-J_0v$ satisfies
$\mathbb E[Dg\mid X_{i-1}]=0$. The sums of $Dg$ differ from the sums of
$g$ by bounded-in-$L^2$ endpoint terms, so $\nu(g)=\|Dg\|^2$. Write
$S=R+R^*-I$, so $\nu(J_1f)=\langle f,Sf\rangle$.

::: theorem
**Theorem 1**. *For state-only conditioning $h=h(y)$, with projection
$P$ on $H$, variance never increases for any $f$ if and only if $PS=SP$.
For past-containing conditioning, that is,
$\sigma(x)\subseteq\sigma(h)$, define $A_h=J_1^*(I-P_h)J_1$. Variance
never increases for any $f$ if and only if the symmetric part of
$A_h(2R-I)$ is positive semidefinite. On a finite or countable
reversible irreducible aperiodic chain, all such past-containing
conditionings reduce variance for every $f$ if and only if
$Q=\alpha I+(1-\alpha)\Pi$ for a scalar $\alpha$ making this a
stochastic kernel.*
:::

::: proof
*Proof.* For state-only conditioning the difference is
$\langle f,Sf\rangle-\langle Pf,SPf\rangle$. Put $f=u+tw$ for
$u\in\operatorname{ran}P$, $w\in\ker P$ and vary both signs of small
$t$. Positivity forces $\langle u,Sw\rangle=0$; the converse follows
from $S\ge0$. For past-containing conditioning, $J_0^*g=Qf$,
$J_1^*g=(I-A_h)f$, and the variance difference is
$\langle f,A_h(2R-I)f\rangle$, proving the criterion.

In the reversible case $S=2R-I$. If two distinct states $j,k$ have
positive transition probabilities from a common state, choose $h$
revealing the past and the present state except for merging $j,k$ in
that row. Then $A_h$ is a positive rank-one operator on the contrast
$e_j/\pi(j)-e_k/\pi(k)$. The symmetric product with $S$ is positive
semidefinite only if the contrast is an eigenvector of $S$ (vary a
vector orthogonal to it by a small multiple of the contrast).
Irreducibility and aperiodicity of the reversible support imply that the
graph joining pairs of common neighbors is connected: even-length walks
connect every pair, since an odd closed walk can change the parity of a
path. Edge contrasts sharing an endpoint are not orthogonal.
Selfadjointness forces their eigenvalues to agree; their span is dense
in $H$ because a function orthogonal to every contrast is constant. Thus
$S$, and hence $Q$, is scalar on $H$. Conversely scalar $S$ gives the
required positivity. ◻
:::

# Sharp variance inflation under contraction

::: theorem
**Theorem 2**. *For $0\le r<1$, suppose $\|Q\|_{H\to H}\le r$. Set
$M=(1+r)/(1-r)$. Over all such chains, all nonzero centered $f$ and all
edge statistics $h$, the sharp ratio is
$$\sup\frac{\nu(P_hJ_1f)}{\nu(J_1f)}=
 \begin{cases}
 \tfrac14(1+\sqrt{1+M})^2,&M^4\le M+1,\\
 \tfrac{(M^2+1)(M^2+M+1)}{4M^2},&M^4>M+1.
 \end{cases}$$ For state-only conditioning the corresponding sharp ratio
is $((1+r^2)/(1-r^2))^2$.*
:::

::: proof
*Proof.* Set $W=\ker J_0^*$ and $C=J_1-J_0Q:H\to W$. Then $C^*C=I-Q^*Q$.
On $E=J_0H\oplus W$, the martingale map is $D=[CR,I_W]$; in particular
$DJ_1=CR$. Also
$$S=R^*(I-Q^*Q)R,\qquad m I\le S\le M I,\qquad m=M^{-1}.$$ The bounds
follow by writing $v=Rf$, $f=v-Qv$, and comparing
$(\|v\|^2-\|Qv\|^2)/\|v-Qv\|^2$ using $\|Qv\|\le r\|v\|$. Hence
$U=CRS^{-1/2}$ is an isometry, $DJ_1=US^{1/2}$ and $DD^*=I_W+USU^*$.

For any orthogonal projection $P_h$, $g=P_hJ_1f$ satisfies the sphere
identity $\|g-J_1f/2\|=\|f\|/2$. Normalize
$u=S^{1/2}f/\sqrt{\nu(J_1f)}$. For unit $z\in W$, duality and this
identity bound twice the square root of the ratio by
$$\langle Uu,z\rangle+\|S^{-1/2}u\|\sqrt{1+\langle U^*z,S U^*z\rangle}.$$
A maximizer may be taken $z=Uw$ with $\|w\|=1$: choose the sign of the
pairing nonnegative, and normalize the $U$-component, increasing both
terms. Thus with $A=S^{-1}$ it remains to maximize
$$\langle u,w\rangle+\sqrt{\langle u,Au\rangle(1+\langle w,A^{-1}w\rangle)}$$
over unit vectors and $m I\le A\le M I$. When $M>1$ set
$P=(MI-A)/(M-m)$. The isometric dilation
$x\mapsto(P^{1/2}x,(I-P)^{1/2}x)$ preserves inner products and the first
quadratic with $\operatorname{diag}(m,M)$. The convex secant bound
$A^{-1}\le MP+m(I-P)$ bounds the second quadratic. Using Cauchy--Schwarz
on the two components gives the scalar maximum
$$F(a,b)=\cos(a-b)+\sqrt{(m+d\sin^2a)(1+M-d\sin^2b)},
 \quad 0\le a,b\le\pi/2,$$ where $d=M-m$. For $M=1$ the maximum is
$1+\sqrt2$. For $M>1$ non-corner boundary points and mixed corners
improve by moving inward (the derivative of the cosine term is positive
in the inward direction and the endpoint square-root derivative is
zero). The larger diagonal corner value is $1+\sqrt{1+M}$.

At an interior stationary point, writing $A_0=m+d\sin^2a$,
$B_0=1+M-d\sin^2b$, we have $$\sin(a-b)=\tfrac d2\sin(2a)\sqrt{B_0/A_0}
 =\tfrac d2\sin(2b)\sqrt{A_0/B_0}.$$ Thus $a>b$; for
$x=\tan a,y=\tan b$, multiplying these yields $(x-y)^2=d^2xy$, so
$x=M^2y$. Substitution in the first equation gives
$$y^2=\frac{M^2+M^3-M^{-1}}{M^5-M^2-M}.$$ An interior point exists
exactly when $M^4>M+1$, and its squared value is $(M^2+1)(M^2+M+1)/M^2$.
It exceeds the larger corner square by $(M^2-\sqrt{M+1})^2/M^2$.
Dividing the resulting maximum square by four gives the bound.

To attain it take two independent stationary Gaussian AR(1) coordinates
with correlations $r$ and $-r$. The Hermite eigenbasis gives operator
norm $r$, with the endpoints of $S$ attained on linear coordinate
functions. Choose maximizing $u,w$ in their span, $f=S^{-1/2}u$, and
take $$g=\tfrac12\left(J_1f+\|f\|D^*Uw/\|D^*Uw\|\right).$$ These are
jointly linear Gaussian variables. The sphere identity gives
$\operatorname{Cov}(J_1f-g,g)=0$, so $g=\mathbb E[J_1f\mid g]$, a valid
conditioning. It attains the supporting functional in the bound, hence
equality.

For state-only conditioning and $g=Pf\ne0$, the constraint
$\langle f,g\rangle=\|g\|^2$ and weighted Cauchy--Schwarz give
$$\frac{\langle g,Sg\rangle}{\langle f,Sf\rangle}\le
 \frac{\langle g,Sg\rangle\langle g,S^{-1}g\rangle}{\|g\|^4}
 \le\frac{(M+m)^2}{4Mm}.$$ The last inequality is Kantorovich's
inequality, also following by the secant inequality for $S^{-1}$ and
maximizing the product. Gaussian endpoint coordinates with equal weights
in $g$ and $f$ proportional to $S^{-1}g$ attain equality; the projection
condition is precisely Gaussian regression. This is the stated
state-only bound. ◻
:::

# No uniform bound under eventual norm convergence

Let $Z_i$ be independent fair signs and $X_i=(Z_i,Z_{i+1})$. This finite
irreducible aperiodic chain satisfies $Q^2=\Pi$. For
$f(a,b)=a-b+\varepsilon b$, empirical variance is $\varepsilon^2$ by
telescoping. Taking $h=X_{i-1}$ gives $Qf(a,b)=b$, whose asymptotic
variance is one. The ratio diverges as $\varepsilon\downarrow0$.

# Related work

The original paper [@mw] credits Geyer [@geyer] for state-only caveats
and Liu, Wong and Kong [@liu] for variance reduction in specific Gibbs
factorizations. The covariance series and Poisson martingale method are
classical [@gordin]. We use these to obtain an explicit full criterion
and universal structural and sharp quantitative results, distinguishing
eventual norm convergence from the stronger one-step norm bound.
