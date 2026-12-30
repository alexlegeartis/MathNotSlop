# Proof

## The question

 Let $\mu$ be a positive
Hamburger determinate measure with infinite support and all moments
finite. Write $$H_n=\left(\int t^{a+b}\,d\mu(t)\right)_{a,b=0}^{n-1},
 \qquad \lambda_{1,n}\le\cdots\le\lambda_{n,n}.$$ [Berg and Durán (2006), Remark 3, p. 61](https://idus.us.es/server/api/core/bitstreams/bdcb574c-e578-4295-a24b-49b48163f22e/content#page=8) ask whether a uniform positive lower bound on
$\lambda_{k,n}$ for some $k>1$ forces finite index of determinacy. We use the determinacy index of [Berg and Durán (1995)](https://doi.org/10.1090/S0002-9947-1995-1308001-9) at $i=\sqrt{-1}$, independent of this choice outside the
support: $$I=\operatorname{ind}(\mu)
 =\sup\{r\in\mathbb Z_{\ge0}:(1+t^2)^r\mu\text{ is determinate}\}.$$

::: theorem
**Theorem 1**. *For every $k\ge2$, $$\inf_{n\ge k}\lambda_{k,n}>0
 \quad\Longleftrightarrow\quad I\le k-2.$$ Consequently if $I=N<\infty$,
exactly $N+1$ fixed-index eigenvalue sequences tend to zero. When
$I=\infty$, every fixed-index sequence tends to zero.*
:::

## A compactness consequence of the eigenvalue bound

Embed polynomials as their finitely supported
coefficient vectors in $\ell^2$, denote its norm by $\|\cdot\|_2$, and
write $q(p)=\int|p|^2d\mu$. Suppose $\lambda_{k,n}\ge c>0$ for all
$n\ge k$.

A sequence of polynomials of coefficient norm one with $q(p_j)\to0$
cannot converge weakly to zero. Otherwise, given $\eta>0$, select $k$ of
its terms with mutual inner products of magnitude at most $1/(2k)$ and
each energy at most $\eta$. Their Gram matrix is bounded below by
$I_k/2$. For their linear combinations,
$$q\!\left(\sum_{j=1}^k a_jp_j\right)
 \le k\eta\sum_{j=1}^k|a_j|^2,$$ by Cauchy--Schwarz in $L^2(\mu)$. Embed
all these finite-dimensional polynomials into one sufficiently large
$H_n$. The min--max principle gives $\lambda_{k,n}\le2k\eta$, impossible
as $\eta\downarrow0$.

Moreover every such sequence has a strongly convergent subsequence in
coefficient norm. Pass to a weakly convergent subsequence; if it is not
Cauchy, choose pairs of terms whose indices tend to infinity and
differences have coefficient norms at least some $\delta>0$. The
normalized differences are weakly null, with energy tending to zero (by
the triangle inequality in $L^2(\mu)$), a contradiction.

## The converse

Suppose $\nu=(1+t^2)^{k-1}\mu$ is
determinate. By the characterization of [Berg, Chen and Ismail (2002)](https://arxiv.org/abs/math/9907110v1),
its smallest Hankel eigenvalue tends to zero. Obtain polynomials $p_j$
with coefficient norm one and $\int |p_j|^2d\nu\to0$. Since $\mu\le\nu$,
the compactness argument yields a subsequence with strong coefficient
limit $f\in\ell^2$, $\|f\|_2=1$.

For $r=0,\ldots,k-1$ the polynomials $t^r p_j$ have coefficient limits
$S^rf$, where $S$ is the unilateral shift, and satisfy
$$q(t^rp_j)\le\int |p_j|^2d\nu\longrightarrow0.$$ The $k$ shifted
sequences $f,Sf,\ldots,S^{k-1}f$ are linearly independent: a nontrivial
linear combination has a nonzero earliest coefficient (take the smallest
index of a nonzero coefficient of $f$ and of the combination's shift
multipliers). Thus for large $j$ the Gram matrices of
$p_j,tp_j,\ldots,t^{k-1}p_j$ are uniformly positive definite. Their span
has maximum Rayleigh quotient tending to zero by the same energy
Cauchy--Schwarz estimate, contradicting the positive $k$th eigenvalue
bound. Hence $\nu$ is indeterminate and $I\le k-2$.

## The known forward implication

If $I=N<\infty$,
$\nu=(1+t^2)^{N+1}\mu$ is indeterminate. The Berg--Chen--Ismail
criterion gives a positive uniform lower bound $c_\nu$ on its smallest
Hankel eigenvalues. In a polynomial space of degree at most $n-1$,
$n\ge N+2$, restrict to the codimension $N+1$ subspace of polynomials
$p=(t-i)^{N+1}r$. Then $$q_\mu(p)=q_\nu(r)\ge c_\nu\|r\|_2^2,\qquad
 \|p\|_2\le2^{N+1}\|r\|_2$$ by Parseval on the unit circle. Min--max
gives $\lambda_{N+2,n}\ge4^{-(N+1)}c_\nu$, recovering the source's
forward implication. Interlacing yields nonincreasing limits for fixed
$k$, and $\lambda_{1,n}\to0$ by the criterion, so the theorem follows.

#### Scope.

The new contribution is the converse compactness argument. The index definition is earlier work of Berg and Durán; the forward implication belongs to the original question paper, and the
smallest-eigenvalue characterization is a known theorem. We do not claim
decay rates for vanishing eigenvalues.

#### AI Usage.

OpenAI Dot developed the compactness and shift argument.

#### AI Reviewers.

Independent mathematical and primary-source review checked the min--max
estimates, coefficient convergence, and exact source scope.
