# Proof

# The question

For a uniform random partition of $n$, denote by $X_j$ the number of
parts of size $j$, $L$ the largest part and $M=X_L$ its multiplicity.
Arrange the areas $jX_j$ in nonincreasing order. The smallest rank of
the area $LM$ is $$R_n=1+\#\{j<L:jX_j>LM\}.$$ Mutafchiev [@mut Section
4, (49)] conjectured $\mathbb E R_n\asymp\log\log n$. The cited
fixed-rank area limit of Fristedt [@fristedt] does not directly give the
rank of this random block.

::: theorem
As $n\to\infty$,
$$\frac{R_n}{\log\log n}\Rightarrow\operatorname{Exp}(1),
 \qquad
 \frac{\mathbb E R_n^d}{(\log\log n)^d}\longrightarrow d!
 \quad(d=1,2,\ldots).$$
:::

# Geometric conditioning and exact removal

Write $t=\pi/\sqrt{6n}$, $q=e^{-t}$, $h_0=\log(1/t)$, $A=\log h_0$.
Introduce independent geometric multiplicities
$\mathbb P(X_j=a)=(1-q^j)q^{ja}$ for $a\ge0$. Set $S=\sum_{j\ge1}jX_j$.
Conditional on $S=n$, this is exactly the uniform partition law, since
every multiplicity vector has the same factor $q^n\prod_j(1-q^j)$.

Write $F_t(\ell)=\prod_{j>\ell}(1-q^j)$ and
$S_{<\ell}=\sum_{j<\ell}jX_j$. For distinct indices $k_i<\ell$
($1\le i\le d$), put $a_i=\lfloor m\ell/k_i\rfloor+1$. Memorylessness
and independence give the exact identity $$\begin{split}
 &\mathbb P(L=\ell,M=m,\ X_{k_i}\ge a_i\ \forall i,\ S=n)\\
 &\quad=F_t(\ell)(1-q^\ell)q^{m\ell+\sum_i a_i k_i}
        \mathbb P\left(S_{<\ell}=n-m\ell-\sum_i a_i k_i\right).
\end{split}$$ A negative residual argument is interpreted as zero.
Summation over ordered distinct indices gives the factorial moments of
$R_n-1$ after conditioning. Define
$$H_{m,t}(\ell)=\sum_{k<\ell}q^{k(\lfloor m\ell/k\rfloor+1)},\qquad H_t=H_{1,t}.$$

# Uniform local bounds

Integral comparison and the geometric moments show
$$\mathbb E S=n+O(t^{-1}),\quad
 \operatorname{Var}S=t^{-3}(v+o(1)),\quad v=\pi^2/3,
 \quad \sum_j\mathbb E|j(X_j-\mathbb EX_j)|^3=O(t^{-4}).$$ Indeed the
expectation and variance Riemann sums have integral kernels $y/(e^y-1)$
and $y^2e^{-y}/(1-e^{-y})^2$, with integrals $\pi^2/6$ and $\pi^2/3$;
the expectation kernel is decreasing. The third absolute moments are
bounded by a constant times $j^3q^j/(1-q^j)^3$, whose sum has the
claimed order. For central $\ell=(h_0+x)/t$ (rounded to an integer),
$|x|\le B$ fixed, omitted tail expectation and variance are $O_B(h_0/t)$
and $O_B(h_0^2/t^2)$ by geometric sums. These are respectively
$o(t^{-3/2})$ and $o(t^{-3})$, uniformly.

We need pointwise lattice probabilities. The characteristic function of
$jX_j$ has modulus
$$\left(1+\frac{2q^j(1-\cos(j\theta))}{(1-q^j)^2}\right)^{-1/2}.$$ Put
$K=\lfloor1/(2t)\rfloor$. For $\ell\ge2/t$, the band $K,\dots,2K-1$
occurs in $S_{<\ell}$, with $q^j$ bounded away from zero and one. Its
product modulus is at most
$$\exp\left(-c\sum_{j=K}^{2K-1}(1-\cos(j\theta))\right)
 \le\exp(-c'K\min(1,(K\theta)^2))$$ uniformly for $|\theta|\le\pi$. For
$|\theta|\le c_0/K$ this is the quadratic cosine bound; for
$|\theta|\ge C_0/K$ use the geometric exponential sum bound
$\pi/|\theta|$ with $C_0$ large. Between these regimes the Riemann-sum
limit $\int_1^2 (1-\cos(us))\,ds$ is strictly positive uniformly on the
compact intermediate $u=K|\theta|$ interval. Fourier inversion thus
gives $\sup_z\mathbb P(S_{<\ell}=z)=O(t^{3/2})$ uniformly, and the same
bound for $S$.

For central $\ell$ and $z=n+O_{B,d}(h_0/t)$, the Lyapunov characteristic
expansion, with ratio $O(t^{1/2})$, gives uniformly
$$\mathbb P(S_{<\ell}=z)\sim t^{3/2}/\sqrt{2\pi v},
 \qquad \mathbb P(S=n)\sim t^{3/2}/\sqrt{2\pi v}.$$ For completeness,
rescale the inversion variable as $\theta=t^{3/2}u$. On $|\theta|\le1/K$
the band bound is Gaussian in $u$, while outside this interval it is
exponentially small in $K$. Dominated convergence applies to the
centered characteristic functions, and the normalized shifts from the
mean tend uniformly to zero. In particular the ratio of the residual
local probabilities to $\mathbb P(S=n)$ is bounded globally for
$\ell\ge2/t$, and tends uniformly to one centrally for any fixed number
of removals of sizes $O(\ell)$.

The range $\ell<2/t$ is negligible for all fixed moments: $R_n\le n$ and
$\mathbb P(L<2/t\mid S=n)\le C t^{-3/2}e^{-c/t}$ by the independent
geometric product.

# The area band sum

Write $h=t\ell$. The key central estimate is
$$H_t(\ell)\sim(q^\ell/t)\log h_0=e^{-x}A,\qquad |x|\le B.$$ Divide the
sum by $q^\ell$ and group the indices by
$m'=\lfloor\ell/k\rfloor+1\ge2$, so $\ell/m'<k\le\ell/(m'-1)$. The
summand within such a band is $\exp[-t(m'k-\ell)]$. For
$2\le m'\le h/\log h$, $tm'=o(1)$ uniformly; the geometric sum in the
band is $(1+o(1))/(tm')$, because the initial factor lies in
$[e^{-tm'},1]$ and the omitted geometric tail has relative size at most
$\exp[-h/(m'-1)+O(tm')]=o(1)$. Removing $k=\ell$ in the first such band
changes the sum negligibly. Summing these bands proves the lower bound.

For an upper bound, indices $k\le1/t$ contribute at most $1/t$. The
others have $m'\le h+1$, and each band contributes at most
$1+(tm')^{-1}$. Centrally, summing gives $t^{-1}(\log h+O(1))+O(h)$,
proving the estimate. Globally, for $2/t\le\ell\le n$,
$$H_t(\ell)\le C(q^\ell/t)(1+\log(1+h)+th),$$ where $th=t^2\ell$ is
bounded. For $m\ge2$, use simply $H_{m,t}(\ell)\le\ell q^{m\ell}$.

# All factorial moments

For central $\ell$, $m=1$ and fixed $d$, the residual arguments in the
removal identity are $n+O_d(\ell)$; hence the local ratio tends
uniformly to one. Replacing the sum over distinct indices by all tuples
changes it by at most $\binom d2 H_t^{d-1}$ (each summand is at most
one); $H_t\to\infty$ centrally. Thus the sum is asymptotic to $H_t^d$.
Also $F_t(\ell)\to \exp(-e^{-x})$ uniformly centrally by expanding the
logarithm of the product, and $q^\ell=t e^{-x}$. Consequently the
central $m=1$ contribution to $\mathbb E[(R_n-1)_{\downarrow d}]/A^d$
tends to $$\int_{-B}^B e^{-(d+1)x-e^{-x}}\,dx.$$ For $\ell\ge2/t$,
$x=t\ell-h_0$, the product satisfies $F_t(\ell)\le e^{-c e^{-x}}$. The
global local ratio is bounded, and the area bound gives
$H_t/A\le C e^{-x}(1+x_+)$. The normalized summands with $m=1$ are
bounded by $Ct e^{-(d+1)x-ce^{-x}}(1+x_+)^d$, an integrable bound with
vanishing Riemann-sum tails. Thus $B\to\infty$ is allowed. The total
$m\ge2$ contribution before normalization is bounded by
$$C\sum_{2/t\le\ell\le n} F_t(\ell)\ell^d q^{2(d+1)\ell}
 =O(t^{d+1}h_0^d)=o(1).$$ Here we summed the geometric series in $m$ and
substituted $\ell=(h_0+x)/t$, again using the integrable tail bound. The
small-$\ell$ range was already discarded.

Therefore the limit of the normalized factorial moment is the integral
over the entire real line. Substitution $y=e^{-x}$ gives
$\Gamma(d+1)=d!$. Raw integer moments have the same leading terms;
$A=\log\log n+O(1)$. The exponential law is moment determinate, so the
method of moments proves the stated distributional convergence and the
first moment sharp asymptotic.

#### Scope.

The geometric conditioning technique and fixed-rank area limits are
classical. The contribution is the random-rank limit with all moment
convergence, rather than extending a fixed-rank theorem without
controlling the growing rank.

#### AI Usage.

OpenAI Dot derived the exact removal, uniform local limit and band
estimates.

#### AI Reviewers.

Independent mathematical and primary-source review checked the moment
identities, central uniformity and tail domination.
