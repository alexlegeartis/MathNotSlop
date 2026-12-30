# Strictness of the Logan interval bound for doubly positive functions (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For a nonzero continuous doubly positive function $f:\mathbb R\to[0,\infty)$ (nonnegative and positive definite), define
$$
 C(T)=\sup_{f\ne0,\ a\in\mathbb R}
 \frac{\int_{a-T}^{a+T}f(x)\,dx}{\int_{-1}^{1}f(x)\,dx},\qquad T>0.
$$
Positive definiteness means that every finite matrix $[f(x_i-x_j)]_{i,j}$ is positive semidefinite. In particular $f$ is even and $f(0)>0$, so the denominator is positive.

In [Gaál–Révész (2018), p. 3, Eq. (2)](https://arxiv.org/pdf/1803.06409v1#page=3), the authors discuss the upper estimate
$$
 B(T)=\frac{(\lfloor2T\rfloor+1)(\lfloor2T\rfloor+2)}
                {2(\lfloor2T\rfloor+1-T)}
$$
from [Logan (1988)](https://doi.org/10.1307/mmj/1029003818) and [Efimov–Gaál–Révész (2017), Lemma 2.3](https://doi.org/10.1017/S0004972717000119). Immediately after Conjecture 1, they ask whether this bound

> can be improved or if it is sharp.

They identify noninteger $2T$ as the unresolved range. The revised 2022 paper [§8, Eq. (21)](https://doi.org/10.1007/s00209-022-03055-y) retains the upper bound but omits the sharpness question.

**Theorem.** For every $T>0$ with $2T\notin\mathbb Z$,
$$
 \lfloor2T\rfloor+1\le C(T)<B(T).
$$
There is a positive gap from the old bound uniform over functions and translations for each fixed such $T$. The lower estimate is an application of the earlier periodic spike construction; the strict upper inequality is the new conclusion.

## Proof

Let $L=2T=m+r$ with $m=\lfloor L\rfloor\ge0$ an integer and $0<r<1$. Put
$$
 \delta=\frac{r}{m+2},\quad p=1-\delta,\quad d=1+\delta,\quad
 \Lambda=\frac{m+1}{p}=\frac{(m+1)(m+2)}{m+2-r}=B(T).
$$
Then $d<2$, $p>0$, and $L=md+2\delta$. Let $K(x)=(1-|x|)_+$, the tent function, which is the convolution square of the indicator of $[-1/2,1/2]$. Write the numerator interval as $[a-\delta,a+md+\delta]$, and normalize $\int_{-1}^1f=1$. Define
$$
 g(y)=(f*K)(y)=\int_{\mathbb R}K(y-x)f(x)\,dx .
$$
By Bochner's theorem this is a continuous real positive definite function: $f$ is the Fourier transform of a finite positive measure and the Fourier transform of $K$ is nonnegative. In particular $0\le g(y)\le g(0)\le1$.

### The known upper certificate and its slack

Define the nonnegative sum $S_a(x)=\sum_{j=0}^{m}K(x-a-jd)$. For $x\in[a-\delta,a]$ the first tent has value at least $p$; the final end segment is analogous. Between centers $c$ and $c+d$, their two tents sum to at least $2-d=p$: where both are positive the sum is exactly $2-d$, and where only one is positive it is at least this value. Therefore
$$
 S_a(x)\ge p\,\mathbf1_{[a-\delta,a+md+\delta]}(x)
$$
everywhere, including when $m=0$ (then there is a single tent on the two short end segments). On $|x-a|\le\delta/2$ the numerator indicator is one, and the first tent alone is at least $1-\delta/2=p+\delta/2$. Thus the pointwise certificate has a fixed strictly positive slack there.

Integrating against $f$ gives the known bound
$$
 p\int_{a-\delta}^{a+md+\delta}f
 \ \le\sum_{j=0}^m g(a+jd)\ \le(m+1)g(0)\ \le m+1.       \tag{1}
$$
In particular $\Lambda$ is an upper bound. At length two the same construction with $m=2,\delta=0,p=d=1$ covers the interval by the three tents with centers $a,a+1,a+2$; it proves
$$
 \sup_{c\in\mathbb R}\int_c^{c+2} f(x)\,dx\le 3.          \tag{2}
$$
This elementary fixed-length bound yields uniform bounds on the mass of any compact-length interval and of all its translates, independent of the normalized admissible $f$.

### Consequences of a hypothetical extremizing sequence

Suppose $C(T)=\Lambda$. Choose normalized continuous doubly positive functions $f_n$ and real $a_n$ such that their integrals over $[a_n-\delta,a_n+md+\delta]$ tend to $\Lambda$. Let $g_n=f_n*K$. All inequalities in (1) must become equalities in the limit. Thus
$$
 g_n(0)\to1,\qquad g_n(a_n+jd)\to1\quad (j=0,\ldots,m).
$$
The full first inequality slack $\int(S_{a_n}-p\,1_{I_n})f_n$ tends to zero, and in particular
$$
 \int_{a_n-\delta/2}^{a_n+\delta/2}f_n(x)dx\longrightarrow0.     \tag{3}
$$
Also, by normalization and the definition of $K$,
$$
 \int_{-1}^1 |x| f_n(x)dx=1-g_n(0)\longrightarrow0.             \tag{4}
$$
Define the even nonnegative measures $d\mu_n(x)=f_n(x)\,dx$, and shifted nonnegative measures $d\nu_n(x)=f_n(a_n+x)\,dx$. By (2), both sequences are uniformly translation-bounded, i.e. each interval of length two has mass at most three. There is a common subsequence on which they converge vaguely to nonnegative Radon measures $\mu,\nu$; this follows from weak compactness on each compact set via a diagonal argument, or from the Riesz representation theorem and separability of compactly supported continuous tests. The limiting measures are also uniformly bounded on unit intervals, for example by majorizing any closed unit interval by a continuous cutoff within an interval of length two. The limit $\mu$ is even. Applying (4) to continuous cutoffs supported in $(-1,1)$, equal to one near zero, shows that $\mu|_{(-1,1)}=\delta_0$, so $\mu(\{0\})=1$. By (3), $\nu|_{(-\delta/2,\delta/2)}=0$; thus $\nu(\{0\})=0$. No assertion about atoms of $\mu$ exactly at $1$ or $-1$ is made yet.

For each real $y$, the tent is a compactly supported continuous test, hence
$$
 g_n(y)\to(\mu*K)(y),\qquad g_n(a_n+y)\to(\nu*K)(y).
$$
For any positive definite function $g$, the kernel Hilbert space (or the Cauchy–Schwarz inequality for its positive semidefinite matrices) gives
$$
 |g(y+a)-g(y)|^2\le 2g(0)\bigl(g(0)-\operatorname{Re}g(a)\bigr).
$$
Applying this with $g_n,a_n$ and their two values tending to one gives uniform convergence of the differences to zero on the entire line. Therefore
$$
 q:=\mu*K=\nu*K,\qquad q(0)=1,\qquad 0\le q(y)\le1.             \tag{5}
$$
The common function is continuous by local translation-boundedness and continuity of the compact tent, and is positive definite by pointwise convergence from the $g_n$.

### The integer comb forced by equality

The atomic mass function $b(t)=\mu(\{t\})$ is positive definite. Indeed for $\epsilon>0$ consider $K_\epsilon(x)=K(x/\epsilon)$, a compactly supported continuous positive definite tent of height one. For each $\epsilon$ and each $y$, the functions $\mu_n*K_\epsilon$ are positive definite by the same Bochner argument as for $g_n$. Their pointwise limit $\mu*K_\epsilon$ is positive definite. As $\epsilon\downarrow0$ these converge pointwise to $b$, by finite local mass and dominated convergence. Positive semidefinite inequalities pass to pointwise limits. In particular $b(0)=1$ and $0\le b(t)\le1$.

We have the distribution identity $K''=\delta_{-1}-2\delta_0+\delta_1$. Differentiating (5) twice gives equality of locally finite signed measures
$$
 \mu*\bigl(\delta_{-1}-2\delta_0+\delta_1\bigr)
 =\nu*\bigl(\delta_{-1}-2\delta_0+\delta_1\bigr).
$$
Evaluating at the singleton $\{0\}$, and using $\mu$ even, $\mu(\{0\})=1$ and $\nu(\{0\})=0$, we find
$$
 2b(1)-2=\nu(\{-1\})+\nu(\{1\})\ge0.
$$
Since $b(1)\le1$, equality forces $b(1)=1$. The same positive-definite Cauchy–Schwarz inequality applied to $b$ (continuity is irrelevant) now implies $b(t+1)=b(t)$ for every real $t$. In particular $\mu(\{k\})=1$ for every $k\in\mathbb Z$.

We do not need a separate structure theorem for $\mu$ or exclusion of a diffuse residue: its nonnegativity and these atoms suffice. Since the integer translates of the tent form a partition of unity,
$$
 q(y)=(\mu*K)(y)\ge\sum_{k\in\mathbb Z}K(y-k)=1.
$$
Together with (5) this proves $q\equiv1$.

### The limiting translated measure is periodic

Because $\nu*K=1$, differentiating twice again gives $\nu*(\delta_{-1}-2\delta_0+\delta_1)=0$. For each test function $\varphi\in C_c(\mathbb R)$, consider the sequence
$$
 s_k=\int_{\mathbb R}\varphi(x-k)\,d\nu(x),\qquad k\in\mathbb Z.
$$
Its second difference $s_{k+1}-2s_k+s_{k-1}$ vanishes, so it is affine in the integer $k$. Translation-boundedness of $\nu$ makes it bounded on all integers; it must be constant. Since this holds for every compactly supported continuous test, $\nu$ is invariant under integer shifts. It is therefore 1-periodic. Applying Tonelli to the convolution, decomposing across half-open unit cells, and using periodicity shows
$$
 1=\int_0^1(\nu*K)(x)dx
   =\int_{[0,1)}\left[\sum_{k\in\mathbb Z}\int_0^1 K(x-y-k)dx\right]d\nu(y)
   = \nu([0,1))\int_{\mathbb R}K(x)dx =\nu([0,1)).
$$
Consequently every half-open unit interval has mass one and every closed interval of length strictly less than $m+1$ has mass at most $m+1$: it is contained in the concatenation of $m+1$ consecutive half-open unit intervals with the same left endpoint.

The moving numerator becomes the fixed compact interval $I=[-\delta,md+\delta]$ for $\nu_n$. Its length is $L=m+r<m+1$. By the compact-set upper semicontinuity of mass under vague convergence (majorize a compact indicator by decreasing continuous compactly supported cutoffs),
$$
 \Lambda=\lim_n\nu_n(I)\le\nu(I)\le m+1.
$$
This is impossible, because $p<1$ so $\Lambda=(m+1)/p>m+1$. The strict upper bound is proved uniformly over all translations and functions. In particular for each fixed length under consideration, there exists a positive deficit from the old bound. This proof neither supplies nor presupposes a closed form for the actual supremum.

### Known lower construction

For completeness the lower estimate follows from the spike-periodization mechanism in [Efimov–Gaál–Révész, Lemma 2.2](https://doi.org/10.1017/S0004972717000119). If $m\ge1$, choose $D>1$ sufficiently close to one so that $mD<L$; for $m=0$ take any $D>1$. Choose a small $\epsilon>0$ so the closed interval $[-1,1]$ intersects only the central tent of the $D$-periodic sum
$$
 F_\epsilon(x)=\sum_{k\in\mathbb Z}K((x-kD)/\epsilon),
$$
and one interval of length $L$ contains exactly the full tents centered at $0,D,\ldots,mD$ (possibly more full tents do not harm this lower bound). This periodic continuous function is nonnegative and positive definite, because its Fourier series has nonnegative coefficients $\epsilon\widehat K(2\pi j\epsilon/D)/D$ and converges absolutely (the coefficients decay quadratically). Thus the ratio is at least $m+1$. For vanishing-at-infinity classes, multiply by increasingly broad tent or Gaussian cutoffs normalized to equal one at zero; the Schur product theorem preserves double positivity and uniform convergence on the relevant compact intervals preserves the ratios. The lower bound is known; the new strict upper inequality is the stated contribution. The limiting cases $r=0$ do not supply a strict surplus in (1), and are not claimed here; we make no assertion about sharpness at integral lengths.

## Related work and scope

The initial tent enclosure and periodic spike mechanism are credited to [Logan (1988)](https://doi.org/10.1307/mmj/1029003818) and [Efimov–Gaál–Révész (2017), Lemmas 2.2–2.3](https://doi.org/10.1017/S0004972717000119). The direct spike proof uses those ideas instead of the introductory small-$\ell$ sentence in the 2017 paper; its concluding remarks discuss a counterexample at $\ell=1$.

In the 2022 version, [Gaál and Révész, Theorem 3 and Corollary 3](https://doi.org/10.1007/s00209-022-03055-y) establish the equality of several function-class constants, Theorem 4 and Section 8 establish the applicable cone duality, and Lemma 9 proves a result on atomic parts of finite positive-type measures. The present argument uses the underlying atomic positive-definiteness phenomenon locally and establishes the additional incompatibility of equality mechanisms. The general duality by itself does not evaluate the explicit tent certificate. [Virosztek (2018), Theorem 3.3](https://doi.org/10.1017/S000497271700082X) proves a parallel duality on centered discrete intervals.

The covering estimate of [Gorbachev–Tikhonov (2019), Theorem 1](https://arxiv.org/pdf/1612.08637v1#page=3) treats doubling at the origin for symmetric convex bodies. [Gorbachev–Ivanov (2018), Theorem 1](https://doi.org/10.22405/2226-8383-2018-19-2-90-100) treats the centered weighted version on the half-line.

This is a result for the actual translate class, not the broader coefficient-majorant problem of Logan (see also [Montgomery–Tenenbaum (2014)](https://doi.org/10.1007/s10474-014-0457-6)). No claim is made about the exact value of $C(T)$ or sharpness at integral $2T$.

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.
