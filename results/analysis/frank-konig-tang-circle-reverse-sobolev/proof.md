# Finiteness and relaxed attainment of reverse Sobolev inequalities on the circle (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Frank, König and Tang (2021/22), Eq. (7), Theorems 1–2 and p. 4](https://arxiv.org/pdf/2105.05141v1#page=4) studied the infimum
$$
 I_{2s,n}=\inf_{0<u\in H^s(\mathbb S^n)}
 a_{2s}[u]\left(\int_{\mathbb S^n}u^{-2n/(2s-n)}\,d\omega\right)^{(2s-n)/n}.
$$
Their Theorem 1 determines the constant for $0<s-n/2<2$ and positive integral $s-n/2$. For $s>(n+4)/2$ and noninteger $s-n/2$, Theorem 2 excludes strictly positive minimizers, and shows $I_{2s,n}=-\infty$ when $n\ge2$. The remaining question, on p. 4, is

> whether $I_{2s,1}$ is finite or not for $n=1$.

On [p. 5](https://arxiv.org/pdf/2105.05141#page=5), they also raise the possibility of attainment at a nonnegative function with minimum zero and integrable inverse power, regarding its existence as unlikely. The following theorem answers both questions in the full remaining circle range. Strict positivity means positivity at every point. The relaxed class permits zeros but requires integrability of the inverse power, interpreted as infinite on the zero set. We do not determine the numerical value of the sharp constant.

## Theorem

Let $s>5/2$, $t=s-1/2\notin\mathbb N$, and put $m=\lfloor t\rfloor$. On the circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, use the usual arc length, Fourier convention $\widehat{u}_k=(2\pi)^{-1}\int_0^{2\pi}u(\theta)e^{-ik\theta}d\theta$, and define
$$
 \lambda_\ell=\frac{\Gamma(\ell+t+1)}{\Gamma(\ell-t)},\quad
 a[u]=2\pi\sum_{k\in\mathbb Z}\lambda_{|k|}|\widehat u_k|^2,\quad
 L(u)=\int_0^{2\pi}u^{-1/t}d\theta .
$$
These agree with the multiplier and the inverse integral in [Frank–König–Tang, Eqs. (5) and (7)](https://arxiv.org/pdf/2105.05141#page=3). Then
$$
 -\infty < I_{2s,1}:=\inf_{u\in H^s(\mathbb T),\,u>0}
                 a[u]L(u)^{2t}<0.
$$
Moreover there exists nonnegative $u_*\in H^s(\mathbb T)$ with $L(u_*)<\infty$ and $\min u_*=0$ such that $a[u_*]L(u_*)^{2t}=I_{2s,1}$. More precisely, any minimizing sequence in the strictly positive class has a subsequence converging strongly in H^s to such a relaxed minimizer after conformal transformations and positive scalar normalization. This is consistent with the strict nonattainment proved in Frank–König–Tang, Theorem 2.

## Vanishing jets and the null space

Use the real bilinear extension $a[u,v]=2\pi\sum\lambda_{|k|}\widehat u_k\overline{\widehat v_k}$. Since $t\notin\mathbb N$, all λ are finite and nonzero, and as $\ell\to\infty$, $\lambda_\ell\sim\ell^{2t+1}=\ell^{2s}$. Thus the Hilbert inner product obtained by replacing λ by $|\lambda|$ gives an equivalent norm on $H^s$. The resulting form is a nondegenerate difference of the positive and negative spectral Hilbert norms, with finite-dimensional negative subspace.

Write $t=m+\delta$, $0<\delta<1$. For integers $0\le\ell\le m$, $\Gamma(\ell-t)$ has sign $(-1)^{m-\ell+1}$, and for $\ell\ge m+1$, λ is positive. If m even, the negative modes are $\ell=0,2,\ldots,m$, having real multiplicities $1,2,\ldots,2$. If m odd, they are $\ell=1,3,\ldots,m$, each multiplicity 2. In either case the real negative index is exactly $d=m+1$. This count, special to circle harmonics of dimension two, will be saturated by the jet constraints.

### The inverse Green kernel and maximal isotropic derivatives

[Frank–König–Tang, Lemma 3 and its proof](https://arxiv.org/pdf/2105.05141#page=6), give the inverse operator $A_{2s}^{-1}$ in dimension one as convolution with
$$
 K(\theta)=\frac{\Gamma(-t)}{2^{2s}\sqrt\pi\,\Gamma(s)}
       |2\sin(\theta/2)|^{2t}.
$$
This normalization is correct for integration with arc length dθ: its Fourier coefficient is $\widehat K_k=(2\pi\lambda_{|k|})^{-1}$, since A is the multiplier λ. For an elementary check using the beta-function integral of a sine power, the Fourier coefficient of $|2\sin(\theta/2)|^{2t}$ at k is
$$
 (-1)^k\frac{\Gamma(2t+1)}
 {\Gamma(t+1+k)\Gamma(t+1-k)}
 =-\frac{\Gamma(2t+1)\sin(\pi t)}{\pi}
    \frac{\Gamma(|k|-t)}{\Gamma(|k|+t+1)}.
$$
The reflection and duplication identities give the printed Green prefactor as $-[2\,\Gamma(2t+1)\sin(\pi t)]^{-1}$, hence the coefficient stated above. Alternatively this follows directly from their Green formula. No sign of this prefactor will be assumed positive.

Fix a point $\theta_0$ on the circle. For $0\le j\le m$ let
$$
 G_j(\theta)=\left.\partial_\phi^j K(\theta-\phi)\right|_{\phi=\theta_0}
             =(-1)^j K^{(j)}(\theta-\theta_0).
$$
The Fourier decay of $G_j$ is $O(|k|^{j-2s})$. Its H^s sum converges because $2j-2s<-1$, exactly $j<t$. Also for every $u\in H^s$,
$$
 a[G_j,u]=u^{(j)}(\theta_0).
$$
Indeed this holds first for trigonometric polynomials by the Fourier coefficient identity, then by density and the continuity of both sides: $s>m+1/2$. These jet functionals are linearly independent, e.g. choose smooth functions supported in a small chart with prescribed finite Taylor polynomial. Therefore the real subspace $W=\operatorname{span}\{G_0,\ldots,G_m\}$ has dimension $m+1$.

Because $2m<2t$, the function K is C^{2m} near zero and all derivatives through order 2m there vanish. Hence
$$
 a[G_j,G_k]=G_k^{(j)}(\theta_0)=(-1)^k K^{(j+k)}(0)=0.
$$
In particular W is totally isotropic, of dimension equal to the entire negative index.

### Exact positivity and null space under vanishing jets

Let $E_-\oplus E_+$ be the negative/positive spectral decomposition of the real $H^s$ Hilbert space, where the norm on each is induced by $|a|$. The projection $W\to E_-$ is injective: if a vector in W has zero negative component, its form equals the positive norm squared, which vanishes only for zero. Since both dimensions are $d=m+1$, it is a linear isomorphism. Thus $W=\{(x,Tx):x\in E_-\}$ for a linear isometry $T:E_-\to E_+$, by the isotropic pairing identity.

If $u\in H^s$ has every jet $u^{(j)}(\theta_0)=0$ for $j=0,\ldots,m$, then the evaluation identity gives $a[u,W]=0$. Write $u=(x,y)$. Orthogonality means $\langle y,Tz\rangle_{+}=\langle x,z\rangle_-$ for every z, so $T^*y=x$. Write $y=Tx+y_\perp$, with $y_\perp\perp T(E_-)$. Then
$$
                  a[u]=\|y_\perp\|_+^2\ge0,
$$
with equality exactly when $u\in W$. We have therefore proved the following vanishing-jet lemma:
$$
 \boxed{\ u^{(j)}(\theta_0)=0\ (0\le j\le m)
       \ \Longrightarrow\ a[u]\ge0,\quad
       a[u]=0\ \Longleftrightarrow\ u\in W. \ } \tag{J}
$$
[Frank–König–Tang, Proposition 5](https://arxiv.org/pdf/2105.05141#page=9), addresses $0<t<2$, for all dimensions, with one or two jet orders. Hang 2007 Corollaries 3.1–3.2 similarly treat low integer orders. Here all $m+1$ jets in dimension one saturate the signature, making the indefinite-space proof direct; the claim is not generalized to n≥2.

### A nonzero null function has only one high-order zero

Call a point a high-order zero of u if all derivatives through order m at it vanish. Every nonzero $u\in W$ has exactly one such point, namely $\theta_0$.

Indeed for $\theta\ne\theta_0$ write $z=\cot((\theta-\theta_0)/2)$. Away from the pole, $K'(\theta-\theta_0)/K(\theta-\theta_0)=tz$ and $z'=-(1+z^2)/2$. Thus $K^{(j)}=K\,P_j(z)$, where $P_j$ is a real polynomial of degree j by the recurrence
$$
 P_0=1,\qquad P_{j+1}=tzP_j-\tfrac12(1+z^2)P_j'.
$$
The leading coefficient at each iteration is multiplied by $t-j/2>0$ for $j<m$. Consequently each u in W has an expression $K(\theta-\theta_0)P(z)$ off $\theta_0$ with $\deg P\le m$, P nonzero if u nonzero. At every other zero of u, K is smooth/nonzero and z is a local smooth coordinate with nonvanishing derivative, so the zero has finite multiplicity at most m. In particular no other high-order zero exists.

Furthermore $u(\theta_0+h)=O(|h|^{2t-m})$ as h→0, since $K=O(|h|^{2t})$ and $P(\cot(h/2))=O(|h|^{-m})$. For nonzero nonnegative u in W the inverse power $u^{-1/t}$ is not integrable near $\theta_0$, because $2t-m>t$ and $u^{-1/t}\ge c |h|^{-(2t-m)/t}$, with the natural infinity convention at zeros. The sign of K plays no role in this bound. This is precisely the feature of the null space needed for the compactness argument.

## Möbius normalization and uniform inverse integrability

### Center the inverse density, not the function

For an orientation-preserving disk Möbius boundary transformation $\Phi:\mathbb T\to\mathbb T$, let $J_\Phi>0$ be its arc-length Jacobian. Frank–König–Tang, Lemma 3, establishes the conformal action $u_\Phi=J_\Phi^{-t}(u\circ\Phi)$ on $H^s$ and invariance $a[u_\Phi]=a[u]$. It also gives directly $u_\Phi^{-1/t}d\theta=\Phi^*(u^{-1/t}d\theta)$. Therefore $L(u_\Phi)=L(u)$, and the normalized inverse density is pulled back as a probability measure. Scaling u by a positive constant does not change the quotient or normalized inverse measure. The action preserves positivity and smooth changes of variables preserve H^s.

For every strictly positive $u\in H^s$, choose Φ to make
$$
           \int_{\mathbb T}e^{i\theta}u_\Phi^{-1/t}\,d\theta=0. \tag{C}
$$
We use the Hersch normalization as follows. For the nonatomic probability $\nu=u^{-1/t}d\theta/L(u)$, let $M_b(z)=(z+b)/(1+\overline b z)$ for $b$ in the open unit disk. The vector $\Psi(b)=\int M_b(z)d\nu(z)$ is continuous there and extends continuously to the closed disk by $\Psi(b_0)=b_0$ for $|b_0|=1$: as $b\to b_0$, $M_b(z)\to b_0$ for every $z\ne-b_0$, and the exceptional point has zero measure, so bounded convergence gives the asserted limit along every sequence. If Ψ never vanished, $\Psi/|\Psi|$ would retract the closed disk onto its boundary, impossible by the standard no-retraction theorem. Thus for some b, the image probability $(M_b)_\#\nu$ has barycenter zero. Take $\Phi=M_b^{-1}$. Its pullback of ν is exactly this image probability, proving (C). This is the classical Hersch barycenter idea; Hang 2007, §4, already used a related barycenter of u itself in low-order reverse Sobolev arguments. The present choice centers $u^{-1/t}$ rather than u, and exploits (J) and finite-order zeros to allow a relaxed nonnegative minimizer.

### Uniform integrability away from high-order zeros

Suppose $u_j>0$ and $u_j\to u\ge0$ in $C^m(\mathbb T)$. On every compact set $E$ containing no high-order zero of u, we claim that $u_j^{-1/t}$ have uniformly bounded integrals there and, more strongly,
$$
 \sup_{j\ \mathrm{large}} \int_{E\cap\{u_j<\eta\}}u_j^{-1/t}
        \le C_E \eta^{1/m-1/t},\qquad 0<\eta\le\eta_0. \tag{U}
$$
To prove this, cover E by finitely many intervals on each of which either $u$ has a strictly positive lower bound (and so does $u_j$ for large j) or some derivative of order k, $1\le k\le m$, has absolute value uniformly at least c>0, as does the corresponding derivative of $u_j$ for all sufficiently large j.

We justify the sublevel bound on one such interval. For $f\in C^k$ with $|f^{(k)}|\ge c$ and $f>0$, set $B=\{f<\eta\}$ in the interval and let its length be $\ell$. If $\ell>0$, choose $k+1$ increasing points in B separated by at least $\ell/(2k+2)$. For example, greedily select a point within $\ell/(4k+4)$ of the infimum of the remaining set and discard the portion to its left and up to distance $\ell/(2k+2)$ to its right; each discard removes at most $3\ell/(4k+4)$, so after k discards positive measure remains. The mean-value theorem for divided differences supplies $\xi$ between the points with
$$
 \frac{f^{(k)}(\xi)}{k!}
 =\sum_{i=0}^k\frac{f(x_i)}{\prod_{r\ne i}(x_i-x_r)}.
$$
All values f are in (0,η), so $c/k!\le(k+1)\eta((2k+2)/\ell)^k$. Thus $\ell\le C(k,c)\eta^{1/k}$. For η≤1, $1/k\ge1/m$, hence the finite covering gives $|E\cap\{u_j<\eta\}|\le C_E\eta^{1/m}$. The dyadic split into $\eta 2^{-r-1}\le u_j<\eta 2^{-r}$ now bounds the inverse integral by
$$
 C_E\,2^{1/t}\eta^{1/m-1/t}
     \sum_{r=0}^\infty 2^{-r(1/m-1/t)}.
$$
This proves (U), because $m<t$. Where u is positive the inverse functions converge pointwise, and their only possible concentration can occur at high-order zeros; if there are none, the sublevel estimate also implies u's zero set has measure zero (or directly its zeros are locally isolated), and (U) gives $u_j^{-1/t}\to u^{-1/t}$ in L^1 by truncation. This derivation does not need endpoint Hölder embedding $H^{t+1/2}\to C^{m,t-m}$, only compact embedding into C^m.

## Finiteness and existence

### Negative test functions

First $I_{2s,1}<0$. If m is even, $\lambda_0<0$, so the constant function is a negative test. If m is odd, m≥3, then $\lambda_0>0$, $\lambda_m<0$, and
$$
 \left|\frac{\lambda_m}{\lambda_0}\right|
 =\prod_{k=0}^{m-1}\frac{t+1+k}{t-k}>m\ge3,
$$
because every factor>1 and the last is $(t+m)/(t-m+1)>m$ for $m<t<m+1$. Hence there exists $0<c<1$ with $1+c\cos(m\theta)>0$ and
$$
 a[1+c\cos(m\theta)]=2\pi\left(\lambda_0+
                  \frac{c^2}{2}\lambda_m\right)<0.
$$
The inverse integral is finite for these strictly positive smooth tests.

### Compactness for any centered sequence of nonpositive energy

Let $u_j>0$ be any sequence with $a[u_j]\le0$. Apply the conformal normalization and positive amplitude rescaling and keep the same symbol, so $\max u_j=1$ and the normalized inverse-density barycenter is zero. Neither action changes the sign of energy or the quotient. From the Fourier coefficients there are constants c>0,C≥0 depending only on s with
$$
 a[v]\ge c\|v\|_{H^s}^2-C\|v\|_2^2 \quad\text{for every real }v\in H^s.
$$
Indeed λ has growth $\ell^{2s}$ and only finitely many negative terms. Thus $\|u_j\|_{H^s}$ is bounded, since a≤0 and $\|u_j\|_2^2\le2\pi$. Pass to a subsequence $u_j\rightharpoonup u$ in H^s and $u_j\to u$ in C^m by compact Sobolev embedding on the circle ($s>m+1/2$); explicitly the C^m norm of Fourier tails is bounded by a constant times $(\sum_{|k|>N}(1+k^2)^{-s}|k|^{2m})^{1/2}\to0$, uniformly on a bounded H^s ball. The limit u is nonnegative with maximum 1. The form is weakly lower semicontinuous since its positive spectral norm squared is lower semicontinuous and its negative spectral part is finite-dimensional weakly continuous. Therefore $a[u]\le\liminf a[u_j]\le0$.

Suppose u had a high-order zero at $\theta_0$. Lemma (J) gives $a[u]\ge0$, so $a[u]=0$ and $u\in W$. The null-space calculation then shows u has exactly one high-order zero and $L(u)=\infty$. Fatou's lemma gives $L(u_j)\to\infty$. For each open neighborhood U of $\theta_0$, its compact complement contains no high-order zero, and by (U) the integrals of $u_j^{-1/t}$ outside U stay uniformly bounded. Consequently the normalized inverse probabilities
$$
       \nu_j = L(u_j)^{-1}u_j^{-1/t}d\theta
$$
converge weakly to the point mass at $\theta_0$. This contradicts (C): their first complex moment vanishes, whereas the point mass has first moment $e^{i\theta_0}$ of modulus one. Thus u has no high-order zero. By (U) on the whole circle, $L(u_j)\to L(u)<\infty$, and the inverse densities converge in L^1.

This proves sequential compactness of the normalized inverse integrals for every sequence of nonpositive energy, with no assumption of bounded quotient. The description of the null space and the barycenter condition exclude concentration at a high-order zero. Low-order zeros instead permit integrability of the inverse power.

### Finiteness

If $I_{2s,1}=-\infty$, select a strictly positive sequence with $a[u_j]L(u_j)^{2t}\to-\infty$; its energy is eventually negative. Normalize as above. Then after passing to a subsequence the inverse integrals remain bounded, while the energies are bounded because $u_j$ are bounded in H^s (or directly by finite negative modes and $\max u_j=1$). Their products therefore cannot tend to $-\infty$, contradiction. This proves finiteness for every previously unresolved $s$.

### Relaxed minimizer and strong compactness

Now take any minimizing sequence in the strictly positive class; its energy is eventually negative by the test functions above, and the compactness argument gives the normalized subsequence $u_j\rightharpoonup u_*$ in H^s, in C^m, with $L(u_j)\to L(u_*)\in(0,\infty)$. Lower semicontinuity yields
$$
        a[u_*]L(u_*)^{2t}\le I_{2s,1}.
$$
The reverse inequality holds since $u_*+\epsilon>0$ in H^s, $a[u_*+\epsilon]\to a[u_*]$, and the inverse integrals increase monotonically to finite $L(u_*)$ as $\epsilon\downarrow0$. Thus by the definition of I, $I\le a[u_*]L(u_*)^{2t}$. Equality proves relaxed existence and, by Frank–König–Tang, Theorem 2, $\min u_*=0$. The original strictly positive class still has no minimizer.

Also the minimizing products and convergence of positive L imply $a[u_j]\to a[u_*]$. Weak convergence makes $a[u_j-u_*]\to0$, by bilinearity and boundedness, and the finite negative spectral component of $u_j-u_*$ tends to zero in its $|a|$-norm. The positive $|a|$-norm therefore tends to zero as well, giving strong convergence in the equivalent H^s norm. This proves the strengthened compactness assertion for minimizing sequences.

## Related work and scope

[Hang (2007), Corollaries 3.1–3.2 and Sections 3.3 and 4](https://arxiv.org/pdf/math/0611894), established lower-order vanishing-point estimates at integer orders and used a conformal barycenter of the function itself. He also established instability and absence of a local extremum at higher integer orders. [Frank–König–Tang (2021/22), Lemma 3, Proposition 5 and Theorem 2](https://doi.org/10.1016/j.jfa.2021.109339), provide the conformal covariance, Green kernel, lower-order vanishing estimates and strict nonattainment. The Hersch barycenter method is classical ([Hersch, 1970](https://www.math.colostate.edu/~clayton/translations/hersch.pdf)). The key distinction here is that the Green-kernel jets saturate the negative signature for every higher order on the circle; combining this with a barycenter of the inverse-power measure excludes concentration.

[König (2026), p. 2](https://arxiv.org/pdf/2504.19939v2#page=2), retains the qualification that failure is known in dimensions at least two in the higher range, and gives stability in the lower intervals. [Gong–Yang–Zhang (2026), Eq. (1.6) and Theorems 1.1–1.2](https://doi.org/10.1016/j.jfa.2026.111380), give another lower-order proof; failure of their displayed gamma constant in the higher range does not determine existence of some finite constant. [Peteranderl (2026), Chapters 2 and 4](https://doi.org/10.5282/edoc.38174), studies a reverse Sobolev-type inequality for the constrained $\sigma_2$-curvature functional in dimension three, not the higher-order circle question.

This result concerns the entire remaining finiteness question on the circle, and proves existence in the relaxed class. The numerical sharp constant, higher-dimensional results and the lower-order inequalities are outside its new conclusions.

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher checked the proof, the precise source question and the related literature within the stated scope.
