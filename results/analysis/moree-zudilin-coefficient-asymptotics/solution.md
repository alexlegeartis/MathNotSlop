# The Moree–Zudilin Coefficient Asymptotics (2009)

Moree and Zudilin asked in [2009, p. 2](https://wain.mi-ras.ru/PS/OPSFA2009-problem.pdf#page=2) where the asymptotic series for the real exponent converges, and how its coefficients grow. For every positive right-hand ratio the series diverges at every nonzero argument. Its coefficients have a factorial scale and an explicit leading oscillation. This is an analytic statement about the real root; the integer Erdős–Moser conjecture is a different question.

[Gallot, Moree and Zudilin (2011), equation (29)](https://arxiv.org/pdf/0907.1356) derive the first coefficients. [Mehdi-Nezhad and Rahimi (2026)](https://arxiv.org/abs/2610.39315) give uniform low-order estimates for the real root. We use Abel–Plana in a form related to the general approach of [Costin and Garoufalidis (2008)](https://numdam.org/articles/10.5802/aif.2373/). For the nonlinear implicit step, the proof below retains multiple complex singularities; compare the factorial-series algebra of [Borinsky (2018)](https://arxiv.org/abs/1603.01236).

**Theorem.** Fix \(b>0\), let \(a=\log(1+1/b)>0\), and let \(c_n=c_n(b)\) be the coefficients of \(k_b(m)/m\sim\sum_{n\ge0}c_n m^{-n}\), where the positive real root \(k_b(m)\) solves
\[
 \sum_{\ell=1}^{m-1}\ell^{k_b(m)}=b m^{k_b(m)}.
\]
Write \(c_1=-a(b+\tfrac12)\), \(\beta_j=2\pi j\) for \(j\ge1\), and define
\[
 S_{j,\sigma}=a\big(1+\log(\beta_j/a)\big)-\sigma i(\beta_j-\pi a/2),\quad
 D_{j,\sigma}=\frac{\exp\{c_1(\log(a/\beta_j)-\sigma i\pi/2)\}}
                   {\beta_j\sqrt{2S_{j,\sigma}/a}},\quad \sigma=\pm1,
\]
where the square root is principal. Put \(\rho=\min_{j\ge1}|S_{j,+}|\) and \(\mathcal J=\{j:|S_{j,+}|=\rho\}\). Then
\[
 \boxed{\displaystyle
 c_n=\frac{\Gamma(n+\tfrac12)}{\sqrt{\pi}\,b(b+1)}
       \sum_{j\in\mathcal J}\sum_{\sigma=\pm1}D_{j,\sigma}\,S_{j,\sigma}^{-n}
       +O_b\!\left(\rho^{-n}\Gamma(n-\tfrac12)\right).}
 \tag{1}
\]
The set \(\mathcal J\) is one index or two consecutive indices, so the leading sum is completely explicit. There is no implied pointwise lower bound through the zeros of this oscillatory leading term. The sharp exponential/factorial scale is exact:
\[
 0<\limsup_{n\to\infty}\frac{\rho^n |c_n|}{\Gamma(n+\tfrac12)}<\infty,\qquad
 \limsup_{n\to\infty}\!\left(\frac{|c_n|}{\Gamma(n+\tfrac12)}\right)^{1/n}
       =\rho^{-1}.
\]
In particular ordinary convergence occurs only at \(\tau=0\). No statement of uniformity in b as b tends to 0 or infinity is intended.

## The Borel transform of the defining sum

Let
\[
 \mathcal F(\tau,p)=\sum_{\ell\ge1}
           \exp\big(p\log(1-\ell\tau)/\tau\big)
\]
where each coefficient is summed over the positive integers. Each such sum converges locally uniformly when the real part of \(p\) is positive. Its constant term is \(F_0(p)=1/(e^p-1)\). On a small disk about a, the first coefficient after the constant is \(F_1(p)=-(p/2)\sum_{\ell\ge1}\ell^2 e^{-p\ell}\). Thus \(F_0'(a)=-b(b+1)\) and \(c_1=-F_1(a)/F_0'(a)=-a(b+1/2)\). The formal root of \(\mathcal F(\tau,p)=b\) is the real-root asymptotic series. To see this, choose a disk about \(a\) with \(\operatorname{Re}p\ge a/2\) and \(|p|\le 3a/2\). On \(|\tau|\le1/(8\ell)\), the exponent differs from \(-p\ell\) by at most \(|p|\ell/14\), so each summand is bounded by \(e^{-c\ell}\) for some \(c>0\). Cauchy's estimate gives a summable \(O_N(m^{-N})\) total Taylor remainder over \(\ell\le m/16\) at \(\tau=1/m\); the other actual terms and the fixed-order coefficient tails are exponentially small in \(m\). The finite sum decreases in \(p\), and its derivative is bounded away from zero near \(a\) by the term \(\ell=1\). Matching the formal truncations with the unique real solution by the mean value theorem identifies every coefficient.

Consider \(T(\tau,p)=\mathcal F(\tau,p+c_1\tau)\), keeping the already determined real c_1 fixed even when p is complex. Its \(n!\)-normalized Borel transform has the following particularly simple version of the coefficientwise Abel–Plana/Lagrange identity:
\[
 \mathcal B T(s,p)=\mathcal B\left[\frac1{p+(1+c_1)\tau}-\frac12\right](s)
          +i\sum_{j\ge1}\sum_{\sigma=\pm1}\sigma e^{c_1 w_{j,\sigma}(s,p)}
                          \frac{\partial y_{j,\sigma}}{\partial s}(s,p). \tag{2}
\]
Here \(w=w_{j,\sigma}(s,p)\) is the inverse near zero of
\[
 g(w;p)=\sigma i\beta_j(e^w-1)-p w,
 \qquad y_{j,\sigma}=\sigma i(e^w-1).
\]
Indeed \(H(x,\tau)=\exp((p+c_1\tau)\log(1-x\tau)/\tau)\) has polynomial-exponential coefficients. Apply [Abel–Plana](https://dlmf.nist.gov/2.10.E2) at each real p near a, and continue the coefficient identities holomorphically to complex p. The non-Fourier integral is the reciprocal in (2), by integrating the derivative of \((1-x\tau)^{p/\tau+c_1+1}\) termwise. For each Fourier term, take \(\psi(y)=\beta_j y-p\log(1-\sigma i y)\), \(y(s)=\psi^{-1}(s)\), and \(D(y)=(1-\sigma i y)^{c_1}\) near zero. Writing \(\psi(y)=y(c+Q(y))\) with \(c=\psi'(0)\), the \(n\)-th coefficient of the term before Borel normalization is
\[
 \sum_{h=0}^n \frac{(-1)^h(n+h)!}{h!c^{n+h+1}}[y^n]D(y)Q(y)^h
 =n![y^n]D(y)(y/\psi(y))^{n+1}.
\]
This comes from the integral of \(e^{-cx}D(x\tau)e^{-xQ(x\tau)}\) term by term. Substitution \(s=\psi(y)\) in the coefficient contour integral gives \(n![s^n] D(y(s)) y'(s)\), proving (2). The formula is paired in \(\sigma\): for \((s,p)\) on any fixed compact bidisk at p=a, the large-j solution of
\[
 w=\operatorname{Log}(1+(s+p w)/(\sigma i\beta_j))
\]
is unique with \(w=O(\beta_j^{-1})\) by contraction, agreeing with the inverse germ at zero. There \(y'=1/\beta_j+O(\beta_j^{-2})\) and \(e^{c_1 w}=1+O(\beta_j^{-1})\), so the paired tail in (2) converges normally on that bidisk.

## The first singularity of each Fourier kernel

We first fix p=a real and \(j,\sigma\). Put \(\xi=\beta_j/a>0\), \(S=S_{j,\sigma}\), and \(w_*=\log(a/\beta_j)-\sigma i\pi/2\). The inverse germ \(w(0)=0\) is holomorphic in \(|s|<|S|\), extends across all points of the circle except S, and has a simple square-root branch there. This statement is about the **initial sheet**, not merely a continuation on some path.

### Case \(\xi\ge e^{-1}\)

Set \(v=e^w\), choose the principal log in the right half-plane and use \(g(v)=\lambda(v-1)-a\log v\), \(\lambda=\sigma i\beta_j\). On \(\operatorname{Re}v>0\), the derivative has real part \(-a\operatorname{Re}(1/v)<0\). Integrating the derivative on the line segment between two points of this convex half-plane proves injectivity there. The image contains s=0. At the boundary \(v=-\sigma i x,\ x>0\), values have imaginary part \(-\sigma(\beta_j-\pi a/2)\) and real part \(\beta_j x-a\log x\). The latter has unique minimum \(a(1+\log\xi)\ge0\) at \(x=a/\beta_j\). The minimum modulus on this half-axis is consequently \(|S|\) at only the critical point \(v_*=e^{w_*}=-\sigma i a/\beta_j\). At the other half-axis, the imaginary-part magnitude alone is \(\beta_j+\pi a/2>|S|\); the strict inequality follows from \((1+\log\xi)^2<2\pi\xi\), since for \(u=1+\log\xi\ge0\) we have \(e u^2 e^{-u}\le4/e<2\pi\). The modulus tends to infinity as \(v\to0\) or \(|v|\to\infty\) in the closed half-plane: the bounded imaginary part of log and its logarithmic size cannot cancel the linear term at infinity. Thus every finite boundary point of the image comes from this boundary calculation, and the open disk \(|s|<|S|\) is in the image. At each point of its circle other than S, inverse points have a subsequential interior limit and the regular local inverse extends. At S there is no interior preimage, since an approach from the half-plane to \(v_*\) would contradict continuity of its inverse if there were, and the radial inverse \(s=(1-\epsilon)S\) must approach the unique boundary preimage \(v_*\).

Put \(z=s/S\). The Taylor expansion \(g(v_*+h)-S=-\beta_j^2 h^2/(2a)+O(h^3)\) shows \(v-v_*=(\sqrt{2a S}/\beta_j)\sqrt{1-z}+O(1-z)\), where the sign is selected by \(\operatorname{Re}(v)>0\) for \(z<1\) real. Here \(\operatorname{Re}\sqrt S>0\) even at \(\xi=e^{-1}\) (S is then purely imaginary and nonzero). Hence
\[
 w-w_*=\sigma i\sqrt{2S/a}\sqrt{1-z}+O(1-z). \tag{3}
\]

### Case \(0<\xi<e^{-1}\)

All critical values of \(g\) in the w-plane are \(S-2\pi i a k\), \(k\in\mathbb Z\). Since \(|\operatorname{Im}S|<a\pi/2\), k=0 is the unique closest. There are no finite asymptotic values of g: if \(|w|\to\infty\) along a continuous curve and g stays bounded, the relation \(\lambda e^w=a w+O(1)\) makes \(\operatorname{Re}w=\log|w|+O(1)\) and \(\operatorname{Im}w\to\pm\infty\), forcing \(e^{i\operatorname{Im}w}\) to have a limit, a contradiction. Local inverses can therefore be lifted along every path avoiding these critical values: an obstruction would make the lift escape to infinity, as a bounded subsequence gives a regular continuation. Monodromy in the simply connected open disk proves analyticity there; the other circle points are regular.

To identify the critical branch at S, put \(V=-(\lambda/a)e^w\), \(\zeta=-(\lambda/a)e^{-(s+\lambda)/a}\); then \(V e^V=\zeta\). At s=0, \(|V(0)|=\xi<e^{-1}\) and \(|\zeta(0)|=\xi<e^{-1}\), so this is the branch in \(|V|<1\) obtained by a unique local inverse from zero in \(\zeta\) (Rouché on \(|V|=1\) proves existence and uniqueness for \(|\zeta|<e^{-1}\)). Along \(s=zS,\ 0\le z<1\), \(|\zeta(s)|=\xi^{1-z}e^{-z}<e^{-1}\) and \(\zeta(S)=-1/e\). The same inverse follows the principal square-root branch at \(-1/e\), as seen first on the real segment \(\zeta\in(-1/e,0)\) and then by the local analytic expansion in \(\sqrt{1+e\zeta}\). Since \(V=-e^{w-w_*}\) near the endpoint, this gives \(w-w_*=-\sqrt{-2S/a}\sqrt{1-z}+O(1-z)\). Here \(\operatorname{Re}S<0\) and \(\operatorname{Im}S\) has sign \(\sigma\), so with principal roots this is exactly (3) again. The relation \(w\to w_*\), rather than another logarithmic lift, follows by continuation of the logarithm from zero: on the open radial segment there are no zeros of V, the argument of \(\zeta\) goes continuously from \(-\sigma(\pi/2+\xi)\) to \(-\sigma\pi\), and the principal inverse has \(|\operatorname{Im}V|<1\), with negative/positive imaginary sign respectively. Equivalently, a limit \(w_*+2\pi i k\) at \(s=S\) would give \(g(w_*+2\pi i k)=S-2\pi i a k=S\), so \(k=0\). Existence of a finite logarithm limit follows since \(V\to-1\neq0\) and the tail lies in a simply connected neighborhood not containing zero.

Thus for both cases all vertical translates on other sheets are accounted for: in the first case the right-half-plane representation proves holomorphy on the initial disk even if critical values of other logarithmic lifts lie inside it; in the second case no other critical value lies there. From (3) and \(g'(w)=a(w-w_*)+O((w-w_*)^2)\), the signed kernel \(i\sigma e^{c_1 w}y'\) has a leading Puiseux term
\[
 D_{j,\sigma}(1-s/S)^{-1/2},
 \quad
 D_{j,\sigma}=-\frac{e^{(c_1+1)w_*}}{a\,\sigma i\sqrt{2S/a}}
             =\frac{e^{c_1 w_*}}{\beta_j \sqrt{2S/a}} . \tag{4}
\]
The remaining terms consist of a constant plus \(O(|1-s/S|^{1/2})\). The inverse's regular extension across the other circle points and the local Puiseux expansion at S put this in a slit \(\Delta\)-domain after rescaling \(s/S\).

## Uniform coefficient estimates in the parameter

The finite set of kernels with \(|S|=\rho\) above has a \(\Delta\)-domain after rescaling each kernel by its own \(S_{j,\sigma}(p)=p(1+\log(\beta_j/p))-\sigma i(\beta_j-\pi p/2)\) for all complex p in a sufficiently small disk at a. To justify the uniform choice, take a slightly smaller fixed \(\Delta\)-domain than at p=a in the variable \(z=s/S_{j,\sigma}(p)\). Away from a small neighborhood of z=1, compactness and the holomorphic inverse function theorem continue the regular branch uniformly in p (local solutions agree when close to the p=a branch, and agree with the germ at zero). At z=1 the simple critical point is holomorphic in p, and the local square-root inverse is holomorphic jointly in p and \(\sqrt{1-z}\), matching the previously chosen regular solution where the two domains overlap. This also gives uniform bounded residuals in (4) at all these p. For the nonminimal kernels with bounded j, their strictly larger initial radii allow a common slightly larger disk \(|s|\le\rho+\delta\) by the same compact regular inverse argument. For the infinite remaining tail use the uniform contraction from §1. Coincident minimal locations cause no difficulty: each kernel is analyzed separately and their coefficients are added.

Apply [Flajolet–Odlyzko, *Singularity analysis of generating functions*, 1990, Theorem 1](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf) to the residual after subtracting the leading Puiseux term and its constant. Uniformity here follows from the same fixed rescaled contour for the compact p-disk and the uniform \(O(|1-z|^{1/2})\) bound. The leading coefficients satisfy \(n![z^n](1-z)^{-1/2}=\Gamma(n+1/2)/\sqrt\pi\) exactly. Consequently
\[
 [\tau^n]T(\tau,a)=
    \frac{\Gamma(n+\tfrac12)}{\sqrt\pi}
      \sum_{j\in\mathcal J}\sum_{\sigma=\pm1}D_{j,\sigma}S_{j,\sigma}^{-n}
    +O_b(\rho^{-n}\Gamma(n-\tfrac12)). \tag{5}
\]
The same uniform transfer on individual kernels, plus the larger disk for the rest, yields constants \(C,C'\) and a fixed small disk about a on which
\[
 |[\tau^n]T(\tau,p)|\le
      C\,\Gamma(n+\tfrac12)\rho^{-n} \exp(C'(n+1)|p-a|). \tag{6}
\]
This uses \(|S_{j,\sigma}(p)|\ge\rho e^{-C'|p-a|}\) when \(|S_{j,\sigma}(a)|=\rho\), because that analytic function is nonzero. Finitely many small n are covered by increasing C. The rational term's Borel transform in (2) is entire, uniformly on any fixed s-disk for p near a.

## From the defining sum to the implicit root

Write the formal root as \(p_{\mathrm{full}}=a+c_1\tau+u(\tau)\), so \(u=O(\tau^2)\). The desired equation is \(T(\tau,a+u)=b\). Put \(d=-b(b+1)\), \(W_n=\rho^{-n}\Gamma(n+1/2)\), and rewrite it as
\[
 u=R(\tau)+\sum_{p\ge1}U_p(\tau)u^p,\qquad
 R(\tau)=-\bigl(T(\tau,a)-b\bigr)/d .
\]
Here \(R=O(\tau^2)\), \(U_1=O(\tau)\), and the higher \(U_p\) are unrestricted formal series. By (6), \(|[\tau^n]R|\le M W_n\) and for suitable fixed \(M,E\),
\[
 |[\tau^n]U_p|\le M E^p W_{n+p}. \tag{7}
\]
For the latter bound choose the Cauchy radius in the parameter variable equal to \(p/(K(n+p))\), where K is large enough for (6) and its disk. Thus the bound before absorbing constants is \(C W_n(eK(n+p)/p)^p\). The inequality \(((n+p)/p)^p\le \binom{n+p}{p}\), and \(\binom{n+p}{p}\Gamma(n+1/2)\le 2^p\Gamma(n+p+1/2)/p!\), give (7). The latter follows by comparing each factor \(n+h\) to \(n+h-\tfrac12,\ 1\le h\le p\). Signs or subtracting d at \(n=0,p=1\) do not affect the bound.

Solve \(u=R(1-\sum_{p\ge1}U_pu^{p-1})^{-1}\) exactly by formal Lagrange inversion in an external variable first, and then substitute \(R(\tau)\):
\[
 u=\sum_{q\ge1}\frac{R^q}{q}
       [x^{q-1}]\left(1-\sum_{p\ge1}U_p x^{p-1}\right)^{-q}. \tag{8}
\]
The substitution and expansions are valid in the \(\tau\)-adic topology since \(R=O(\tau^2)\), \(U_1=O(\tau)\). On expanding the right-hand factor, a term has q factors R, k factors \(U_{p_i}\), and \(\sum_i p_i=q+k-1\), with multiplier \(\binom{q+k-1}{k}/q\). Let \(T_0=q+k\) be the number of factors. The only term with \(T_0=1\) is R. For any coefficient \([\tau^n]\) in a \(T_0\)-factor term, bound coefficients of R by \(W_\alpha\) with \(\alpha\ge2\) (its index), and those of \(U_p\) by \(W_\alpha\) with \(\alpha=n_i+p\ge2\) by (7) and \(U_1=O(\tau)\). All \(T_0\) weighted indices sum to \(n+T_0-1\).

For clarity, the convolution bound on all these terms is elementary. For fixed \(A=5/2\) there is a \(C_A\) such that
\[
 \sum_{i=0}^d\Gamma(i+A)\Gamma(d-i+A)\le C_A\Gamma(d+A)
\]
for all nonnegative integers d. For \(i\le d/2\), divide by \(\Gamma(d+A)\Gamma(A)\); the quotient is \(\prod_{h=0}^{i-1}(A+h)/(A+d-i+h)\le(3/4)^i\) if \(d\ge2A\), and small d are finite. Use symmetry for the other half. Removing 2 from every weighted index and iterating yields for their full product-sum at most
\[
 C_A^{T_0-1}\rho^{-(n+T_0-1)}
     \Gamma(n-T_0+3/2).
\]
The number of possible compositions \((p_i)\) is at most \(2^{T_0}\) for each \((q,k)\), the multiplier is at most \(2^{T_0}\), and \(\sum p_i=T_0-1\), so counting all q,k and the factors \(M,E\) costs at most \(C_0^{T_0}\) for a fixed \(C_0\). Since all weighted indices are at least two, \(T_0\le n-1\). The total error from \(T_0\ge2\) is
\[
 O_b\!\left(\rho^{-n}\sum_{\ell=1}^{n-2}C_2^\ell\Gamma(n-\ell+\tfrac12)\right)
   =O_b\!\left(\rho^{-n}\Gamma(n-\tfrac12)\right).
\]
Indeed at \(\ell\le n/2\) the ratio to \(\Gamma(n+1/2)\) is at most \((2/n)^\ell\); farther out it is at most \((2/n)^{\lfloor n/2\rfloor}\) since the remaining denominator factors are at least one. This proves \([\tau^n]u=[\tau^n]R+O_b(\rho^{-n}\Gamma(n-\tfrac12))\). Combining with (5) and \(R=(T-b)/(b(b+1))\) proves (1).

## Minimal indices and sharpness

Write \(|S_{j,\sigma}|^2/a^2=Q(\xi_j)=(1+\log\xi_j)^2+(\xi_j-\pi/2)^2\) where \(\xi_j=2\pi j/a\). Then \(\xi Q'(\xi)/2=1+\log\xi+\xi^2-\pi\xi/2\), a strictly increasing function because its derivative \(1/\xi+2\xi-\pi/2\) is positive (at least \(2\sqrt 2-\pi/2\)). Hence \(Q\) decreases and then increases, with one minimum, so at most two neighboring positive j minimize it. Distinct j cannot yield the same complex action (their real parts are distinct). The two signs for one j coincide only when \(\xi_j=\pi/2\), i.e. a=4j. If jat least two and a=4j, then \(\xi_{j-1}\ge\pi/4\) also lies strictly past the minimum of Q (the derivative expression is positive at \(\pi/4\)); thus j itself cannot minimize. One elementary check is \(1+\log(\pi/4)-\pi^2/16>0\), since \(\log x\ge1-1/x\) for x>0 and \(2-4/\pi-\pi^2/16>0\) (use \(3.14<\pi<22/7\)). If a=4, j=1 is the unique minimum, S is positive, and the paired coefficient has a nonzero real numerator proportional to \(\cos(\pi c_1/2)\). In this case \(c_1=-2-4/(e^4-1)\in(-3,-2)\), so the cosine cannot vanish. This also checks the only possible leading cancellation at coincident actions.

In general group equal actions; the coefficients at distinct resulting points on \(|S|=\rho\) are nonzero, including the preceding coincident case. The normalized leading sequence is a finite sum of exponentials \(\sum_\zeta C_\zeta e^{-in\arg\zeta}\). Its mean squared absolute value tends to \(\sum_\zeta |C_\zeta|^2>0\) by summing the geometric progressions of cross terms. Thus its limsup absolute value is positive and finite; the \(O_b(1/n)\) normalized error in (1) does not affect this. This proves both sharp scale assertions and shows why a two-sided pointwise nonoscillatory estimate is not asserted.

For an explicit lower bound across consecutive coefficients, group the actions with equal value and write the normalized leading term as \(\sum_{h=1}^{r} A_h\omega_h^n\), where \(\omega_h=\rho/S_h\) and \(A_h\) is the sum of the corresponding \(D_{j,\sigma}\) values divided by \(\sqrt{\pi}b(b+1)\). With \(L_n=\rho^n c_n/\Gamma(n+\tfrac12)\), one has
\[
\liminf_{n\to\infty}\max_{0\le k<r}|L_{n+k}|
 \ \ge\ 2^{1-r}\max_{1\le h\le r}
      |A_h|\prod_{i\ne h}|\omega_h-\omega_i|.
\]
Indeed, the polynomial \(\prod_{i\ne h}(E-\omega_i)\) in the shift \(E\) kills all terms but \(h\), and its coefficients have sum of absolute values at most \(2^{r-1}\). This complements the upper envelope \(\limsup |L_n|\le\sum_h|A_h|\). There are at most four actions. These bounds concern large-order coefficients; they do not identify the optimal error of truncating the original real-root expansion at an index that increases with \(m\).

## References

1. P. Moree and W. Zudilin, [*Asymptotics related to the Erdős–Moser Diophantine equation*](https://wain.mi-ras.ru/PS/OPSFA2009-problem.pdf), July 2009, p. 2.
2. Y. Gallot, P. Moree and W. Zudilin, [*The Erdős–Moser equation revisited using continued fractions*](https://arxiv.org/abs/0907.1356), Math. Comp., 2011.
3. O. Costin and S. Garoufalidis, [*Resurgence of the Euler–Maclaurin summation formula*](https://numdam.org/articles/10.5802/aif.2373/), Ann. Inst. Fourier 58 (2008), 893–914.
4. P. Flajolet and A. Odlyzko, [*Singularity analysis of generating functions*](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf), SIAM J. Discrete Math. 3 (1990), 216–240.
5. M. Borinsky, [*Generating asymptotics for factorially divergent sequences*](https://arxiv.org/abs/1603.01236), Electron. J. Combin., 2018.
6. E. Mehdi-Nezhad and A. M. Rahimi, [*Uniform estimates for the Erdős–Moser equation and its analogue in arithmetic progressions*](https://arxiv.org/abs/2610.39315), preprint, 2026.

