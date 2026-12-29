# No additive deconvolution between finite super-Gaussian orders (2017–2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original conjecture and normalization

For $p>0$, write $X_p$ for the generalized Gaussian with density proportional to $e^{-|x|^p/2}$ and characteristic function $\phi_p$. Dytso and coauthors asked whether $\phi_q(\alpha t)/\phi_p(t)$ fails to be a characteristic function for every finite $2<q\le p$ and every $\alpha>1$:

- [2017 ITA manuscript, Conjecture 1, p. 5](https://devroye.lab.uic.edu/wp-content/uploads/sites/570/2019/09/Dytso_ITA2017.pdf#page=5);
- [2017 ISIT paper, Conjecture 1, p. 428](https://shamai.net.technion.ac.il/files/2017/04/dbs-ISIT2017.pdf#page=3), [doi:10.1109/ISIT.2017.8006563](https://doi.org/10.1109/ISIT.2017.8006563);
- [2018 journal article, Conjecture 2, p. 24](https://d-nb.info/1175844985/34#page=24), with the equivalent additive formulation in [equations (58)–(59), p. 22](https://d-nb.info/1175844985/34#page=22), [doi:10.1186/s40488-018-0088-5](https://doi.org/10.1186/s40488-018-0088-5).

The answer is affirmative: the proposed characteristic function never exists in this range. Specifically, let $U_p$ have density proportional to $e^{-|x|^p}$ and set

$$
F_p(z)=\int_{\mathbb R}e^{-|x|^p}e^{izx}\,dx,\qquad
\psi_p(z)=F_p(z)/F_p(0).
$$

**Theorem.** For $p>q>2$, no $\beta>0$ permits the distributional identity $\beta U_q\overset d=U_p+Y$ with $Y$ independent of $U_p$. For $p=q>2$, no $\beta>1$ permits that identity.

Since $X_p\overset d=2^{1/p}U_p$, the original proposed identity $\alpha X_q\overset d=X_p+Y'$ would give the theorem's identity with $\beta=\alpha\,2^{1/q-1/p}$. The theorem therefore answers the original conjecture. The identity at equal order and scale one, and the infinite-order limiting uniform law, are outside its scope.

## Necessary conditions

For $p>1$, all derivatives of the defining integral for $F_p$ converge uniformly on compact complex disks by domination by $|x|^j e^{-|x|^p+M|x|}$. Thus $F_p$ is entire, even, and real on the real axis.

Suppose the random variable $Y$ of the theorem existed. The characteristic-function product on the real axis gives

$$
 |\psi_q(\beta t)|\le |\psi_p(t)|\qquad (t\in\mathbb R). \tag{1}
$$

For every real $v$, Tonelli's theorem and independence also give

$$
\mathbb E e^{v\beta U_q}
  =(\mathbb E e^{vU_p})(\mathbb E e^{vY}).
$$

The left side is finite and the first factor on the right is finite and positive. Consequently $Y$ has all real exponential moments and $\mathbb E e^{M|Y|}<\infty$ for all $M>0$ because $e^{M|y|}\le e^{My}+e^{-My}$. Its characteristic function is therefore entire. The product identity extends to $\mathbb C$ by uniqueness of analytic continuation, and in particular

$$
 F_p(z)=0\ \Longrightarrow\ F_q(\beta z)=0,\qquad z\in\mathbb C. \tag{2}
$$

We rule out (1) or (2) in all cases.

## Non-even orders

For $p>2$ not an even integer,

$$
 F_p(t)=2\Gamma(p+1)\sin(\pi p/2)t^{-p-1}
             +o(t^{-p-1})\qquad(t\to+\infty). \tag{3}
$$

To prove this, choose a smooth even compactly supported cutoff $\chi$ equal to one near zero and write

$$
 e^{-|x|^p}=\chi(x)(1-|x|^p)+R(x).
$$

On either open half-axis the derivatives of the remainder near zero satisfy $R^{(j)}(x)=O(|x|^{2p-j})$. The derivatives are smooth away from zero and decay at infinity. Let $m=\lfloor p+1\rfloor+1$, so $p+1<m\le p+2<2p+1$. The derivatives through order $m-1$ extend across zero with value zero, and the $m$th derivative is integrable. Integrating by parts $m$ times on the half-lines gives Fourier transform $O(t^{-m})$ for $R$. The transform of $\chi$ is rapidly decreasing.

On $x>0$, compare $x^p\chi(x)$ with $x^p(1+x)e^{-x}$. Their difference has derivatives of order $j$ bounded by $O(x^{p+2-j})$ near zero, since $(1+x)e^{-x}=1+O(x^2)$. The same integrations by parts give $O(t^{-m})$ for its transform; boundary terms vanish. The comparison integral equals

$$
\int_0^\infty x^p(1+x)e^{-x}e^{itx}\,dx
   =\frac{\Gamma(p+1)}{(1-it)^{p+1}}
    +\frac{\Gamma(p+2)}{(1-it)^{p+2}}.
$$

Its real part has leading coefficient $\Gamma(p+1)\cos((p+1)\pi/2)=-\Gamma(p+1)\sin(\pi p/2)$ at $t^{-p-1}$. The negative sign in the cutoff representation and evenness give (3).

Because its leading coefficient is nonzero, $F_p$ has no sufficiently large real zeros and hence only finitely many real zeros. It also has a positive zero. Indeed, otherwise evenness, continuity, and positivity at zero would give $F_p(t)\ge 0$ on $\mathbb R$. By (3), $F_p$ is integrable and Fourier inversion would make $e^{-|t|^p}$ the characteristic function of the probability density $F_p/(2\pi)$. For a corresponding random variable $V$,

$$
 \mathbb E\frac{1-\cos(tV)}{t^2}
   =\frac{1-e^{-|t|^p}}{t^2}\longrightarrow0.
$$

Fatou's lemma gives $\mathbb E V^2/2=0$, a contradiction. This is also a consequence of the original authors' zero-crossing theorem.

We now obtain three cases of the theorem.

1. For $p=q$ not even, take the largest positive real zero $z_*$. By (2), a scale $\beta>1$ would force $\beta z_*>z_*$ to be another zero.
2. For $p>q$ with neither order even, (3) makes the ratio $|\psi_q(\beta t)|/|\psi_p(t)|$ asymptotic to a positive constant times $t^{p-q}$, contradicting (1).
3. For $p$ even and $q<p$ not even, $e^{-x^p}$ and its Fourier transform are Schwartz functions. The numerator has the nonzero polynomial tail (3), again contradicting (1). The original articles already noted this mixed case using analyticity.

## Non-even denominator and even numerator

Suppose $p>q>2$, with $p$ not even and $q$ even. Young's inequality gives

$$
 |F_p(z)|\le \int_{\mathbb R}e^{-|x|^p+|z||x|}\,dx
 \le C e^{C|z|^{p/(p-1)}}.
$$

This entire function has order less than two. If all its zeros were real, (3) and isolation of zeros would give a finite number of zeros in the plane. Hadamard factorization would then write $F_p(z)=P(z)e^{az+b}$ for a nonzero polynomial $P$. Evenness implies $e^{2az}=P(-z)/P(z)$ away from the zero set. A nonconstant exponential cannot be rational, so $a=0$. But a nonzero polynomial cannot tend to zero on the real axis, contrary to (3). Thus $F_p$ has a nonreal zero.

In contrast, the classical real-zero theorem of Pólya says $F_q$ has only real zeros for even integer $q\ge4$. See [Kamimoto's 1999 author preview of joint work with Ki and Kim, Theorem 1.3, pp. 27–28](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1090-4.pdf#page=3) and [Kamimoto–Ki–Kim 2000, doi:10.1090/S0002-9939-99-04970-9](https://doi.org/10.1090/S0002-9939-99-04970-9). Dilation by positive $\beta$ preserves nonrealness, making (2) impossible.

## Even orders: a two-term large-zero expansion

We treat the remaining case where both orders are even integers at least four. The relevant asymptotic expansions are classical, notably [Senouf 1996, Theorem 1.1 and Eqs. (3.19)–(3.20), pp. 1104, 1120](https://davidsenouf.com/wp-content/uploads/2012/02/Asymptotic-and-Numerical-Approximations-of-the-Zeros-of-Fourier-Integrals.pdf), [doi:10.1137/S0036141094272216](https://doi.org/10.1137/S0036141094272216). We derive the two terms needed to track the first nonzero phase correction in our normalization.

For fixed even $p\ge4$ and $t>0$, define

$$
 r_p=\frac{p}{p-1},\qquad
 \theta_p=\frac{\pi}{2(p-1)},\qquad h_p=\sin\theta_p,\qquad
 s_p(t)=(t/p)^{1/(p-1)},\qquad
 \Lambda_p(t)=t s_p(t)=p^{-1/(p-1)}t^{r_p}.
$$

With $\Psi(z)=iz-z^p/p$, the substitution $x=s_p(t)y$ gives

$$
 F_p(t)=s_p(t)\int_{\mathbb R}e^{\Lambda_p(t)\Psi(y)}\,dy.
$$

Shift the contour to $\mathbb R+ih_p$. This is allowed because the integrand is entire and $\operatorname{Re}(\pm R+iv)^p=R^p+O(R^{p-2})$ uniformly for $0\le v\le h_p$. The vertical integrals tend to zero and both horizontal integrals converge absolutely.

Suppress the subscript $p$ on $\theta,h,\Lambda$ temporarily. Along the shifted line the real part of $\Psi(y+ih)$ is $-h-\operatorname{Re}[(y+ih)^p]/p$. Its extrema occur at

$$
 z_j=\frac{h}{\sin\theta_j}e^{i\theta_j},\qquad
 \theta_j=\frac{(2j+1)\pi}{2(p-1)},\quad 0\le j\le p-2,
$$

because the derivative with respect to $y$ is $-\operatorname{Re}[(y+ih)^{p-1}]$. At these points the values are

$$
 -h+\frac{(-1)^j h^p}{p\sin^{p-1}\theta_j}.
$$

The smallest sine occurs precisely at $j=0,p-2$, both even, while every other critical value is strictly smaller. The real part tends to $-\infty$ at both ends of the line. The only two maxima are therefore $z_+=e^{i\theta}$ and $z_-=-e^{-i\theta}$. Both are actual stationary points since $z_\pm^{p-1}=i$. The local contributions are conjugate by $\Psi(-\bar z)=\overline{\Psi(z)}$.

At $z_+$ write

$$
 \Psi(z_+)=-d_p+i\omega_p,\qquad
 d_p=(p-1)\sin\theta/p,\qquad
 \omega_p=(p-1)\cos\theta/p>0,
$$

and set $A=-\Psi''(z_+)=(p-1)e^{i(p-2)\theta}$, which has positive real part. On a sufficiently small fixed symmetric interval along the shifted line centered at $z_+$, Laplace expansion gives

$$
 \int_{\mathrm{interval}}e^{\Lambda\Psi(z)}\,dz
 =
 e^{\Lambda\Psi(z_+)}\sqrt{\frac{2\pi}{\Lambda A}}
 \left(1+\frac{a_p}{\Lambda}+O(\Lambda^{-2})\right), \tag{4}
$$

with the square-root branch positive on positive reals. The correction is

$$
 a_p=\frac{\Psi^{(4)}(z_+)}{8A^2}
       +\frac{5\Psi^{(3)}(z_+)^2}{24A^3}
     =\frac{(p-2)(2p-1)}{24(p-1)}e^{-ip\theta}. \tag{5}
$$

Here is a justification of the error and coefficient. Set $z=z_++v/\sqrt{\Lambda}$, with real $v$. The exponent minus the constant saddle exponent is

$$
 -Av^2/2+\frac{\Psi^{(3)}(z_+)v^3}{6\sqrt{\Lambda}}
         +\frac{\Psi^{(4)}(z_+)v^4}{24\Lambda}+\cdots.
$$

On $|v|\le\Lambda^{1/100}$ the perturbation of $-Av^2/2$ is uniformly small. Taylor expansion through order $\Lambda^{-3/2}$ leaves an error bounded by $\Lambda^{-2}$ times a fixed polynomial in $|v|$, integrable against $e^{-\operatorname{Re}(A)v^2/2}$. The odd terms integrate to zero by symmetry. The order-$\Lambda^{-1}$ term is

$$
 \frac{\Psi^{(4)}(z_+)v^4}{24}
        +\frac{\Psi^{(3)}(z_+)^2v^6}{72}.
$$

The complex Gaussian integral and fourth and sixth moments follow by analytic continuation of the real Gaussian integrals to $\operatorname{Re} A>0$. They give the first expression in (5), and substitution of the derivatives of $\Psi$ gives the second. On the remainder of the small interval the real part of the exponent decreases by at least $c\Lambda|z-z_+|^2$, making its contribution exponentially small after rescaling. Outside the two saddle intervals there is a strict real-part gap on compact sets, and for large $|y|$ the real part is at most $-c'|y|^p$. This proves (4) and the exponentially small relative error from the rest of the contour.

Now set

$$
 \varphi_p=-(p-2)\theta_p/2,\qquad R_p=\operatorname{Re} a_p,\qquad
 \delta_p=\operatorname{Im}a_p
  =-\frac{(p-2)(2p-1)}{24(p-1)}\cos\theta_p<0.
$$

The last equality uses $p\theta_p=\pi/2+\theta_p$. Combining the conjugate saddles, with $\Lambda=\Lambda_p(t)$, yields

$$
\begin{aligned}
 F_p(t)
  &=2s_p(t)\sqrt{\frac{2\pi}{(p-1)\Lambda}}e^{-d_p\Lambda}\\
  &\quad\cdot\left[
      (1+R_p/\Lambda)\cos(\omega_p\Lambda+\varphi_p)
      -(\delta_p/\Lambda)\sin(\omega_p\Lambda+\varphi_p)
      +O(\Lambda^{-2})\right]. \tag{6}
\end{aligned}
$$

The bracket is $(1+R_p/\Lambda)\cos(\omega_p\Lambda+\varphi_p+\delta_p/\Lambda)+O(\Lambda^{-2})$. Hence every sufficiently large positive zero obeys

$$
 \omega_p\Lambda_p(t)+\varphi_p+\delta_p/\Lambda_p(t)
   =(n+\tfrac12)\pi+O(\Lambda_p(t)^{-2}) \tag{7}
$$

for an integer $n$. Conversely, (6) has opposite signs at the two points where $\omega_p\Lambda+\varphi_p=n\pi$ and $(n+1)\pi$, for all sufficiently large $n$. There is at least one zero in each corresponding interval, with the same index $n$ in (7). No uniqueness of a root per phase interval is required.

Define $L_p=\pi/\omega_p$, $c_p=1/2-\varphi_p/\pi$, and $D_p=-\delta_p/\pi>0$. Solving (7) first to leading order and then substituting that leading term in the reciprocal correction gives

$$
 \Lambda_p(t)=L_p(n+c_p)+\frac{D_p}{n+c_p}+O(n^{-2}). \tag{8}
$$

This holds uniformly for all positive zeros in sufficiently large phase intervals. Select one such zero $t_n$ for each sufficiently large $n$.

## Arithmetic of scaled zero inclusion

Assume (2). For each chosen $t_n$, $\beta t_n$ must be a positive zero of $F_q$, with integer phase index $m_n$ as in (7).

### Unequal even orders

Let $p>q\ge4$ be even and put $b=r_q/r_p$, so $1<b<2$. The definitions give

$$
 \Lambda_q(\beta t_n)=K\Lambda_p(t_n)^b,\qquad
 K=q^{-1/(q-1)}\beta^{r_q}p^{b/(p-1)}>0.
$$

Substituting (8) and using the $q$-phase equation (7) gives a constant $C>0$ with

$$
 m_n=C(n+c_p)^b-c_q+O(n^{b-2}).
$$

The relative correction in (8) is $O(n^{-2})$; the additional $q$-phase correction is $O(n^{-b})$, absorbed in the error. The second forward difference of the main term is $O(n^{b-2})$ by the second derivative of $x^b$. The errors themselves tend to zero and their second differences also tend to zero. Therefore the integer $m_{n+2}-2m_{n+1}+m_n$ equals zero for every sufficiently large $n$. This would make $m_n$ eventually affine in $n$, contrary to $m_n\sim C n^b$ with $b>1$.

### Equal even orders

Let $p=q\ge4$ be even and $\beta>1$. Write $A_0=\beta^{r_p}>1$, $L=L_p$, $c=c_p$, and $D=D_p>0$. The inclusion and (8) give

$$
 A_0\Lambda_p(t_n)=\Lambda_p(\beta t_n)
   =L(m_n+c)+\frac{D}{m_n+c}+O(m_n^{-2}).
$$

First $m_n\sim A_0n$. Inserting (8) for $\Lambda_p(t_n)$ gives $m_n+c=A_0(n+c)+O(n^{-1})$. Substituting once more into the reciprocal term yields

$$
 m_n=A_0 n+(A_0-1)c+
      \frac{(A_0-A_0^{-1})D}{L(n+c)}+O(n^{-2}). \tag{9}
$$

The integer differences $m_{n+1}-m_n$ converge to $A_0$. Thus $A_0$ is an integer and the differences eventually equal $A_0$. For some integer $B$, we have $m_n=A_0n+B$ for all sufficiently large $n$. Equation (9) then gives $B=(A_0-1)c$. Subtracting these leading terms, multiplying by $n+c$, and passing to the limit would give $(A_0-A_0^{-1})D/L=0$, impossible.

This last case requires the nonzero first phase correction. The leading progression alone cannot rule out integer dilations in the phase variable. Together the cases prove the theorem.

## Related Work

The [2018 journal article](https://d-nb.info/1175844985/34), Theorem 6 and Appendix K, excludes almost every scale when $2<q<p$: fixing a denominator zero leaves only countably many possible scales where it cancels. Its equal-order discussion appeals to failure of self-decomposability, which does not by itself exclude an individual scale. The [2018 ICSEE sequel, doi:10.1109/ICSEE.2018.8646192](https://doi.org/10.1109/ICSEE.2018.8646192), Theorem 6, repeats the almost-every-scale result. [Salinger's December 2023 PhD thesis, Theorem 2.22, p. 35](https://orca.cardiff.ac.uk/id/eprint/166187/2/Salinger_thesis_corr2.pdf#page=53) lists the conjecture as a theorem's final clause but refers only to the same Appendix K, which does not prove exclusion at every fixed scale. This is an earlier statement, not an earlier proof of the exceptional-scale result.

The earlier exact Fourier asymptotics, including Senouf's first correction, and the classical real-zero theorem are credited above. The contribution is ruling out the necessary scaled zero inclusion at all exceptional scales, not a new special-function expansion. The even-denominator/non-even-numerator case was already noted in the original articles. The separate multiplicative scale-mixture problem in equation (62), the limiting uniform law, and the identity at equal order and scale one are outside the result.

## AI Usage

OpenAI Dot developed the proof, searched the primary sources and related literature, and prepared the exposition.

## AI Reviewers

An independent OpenAI Dot research agent checked the complete Fourier and complex-analytic argument, the exact source formulations, and related literature, and identified additional source and bibliographic attributions. A separate agent recovered the classical asymptotic source and performed targeted priority searches. No formal or human certification is asserted.
