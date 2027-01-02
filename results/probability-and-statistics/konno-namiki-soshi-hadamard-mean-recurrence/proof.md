Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1599

# The exact mean recurrence of the Hadamard walk (2003)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 26 December 2026; revised 2 January 2027.

## Abstract

We prove the mean-coefficient recurrence $b_{n+1}=a_n+1$ conjectured by Konno, Namiki and Soshi (2003) for the Hadamard walk. A finite Laurent identity gives the projected recurrence for any homogeneous two-state unitary coin, with generating functions, finite Legendre sums and fixed-coin asymptotics including constant terms. Earlier existence and leading asymptotics are credited to Konno.

Konno, Namiki and Soshi [3] ([version 3, 10 May 2003, §4, p. 10](https://arxiv.org/pdf/quant-ph/0205065v3#page=10); final article 2004) ask whether the two coefficients in the Hadamard walk mean satisfy $b_{n+1}=a_n+1$ for every $n\ge1$. Their earlier 2002 versions asked only for existence of mean coefficients and credited Konno's moment theorem [2] with resolving that question. The 2002 coefficient convention uses half the conjugate-pair expression, so its second coefficient is twice the coefficient in version 3. In the 2003 version the convention is
$$
 \mathbb E X_n^\varphi=-a_n(|\alpha|^2-|\beta|^2)-b_n(\overline\alpha\beta+\alpha\overline\beta),
 \qquad \varphi=(\alpha,\beta)^T,\quad \|\varphi\|=1.
$$
Here $X_n^\varphi$ is the position at time $n$ of the walk started at the origin in the normalized coin state $\varphi$. The coin's first output coordinate shifts left and the second right.

**Theorem.** The Hadamard coefficients satisfy $b_{n+1}=a_n+1$ for every $n\ge1$. For any homogeneous two-state unitary coin $C$, project its negative first-moment matrix onto $Z=\mathrm{diag}(1,-1)$ and $V=C^*ZC$ by half the trace, obtaining $A_n,B_n$. Then $B_{n+1}=1+A_n$ for $n\ge0$, and $(A_n,B_n)=(a_n,b_n)$ for the Hadamard coin. They depend only on $r=|C_{11}|$; set $s=\sqrt{1-r^2}$. The generating functions and finite sums below include $r=0,1$. For every fixed $0<r<1$,
$$
 A_n=(1-s)n-s/2+O_r(n^{-1/2}),\qquad
 B_n=(1-s)n+s/2+O_r(n^{-1/2}).
$$

**Proof.**

Write $P=\operatorname{diag}(1,0)$, $Q=\operatorname{diag}(0,1)$, $Z=P-Q$, and $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The Laurent variable $u$ represents translation to the right by one unit. For a fixed unitary $2\times2$ coin $C$, set
$$
 S(u)=u^{-1}P+uQ,\qquad U=S C,\qquad V=C^* Z C.
$$
All polynomials below have matrix coefficients. Their adjoint is $(\sum_j u^j M_j)^*=\sum_j u^{-j}M_j^*$; multiplication is ordinary convolution with ordered matrix products. The coefficient at $u^x$ of $U^n$, denoted $M_n(x)$, satisfies
$$
 M_{n+1}(x)=P C M_n(x+1)+Q C M_n(x-1),\quad M_0(x)=\mathbf1_{x=0}I.
$$
Thus $M_n(x)\varphi$ is the actual wave amplitude at position $x$, with the first output coordinate shifted left and the second right. Since $S^*S=SS^*=I$, $U$ is unitary as a Laurent polynomial. Its constant coefficient identity $[u^0](U^{*n}U^n)=\sum_x M_n(x)^*M_n(x)=I$ proves normalization of the Born probabilities $\|M_n(x)\varphi\|^2$.

Define the derivation $D(\sum_j u^j M_j)=-\sum_j j u^j M_j$. The Leibniz rule follows on monomials from $-(i+j)=-i-j$ and extends by finite addition. Then $S^*DS=Z$ and $U^*DU=V$; also $UVU^*=Z$ and $V^2=I$. Set $K_n=U^{*n}D(U^n)$ and let $\overline K_n=[u^0]K_n$. These choices isolate the position weighting:
$$
 \overline K_n=-\sum_x xM_n(x)^*M_n(x),\qquad
 \mathbb E X_n^\varphi=-\varphi^*\overline K_n\varphi.
$$
In particular $\overline K_n$ is Hermitian. The recurrence follows directly from Leibniz and unitarity:
$$
 K_{n+1}=V+U^*K_n U,\quad K_0=0.
$$
The scalar functional $\mathcal T(F)=\tfrac12\operatorname{tr}([u^0]F)$ is cyclic, because each contributing coefficient product is $A_jB_{-j}$ and ordinary matrix trace is cyclic. Define $A_n=\mathcal T(ZK_n)$, $B_n=\mathcal T(VK_n)$. Both are real since the constant coefficient of $K_n$ and the constant matrices $Z,V$ are Hermitian. Then
$$
 B_{n+1}=\mathcal T(V^2)+\mathcal T(VU^*K_nU)=1+\mathcal T(UVU^* K_n)=1+A_n.
$$
This is the claimed trace relation for all unitary coins, including $n=0$. Also $\mathcal T(K_{n+1})=\mathcal T(V)+\mathcal T(K_n)=\mathcal T(K_n)$, so $\overline K_n$ is traceless. For a real coin, each $M_n(x)$ is real; hence $\overline K_n$ is real symmetric and traceless. In the Hadamard case $C=H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$, $V=X$, so $\overline K_n=A_n Z+B_n X$. Substituting in the first moment gives the source's formula with $a_n=A_n$, $b_n=B_n$, proving the conjecture. The two coefficients are unique, by considering the normalized initial states $(1,0)$ and $2^{-1/2}(1,1)$.

### Exact correlations for a homogeneous coin

Write $r=|C_{11}|$, $s=\sqrt{1-r^2}$. For $0<r<1$ the elementary two-coordinate unitary equations give unit-modulus $u_0,v_0,w$ such that
$$
 C=\operatorname{diag}(u_0,v_0)\,T C_r T^*,\quad C_r=\begin{pmatrix}r&s\\s&-r\end{pmatrix},\quad T=\operatorname{diag}(w,1).
$$
Indeed let $u_0=C_{11}/r$, $v_0=-C_{22}/r$, $w=C_{12}/(u_0s)$. Norms of the rows and columns imply $|C_{22}|=r$, $|C_{12}|=|C_{21}|=s$; their orthogonality yields $C_{21}=v_0\overline w s$. Put $u_0=e^{i\zeta}$, $v_0=e^{i\eta}$, $\chi=(\eta-\zeta)/2$, $\gamma=e^{i(\zeta+\eta)/2}$. Evaluating a Laurent polynomial at $u=e^{ik}$ is multiplicative and respects adjoint. The shift matrix is $e^{-ikZ}$; the phase factorization gives
$$
 U_C(k)=\gamma T U_{C_r}(k+\chi)T^*,\qquad V_C=T V_{C_r}T^*.
$$
A global phase cancels from every conjugation, and conjugation by $T$ preserves trace, while $T$ commutes with $Z$. The constant coefficient of a finite Laurent polynomial is its normalized Fourier average over $[0,2\pi]$, as $(2\pi)^{-1}\int_0^{2\pi}e^{ijk}dk=\mathbf1_{j=0}$. The shift of integration variable does not change it. Thus $A_n,B_n$ depend only on $r$; the full mean matrix is conjugated by $T$. We may calculate for the real coin $C_r$.

Using the other order in the Leibniz rule gives $K_{n+1}-K_n=U^{*n} VU^n$. Hence
$$
 B_n=\sum_{j=0}^{n-1}\overline c_j,\qquad c_j(k)=\tfrac12\operatorname{tr}(V U(k)^{*j}V U(k)^j),
$$
where the bar is normalized Fourier averaging. To compute these correlations, use $M=iU(k)$ (the scalar phase is immaterial) and $\theta=\arccos(r\sin k)$. Directly from $C_r$ one has $M^*M=I$ and $M+M^*=2\cos\theta I$. Since $r<1$, $\sin^2\theta=1-r^2\sin^2k>0$. Put $J=(M-\cos\theta I)/\sin\theta$; then $J^*=-J$ and $J^2=-I$ by the two preceding identities. The addition formulas for sine and cosine now imply, by induction,
$$
 M^j=\cos(j\theta)I+\sin(j\theta)J.
$$
Expanding the correlation, the two cross traces cancel, by cyclicity and $V^2=I$. Thus $c_j=\cos^2(j\theta)+d\sin^2(j\theta)$ for a scalar $d=-\tfrac12\operatorname{tr}(VJVJ)$ independent of $j$. But $c_1=\tfrac12\operatorname{tr}(ZV)=2r^2-1$ from $UVU^*=Z$ and $V=(2r^2-1)Z+2rsX$. Solving for $d$ gives the convenient real formula
$$
 c_j(k)=1-\frac{2s^2\sin^2(j\theta)}{1-r^2\sin^2k}=\rho(k)+(1-\rho(k))\cos(2j\theta),\quad
 \rho(k)=1-\frac{s^2}{1-r^2\sin^2k}.
$$
The fraction $s^2/(1-r^2\sin^2 k)$ lies between 0 and 1, so $|c_j|\le1$. This expresses the correlations without choosing a rotation axis.

### Generating functions and exact sums

Set $Q_r(z)=1-2(2r^2-1)z+z^2$. Since $\cos(2\theta)=2r^2\sin^2k-1$, the real geometric cosine series gives, at $0\le z<1$,
$$
 \sum_{j\ge0}c_j(k)z^j=\frac1{1-z}\left(1-\frac{2s^2 z(1+z)}{(1+z)^2-4zr^2\sin^2 k}\right).
$$
It is uniformly dominated over $k$ by the summable geometric series, so one may integrate termwise. For the denominator put $a=(1+z)^2-2zr^2$, $b=2zr^2$; it equals $a+b\cos(2k)$, with $a>|b|$ and $a^2-b^2=(1+z)^2Q_r(z)$. The elementary reciprocal integral is $(2\pi)^{-1}\int_0^{2\pi}(a+b\cos t)^{-1}dt=(a^2-b^2)^{-1/2}$. For a nonsingular primitive, let $d=\sqrt{a^2-b^2}$ and use $d^{-1}[t-2\arctan(b\sin t/(a+d+b\cos t))]$; differentiation and $d^2=a^2-b^2$ verify it, and the arctangent vanishes at both endpoints. Periodicity allows replacing $t$ by $2k$ in the average. Therefore
$$
 \sum_{j\ge0}\overline c_j z^j=\frac1{1-z}\left(1-\frac{2s^2z}{\sqrt{Q_r(z)}}\right).
$$
Summing the increments of $B_n$ and using $B_0=0$ yields
$$
\begin{aligned}
 \sum_{n\ge0}B_n z^n&=\frac{z}{(1-z)^2}\left(1-\frac{2s^2z}{\sqrt{Q_r(z)}}\right),\\
 \sum_{n\ge0}A_n z^n&=\frac{z}{(1-z)^2}\left(1-\frac{2s^2}{\sqrt{Q_r(z)}}\right).
\end{aligned}
$$
The second equality is the recurrence. At $r=0$ the coin is antidiagonal, so $V=-Z$ and conjugation by $U$ sends $Z$ to $-Z$. The direction alternates: $B_n$ is 1 for odd $n$ and 0 for even $n$, and $A_n=-B_n$. At $r=1$ the coin is diagonal, $V=Z$, and $U$ commutes with $Z$, so $A_n=B_n=n$. Direct geometric summation gives the same real generating functions at these endpoints.

To identify the coefficients, use the standard Legendre sequence $P_0(x)=1$, $P_1(x)=x$,
$$
 (j+2)P_{j+2}(x)=(2j+3)xP_{j+1}(x)-(j+1)P_j(x).
$$
Here $P_j(x)$ denotes a polynomial, not the coordinate projection $P$ used above. Its classical generating function for $x\in[-1,1]$ and $|z|<1$ is
$$
 \sum_{j\ge0}P_j(x)z^j=(1-2xz+z^2)^{-1/2}
$$
([5], Eq. 18.12.11). Multiplication by $z/(1-z)^2=\sum_{n\ge0}nz^n$ on the real interval $0\le z<1$ gives the coefficient sequences below. Equality of convergent power series on this interval determines the coefficients: a series vanishing there has constant term zero by taking $z\downarrow0$; divide by $z$ and repeat. The convergence of each remaining tail near zero follows from convergence at a fixed strictly positive radius inside the disk. Hence
$$
\begin{aligned}
 A_n&=n-2s^2\sum_{j=0}^{n-1}(n-j)P_j(2r^2-1),\\
 B_n&=n-2s^2\sum_{j=0}^{n-2}(n-1-j)P_j(2r^2-1).
\end{aligned}
$$
Empty sums are zero, including the cases $n=0,1$ where appropriate. The same classical Legendre identity holds for complex $|z|<1$ with the branch normalized to 1 at zero. Indeed $1-2xz+z^2$ cannot lie on the nonpositive real axis in that disk: if its imaginary part vanishes then $\operatorname{Im} z=0$ or $\operatorname{Re} z=x$. In the first case its real part is at least $(1-|\operatorname{Re}z|)^2>0$; in the second it is $1-|z|^2>0$. Thus the principal inverse square root is the normalized branch. The same Cauchy-product computation using the identified coefficients yields both generating functions throughout the complex disk.

Since $V=(2r^2-1)Z+2rsX$ and the matrix in the real gauge is real symmetric and traceless, for $0<r<1$ it equals
$$
 \overline K_n=A_n Z+\frac{B_n-(2r^2-1)A_n}{2rs}X.
$$
Conjugating by $T$ recovers the general coin. For the Hadamard coin, $Q_r(z)=1+z^2$ and $2s^2=1$, giving the particular generating functions for $a_n,b_n$. For any nondegenerate coin $B_n$ is a projection on the matrix direction $V$, not necessarily on $X$.

### Next-order asymptotics

The finite cosine sum gives a direct real-variable route. Write $d(k)=1-r^2\sin^2 k=\sin^2\theta(k)$. For $0<r<1$ we have $\sin\theta(k)>0$. Telescoping the identity
$$
 2\sin\theta\cos(2j\theta)=\sin((2j+1)\theta)-\sin((2j-1)\theta)
$$
gives
$$
 \sum_{j=0}^{n-1}\cos(2j\theta)=\frac{\sin((2n-1)\theta)+\sin\theta}{2\sin\theta}.
$$
Substituting this in the correlation sum for $B_n$ yields
$$
\begin{aligned}
 B_n={}&\left(1-\overline{\frac{s^2}{d}}\right)n
 +\frac12\overline{\frac{s^2}{d}}\\
 &+\frac1{2\pi}\int_0^{2\pi}\frac{s^2}{2\sin^3\theta(k)}
                      \sin((2n-1)\theta(k))\,dk .
\end{aligned}
$$
Apply the reciprocal integral above with $a=1-r^2/2$, $b=r^2/2$ to obtain $\overline{s^2/d}=s$, since $a^2-b^2=1-r^2=s^2$. The amplitude in the last integral is smooth for fixed $0<r<1$. The phase derivatives are
$$
 \theta'(k)=-\frac{r\cos k}{\sqrt{d(k)}},\qquad
 \theta''(k)=\frac{r(1-r^2)\sin k}{d(k)^{3/2}}.
$$
They cannot both vanish: at a zero of $\cos k$, one has $|\sin k|=1$. Compactness gives a finite subdivision of the integration interval with either the first derivative or the second derivative bounded away from zero on each piece. The first- and second-derivative van der Corput estimates ([6], pp. 4–5, Lemmas 2.3 and 2.5) bound the primitive of $e^{it\theta}$ uniformly on each piece by $O(t^{-1/2})$ for $t\ge1$. The first-derivative estimate follows by integration by parts, since the second derivative is bounded. In the second-derivative case the derivative is monotone and the standard bound applies with a nonzero lower bound for its derivative. Integration against the smooth amplitude by parts preserves the order: the cost is at most its supremum plus the integral of the absolute derivative. Taking the imaginary part with $t=2n-1$ therefore contributes $O_r(n^{-1/2})$. We conclude
$$
 B_n=(1-s)n+\frac{s}{2}+O_r(n^{-1/2}).
$$
Finally $A_n=B_{n+1}-1$, so
$$
 A_n=(1-s)n-\frac{s}{2}+O_r(n^{-1/2}).
$$
The bound holds for $n\ge1$ with a constant depending on the fixed $0<r<1$; it is not asserted uniformly near the degenerate endpoints. Gauge invariance gives the assertion for every coin of that modulus, and the Hadamard refinement follows by $s=1/\sqrt2$. □

## Related work and scope

For coins with nonzero entries Konno [2], Proposition 2(i) and Theorem 3, already obtained exact moment representations and leading means. In the real gauge the leading coefficient of the $Z$ direction is $1-s$ and that of the $X$ direction is $(s/r)(1-s)$. Projecting onto $V$ gives the same leading coefficient $1-s$ for $B_n$. Neither coefficient existence nor leading terms are new here. Nayak and Vishwanath [4] and Grimmett, Janson and Scudo [1] give Fourier and weak-limit context. The exact formulas and constant terms are given without firstness or a separate original-question count.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/dc094906a4f912d9ea8ddfb902193389e31accad/results/probability-and-statistics/konno-namiki-soshi-hadamard-mean-recurrence/lean) verifies the finite Laurent model, amplitudes, normalization, first moment and coefficient uniqueness, original conjecture (grade A), general trace relation, gauge, endpoints, correlations and real generating functions without extra premises. The full note (grade B) uses three established inputs: the real and complex Legendre generating functions [5] and the generic nondegenerate oscillatory-integral bound [6]. Its phase and amplitude hypotheses are proved for the walk. All 26 modules were independently replayed; 223 audited declarations depend only on standard Lean axioms.

## AI Usage

OpenAI Dot developed the proof and companion calculations and formalized the results.

## AI Reviewers

A separate OpenAI Dot review checked the proof, source, prior results, established inputs and precise scope, and independently replayed all 26 modules.

## Revision history

Finite Laurent differentiation retains cyclic trace; explicit correlations give the generating functions, and real oscillatory integration replaces singularity transfer. Restored formulas leave all claims unchanged. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/konno-namiki-soshi-hadamard-mean-recurrence/note.pdf) remains available.

## References
[1] Geoffrey Grimmett, Svante Janson, and Petra F. Scudo. Weak limits for quantum random walks. *Physical Review E*, 69(2):026119, 2004.
[doi:10.1103/PhysRevE.69.026119](https://doi.org/10.1103/PhysRevE.69.026119)  [arXiv:quant-ph/0309135v1](https://arxiv.org/abs/quant-ph/0309135v1)

[2] Norio Konno. Quantum random walks in one dimension. *Quantum Information Processing*, 1(5):345–354, 2002.
[doi:10.1023/A:1023413713008](https://doi.org/10.1023/A:1023413713008)  [arXiv:quant-ph/0206053v5](https://arxiv.org/abs/quant-ph/0206053v5)

[3] Norio Konno, Takao Namiki, and Takahiro Soshi. Symmetry of distribution for the one-dimensional Hadamard walk. *Interdisciplinary Information Sciences*, 10(1):11–22, 2004.
[doi:10.4036/iis.2004.11](https://doi.org/10.4036/iis.2004.11)  [arXiv:quant-ph/0205065v3](https://arxiv.org/abs/quant-ph/0205065v3)

[4] Ashwin Nayak and Ashvin Vishwanath. Quantum walk on the line. Preprint, 2000.
[arXiv:quant-ph/0010117v1](https://arxiv.org/abs/quant-ph/0010117v1)

[5] NIST. [Digital Library of Mathematical Functions, §18.12: Generating Functions](https://dlmf.nist.gov/18.12.E11). Equation 18.12.11.

[6] Terence Tao. [Lecture notes 8 for 247B](https://www.math.ucla.edu/~tao/247b.1.07w/notes8.pdf). UCLA, Math 247B, Section 1, Oscillatory integrals, 2007.
