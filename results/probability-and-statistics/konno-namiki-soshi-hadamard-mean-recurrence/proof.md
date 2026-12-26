# Exact mean recurrence and algebraic generating functions

## 1. Fourier proof, all unitary coins

Let \(Z=\operatorname{diag}(1,-1)\), \(X=\begin{pmatrix}0&1\\1&0\end{pmatrix}\), \(Y=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}\) be the Pauli matrices. For any fixed \(2\times2\) unitary coin \(C\), put \(U(k)=e^{-ikZ}C\), \(V=C^* Z C\). With Fourier convention \(\widehat\psi(k)=\sum_x e^{ikx}\psi_x\), the post-coin conditional shift multiplies by diag(e^{-ik},e^{ik}), hence \(\widehat\psi_n(k)=U(k)^n\varphi\). Finite support at every finite n implies Parseval for the position operator \(-i\partial_k\). Define Hermitian
\[
 K_n(k)=iU(k)^{*n}\frac{d}{dk}(U(k)^n),\quad K_0=0,\quad\overline K_n=\frac1{2\pi}\int_{-\pi}^\pi K_n(k)dk.
\]
Then \(\mathbb E X_n^\varphi=-\varphi^*\overline K_n\varphi\). Use normalized trace inner product \(\langle A,B\rangle=\frac12\operatorname{tr}(AB)\) on Hermitian matrices. Since \(iU^*U'=C^* Z C=V\), differentiating the exact product \(U^{n+1}=U^nU\) yields
\[
 K_{n+1}=V+U^*K_n U,\qquad K_n=\sum_{j=0}^{n-1}U^{*j} V U^j.
\]
Furthermore \(U V U^*=Z\) pointwise because \(e^{-ikZ}\) commutes with Z. Thus with \(A_n=\langle Z,\overline K_n\rangle\), \(B_n=\langle V,\overline K_n\rangle\),
\[
 \boxed{B_{n+1}=1+A_n}
\]
for every n≥0, because \(\frac12\operatorname{tr}(V^2)=1\) and cyclic trace gives \(\langle V,U^*K_n U\rangle=\langle Z,K_n\rangle\). This holds pointwise before integration as well.

For \(C=H\), \(V=X\). Since \(H\) is real, \(U(-k)=\overline{U(k)}\), whence \(K_n(-k)=\overline{K_n(k)}\). Thus the averaged K is real symmetric. It is traceless, since det U(k)^n is constant in k and \(\operatorname{tr}(iU^{*n}(U^n)')=i(\det U^n)'/\det U^n=0\). Therefore \(\overline K_n=A_n Z+B_n X\). Consequently \(A_n=a_n\), \(B_n=b_n\) in the exact source notation, because \(\varphi^*Z\varphi=|\alpha|^2-|\beta|^2\), \(\varphi^*X\varphi=\bar\alpha\beta+\alpha\bar\beta\). The equation proves the whole conjecture. The sign is fixed by \(-i\partial_k\), giving E at n=1 negative cross term, as in source.

## 2. All-time explicit algebraic generating functions

For general C, let \(r=|C_{11}|\in[0,1]\), \(s=\sqrt{1-r^2}\).
Global phase is immaterial for K. After making det C=−1, write
\[
 C=\begin{pmatrix}r e^{i\alpha_0}&s e^{i\beta_0}\\s e^{-i\beta_0}&-r e^{-i\alpha_0}\end{pmatrix}
 =e^{i\alpha_0 Z} T C_r T^*,\qquad
 C_r=\begin{pmatrix}r&s\\s&-r\end{pmatrix},\quad T=e^{i(\beta_0-\alpha_0)Z/2}.
\]
Thus \(U_C(k)=T U_{C_r}(k-\alpha_0)T^*\) up to global phase, \(V_C=T V_r T^*\); all projected mean quantities A,B are unchanged by this gauge and shift of integration. It suffices to treat the real coin \(C_r\), with degenerate r=0,1 included separately/directly.

For r∈(0,1),
\[
 V_r=(2r^2-1)Z+2rs X.
\]
Multiply U by i to obtain an SU(2) matrix
\[
 iU(k)=r\sin k\,I+i\bigl[s\cos k\,X+s\sin k\,Y+r\cos k\,Z\bigr].
\]
Write it as \(\cos\theta\,I+i\sin\theta\,\mathbf n\cdot\boldsymbol\sigma\), \(\cos\theta=r\sin k\), \(\sin\theta=\sqrt{1-r^2\sin^2 k}>0\), \(\mathbf n=(s\cos k,s\sin k,r\cos k)/\sin\theta\).
Conjugation by powers rotates Pauli vectors through angle \(\pm2j\theta\) about \(\mathbf n\); this follows immediately by multiplying Pauli matrices, so the scalar correlation is
\[
 c_j(k)=\langle V_r,U^{*j}V_rU^j\rangle
 =\rho(k)+(1-\rho(k))\cos(2j\theta),\qquad
 \rho=(\mathbf n\cdot(2rs,0,2r^2-1))^2
 =\frac{r^2\cos^2 k}{1-r^2\sin^2 k}.
\]
In particular \(1-\rho=s^2/(1-r^2\sin^2 k)\).
Put \(\bar c_j=(2\pi)^{-1}\int c_j(k)dk\), and \(|z|<1\). Since |c_j|≤1, generating series and integral interchange. With \(t(k)=1-2r^2\sin^2 k\), we have \(\cos2\theta=-t\), and \(\rho=1-2s^2/(1+t)\). Geometric summation gives
\[
 \sum_{j\ge0} c_j(k)z^j
 =\frac{\rho}{1-z}+(1-\rho)\frac{1+zt}{1+2zt+z^2}
 =\frac1{1-z}\left(1-\frac{2s^2 z(1+z)}{1+2zt+z^2}\right).
\]
For real z∈[0,1),
\[
 \frac1{2\pi}\int_{-\pi}^\pi\frac{dk}{(1+z)^2-4zr^2\sin^2 k}
 =\frac1{(1+z)\sqrt{(1+z)^2-4r^2z}}.
\]
This follows by splitting a quadrant and tangent substitution in \(\int dk/(a+b\sin^2 k)\). Both sides are holomorphic in |z|<1, with square-root branch equal to 1 at z=0, so analytic continuation proves identity there. Consequently
\[
 C_\mathrm{corr}(z):=\sum_{j\ge0}\bar c_jz^j
 =\frac1{1-z}\left(1-\frac{2s^2z}{\sqrt{1-2(2r^2-1)z+z^2}}\right).
\]
Since \(B_n=\sum_{j=0}^{n-1}\bar c_j\), \(A_n=B_{n+1}-1\), we conclude
\[
 \boxed{\begin{aligned}
 \sum_{n\ge0}A_n z^n&=\frac{z}{(1-z)^2}
 \left(1-\frac{2s^2}{\sqrt{1-2(2r^2-1)z+z^2}}\right),\\
 \sum_{n\ge0}B_n z^n&=\frac{z}{(1-z)^2}
 \left(1-\frac{2s^2 z}{\sqrt{1-2(2r^2-1)z+z^2}}\right).
 \end{aligned}}
\]
The formulas at r=0 (s=1) follow directly from deterministic toggling left/right, \(B_n=1\) if n odd else zero, \(A_n=-B_n\), and sqrt=(1+z). At r=1, \(s=0,V=Z\), \(A_n=B_n=n\). These agree with continuous endpoint formulas. No division by zero is needed.

Using Legendre polynomials \(P_j\) with generating function \((1-2tz+z^2)^{-1/2}\), this also gives
\[
 A_n=n-2s^2\sum_{j=0}^{n-1}(n-j)P_j(2r^2-1),\quad
 B_n=n-2s^2\sum_{j=0}^{n-2}(n-1-j)P_j(2r^2-1).
\]
The second sum is empty at n=1 and both A_0,B_0=0.
For the real coin with rs>0, \(\bar K_n=A_n Z+D_n X\) by the same reality and trace argument, where
\[
 D_n=\frac{B_n-(2r^2-1)A_n}{2rs}.
\]
For complex coin use \(T(A_nZ+D_nX)T^*\). Thus these two scalars yield the full mean for every initial unit coin state and every homogeneous two-state unitary coin. In Hadamard r=s=1/√2, A=a, B=D=b, and the two functions reduce to
\[
 a(z)=\frac{z}{(1-z)^2}\left(1-\frac1{\sqrt{1+z^2}}\right),\quad
 b(z)=\frac{z}{(1-z)^2}\left(1-\frac{z}{\sqrt{1+z^2}}\right).
\]
The a-coefficients are explicit single finite sums \(\sum_{m=1}^{\lfloor(n-1)/2\rfloor} (-1)^{m+1}(n-2m)\binom{2m}{m}/4^m\) and b from the recurrence. They agree with all 10 displayed values in the source; no reliance on numerical verification.

## 3. Optional fixed-coin next-order asymptotics

For each fixed 0<r<1, put \(\mathcal Q(z)=1-2(2r^2-1)z+z^2\). Its two simple roots are on the unit circle, distinct from 1. At z=1, \(\sqrt{\mathcal Q(1)}=2s\). The numerator \(f(z)=z[1-2s^2/\sqrt{\mathcal Q(z)}]\) of A(z) satisfies \(f(1)=1-s\), \(f'(1)=1-s/2\) (differentiate using \(\mathcal Q'(1)=4s^2\)). Subtract the double and simple poles at z=1:
\[
 A(z)-\frac{1-s}{(1-z)^2}+\frac{1-s/2}{1-z}.
\]
The remainder is analytic near 1 and has only inverse-square-root singularities at the two simple roots, with analytic factors, in a disk of radius 1+ε with outward radial slits from these roots. Standard Darboux/singular coefficient transfer (Flajolet–Sedgewick, *Analytic Combinatorics*, 2009, §VI.5) gives coefficients O_r(n^{-1/2}) (each root contributes its inverse n-th power times O(n^-1/2)). Hence
\[
 A_n=(1-s)n-s/2+O_r(n^{-1/2}),\quad
 B_n=(1-s)n+s/2+O_r(n^{-1/2}),\quad
 D_n=\frac{s}{r}(1-s)n+r/2+O_r(n^{-1/2}).
\]
For the Hadamard coin these are
\(a_n=(1-1/\sqrt2)n-1/(2\sqrt2)+O(n^{-1/2})\),
\(b_n=(1-1/\sqrt2)n+1/(2\sqrt2)+O(n^{-1/2})\).
The leading linear coefficient is already Konno's weak-limit moment, credited; finite-time explicit constants and recurrence accompany the exact question, no separate original count.


