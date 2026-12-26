# Inconsistent inverses for trigonometrically well-bounded operators

Research led by OpenAI Dot.

**Source.** Earl Berkson, Ian Doust and T. A. Gillespie, *Properties of AC-operators*, Acta Sci. Math. (Szeged) 63 (1997), 249–271, [§7, p. 263](https://acta.hu/download.phtml?id=2382#page=15). They ask whether the consistent-inverses hypothesis in Theorems 6.2–6.3 can be removed for trigonometrically well-bounded operators. Consistency means that the inverse restrictions agree on $L^p\cap L^q$.

**Theorem.** For every $1<p<q<\infty$ one operator $U$ on $L^p(0,\infty)+L^q(0,\infty)$ has trigonometrically well-bounded endpoint restrictions but inconsistent inverses. Set $a=1/q$, $b=1/p$, $d=b-a$, and $c=(a+b)/2$. For each $f\in C_c^\infty(0,\infty)$,
\[
 (U_p^{-1}-U_q^{-1})f(x)
 =-\frac{2id}{\pi}x^{-c}\int_0^\infty y^{c-1}f(y)\,dy .
\]
No intermediate $U_s$, $p<s<q$, is trigonometrically well-bounded, and $U_{1/c}$ is not invertible.

## Proof

Define the strip Blaschke factor
\[
 w(z)=e^{i\pi(z-a)/d},\qquad m(z)=\frac{w(z)-i}{w(z)+i}.
\]
It is analytic on a neighborhood of the closed strip $a\le\Re z\le b$, has modulus one on its boundary and strictly less than one inside. The unique zero is $c$, with $m'(c)=i\pi/(2d)$ and residue of $1/m$ equal to $-2id/\pi$.

On $z=u-i\xi$, $u\in[a,b]$, write $w=\rho e^{i\theta}$, $\rho=e^{\pi\xi/d}$, $\theta=\pi(u-a)/d$. Then
\[
 |\partial_\xi m(u-i\xi)|=\frac{2\pi\rho}{d|w+i|^2}
 \le \frac{2\pi\rho}{d(1+\rho^2)},
\]
integrable in $\xi$. At $u=a$ and $b$, the two boundary symbols have respective continuous monotone arguments $-2\arctan(1/\rho)$ and $2\arctan(1/\rho)$, with range in $[-\pi,\pi]$.

For every $1<s<\infty$, frequency half-line projections $P_v=T_{1_{[v,\infty)}}$ are uniformly bounded on $L^s(\mathbb R)$ by the classical Hilbert transform theorem and modulation. Thus, for smooth bounded $k$ with integrable derivative,
\[
 T_k=k(-\infty)I+\int_\mathbb R k'(v)P_v\,dv,\qquad
 \|T_k\|\le |k(-\infty)|+C_s\|k'\|_1 .
\]
This is a strong integral on each vector since frequency shifts are strongly continuous. It agrees with the usual Fourier multiplier on the dense $L^2\cap L^s$ intersection, where products agree with multiplication of the symbols.

The onto isometry $J_sf(t)=e^{t/s}f(e^t)$ maps $L^s(0,\infty;dx)$ to $L^s(\mathbb R;dt)$. Set
\[
 U_s=J_s^{-1}T_{m(1/s-i\cdot)}J_s .
\]
The derivative estimate proves boundedness. At the two endpoints let $\alpha_s$ be the above monotone real argument and let $A_s$ be the conjugated multiplier by $\alpha_s$. For any polynomial $P$, the symbol $P\circ\alpha_s$ has total variation at most $\int_{-\pi}^{\pi}|P'|$ and initial value at most $|P(-\pi)|+\int_{-\pi}^{\pi}|P'|$. Hence
\[
 \|P(A_s)\|\le C_s'(|P(-\pi)|+\int_{-\pi}^{\pi}|P'|).
\]
This proves well-boundedness; reflexivity of $L^s$ makes it type (B), as recalled in the source p. 250. The multiplier exponential gives $U_s=e^{iA_s}$, precisely the definition of trigonometrically well-boundedness (source p. 261). The inverse is the conjugated multiplier by $1/m(1/s-i\cdot)$, also bounded on the endpoints.

For $f\in C_c^\infty(0,\infty)$, define its Mellin transform $G(z)=\int_0^\infty y^{z-1}f(y)\,dy$. In logarithmic coordinates, $G(u-i\xi)$ is the Fourier transform of $J_s f$ with $u=1/s$. Repeated integration by parts gives rapid decay of $G(u+i\xi)$ uniformly $u\in[a,b]$, since the logarithmic-coordinate functions are smooth with common compact support. Fourier inversion now gives
\[
 U_s f(x)=\frac1{2\pi i}\int_{u-i\infty}^{u+i\infty}x^{-z}m(z)G(z)\,dz .
\]
The expression is independent of $u$ by analyticity and contour shifting. The horizontal segments vanish by rapid decay and boundedness of $m$. Joint density of compact smooth functions in each intersection $L^{s_1}\cap L^{s_2}$ follows by truncation and mollification; norm convergence implies local convergence in measure, so the resulting operators agree there. Define $U(f+g)=U_pf+U_qg$ on the sum space, well-defined and bounded. Each $L^s$, $p\le s\le q$, embeds continuously into that sum space by splitting into $|f|>\|f\|_s$ and the remaining region, giving $p$- and $q$-norms at most $\|f\|_s$. Density gives the stated restrictions.

For inverse endpoints the integrand is instead $x^{-z}G(z)/m(z)$. Its sole interior pole is $c$, and the reciprocal is uniformly bounded for large imaginary parts in the strip. The positive contour orientation traverses the right boundary upwards, the left downwards. Therefore the difference of the endpoint inverse formulas is exactly the residue
\[
 (U_p^{-1}-U_q^{-1})f(x)=-\frac{2id}{\pi}x^{-c}G(c).
\]
This is nonzero for every nonnegative nonzero compact smooth $f$, proving the negative answer.

To show the stronger intermediate assertion, every symbol value $k(\xi_0)=m(1/s-i\xi_0)$ belongs to the spectrum of the corresponding $L^s$ Fourier multiplier. Choose a nonzero Schwartz $h$ with smooth compactly supported Fourier transform and let $h_R(t)=R^{-1/s}e^{i\xi_0t}h(t/R)$. Scaling and modulation give
\[
 \|(T_k-k(\xi_0))h_R\|_s
 =\|\mathcal F^{-1}([k(\xi_0+\eta/R)-k(\xi_0)]\widehat h(\eta))\|_s.
\]
The symbol and its first two derivatives tend uniformly to zero on common compact support. Two integrations by parts give pointwise bound $o(1)/(1+t^2)$ on its inverse transform, whence the norm tends to zero, while $\|h_R\|_s=\|h\|_s>0$. This gives approximate eigenvalues of modulus strictly less than one at every interior exponent, impossible for an exponential of a well-bounded operator by spectral mapping. At $s=1/c,\xi_0=0$, the approximate eigenvalue is zero.

## Related work

Example 7.1 in the 1997 source credits Ransford's general inconsistent-inverse construction (T. J. Ransford, *The spectrum of an interpolated operator and analytic multivalued functions*, Pacific J. Math. 121 (1986), 445–466). It uses a shifted Cesàro operator, not trigonometrically well-bounded endpoints. Theorems 7.2, 7.4 and 8.7 provide positive sufficient hypotheses, not contradicted here. The combined endpoint spectra equal the unit circle, by the approximate-eigenvalue argument and spectral mapping; this separates the plane. The Mellin conjugation depends on the exponent, unlike a common translation-invariant Haar-space multiplier. The Hilbert-transform multiplier bound and reflexive type-(B) theorem are classical tools. Targeted subsequent literature and solution catalog searches revealed no identical result; not an exhaustive precedence claim.

## AI Usage

OpenAI Dot developed the construction, derived the residue formula, wrote the proof and checked the primary question and related work.

## AI Reviewers

An independent OpenAI Dot research review checked the precise source and the strip function, bounded-variation calculus, Mellin consistency, residue orientation and intermediate approximate-eigenvalue proof. No formal verification is claimed.
