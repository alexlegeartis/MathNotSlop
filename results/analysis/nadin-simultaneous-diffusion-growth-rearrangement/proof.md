# Proof map

Work on the \(2\pi\)-periodic circle. Nadin's Eq. (48) compares \(k_\lambda(a,\mu)\) with \(k_\lambda(a_*,\mu^*)\), where \(a_*=( (1/a)^*)^{-1}\).

At \(\lambda=0\), project the normalized positive eigenfunction \(1+u\) onto mean-zero functions. For \(A=-(a\,d/dx)'\), the gap \(g\ge\min a\) gives the finite remainder
\[
 |k_0(a,\varepsilon f)+\varepsilon^2\langle f A^{-1}f\rangle|
 \le \frac{2\varepsilon^3\|f\|_\infty\|f\|_2^2}
 {g(g-\varepsilon\|f\|_\infty)}
\]
for centered \(f\). With \(f=\cos x\), integration of the cell equation yields \(I(a,\cos)=\min_C\langle(\sin x-C)^2/a\rangle\).

Set \(a_2=1+\frac12\cos2x\), \(a_1=1-\frac12\cos x=(a_2)_*\), and \(\mu=\varepsilon(2+\cos x)=\mu^*\). Both diffusivities are even, giving \(C=0\). Exact elementary integrals yield \(I(a_2,\cos)-I(a_1,\cos)=3\sqrt3-5\). Both gaps are at least \(1/2\), and the two error bounds total at most \(16\varepsilon^3\) for \(\varepsilon\le1/4\). The strict reversal holds at \(\varepsilon=1/100\) with analytic uniformly positive \(a,\mu\).

Hardy–Littlewood gives a stronger leading-order maximization of \(I\) over all diffusivities equimeasurable with \(1+\delta\cos x\): the integrand \(\sin^2x/a\) is largest under comonotone pairing of \(\sin^2x\) and \(1/a\), realized by \(1+\delta\cos2x\). The centering minimum is attained at zero there, making the bound sharp.

For positive-mean sign-changing growth \(\mu_\varepsilon=\varepsilon\cos x+b\varepsilon^2\), the analytic eigenpair expansion is \(k_\lambda=-D\lambda^2-\varepsilon^2(b+I)+O((|\lambda|+\varepsilon)^3)\), where \(D=1/\langle1/a\rangle\). A global bound \(-k_\lambda\ge D\lambda^2+b\varepsilon^2\) follows by integrating the log-derivative equation and weighted Cauchy–Schwarz. Thus minimizers of \(-k_\lambda/\lambda\) have \(\lambda\asymp\varepsilon\), giving the exact leading speed \(2\varepsilon\sqrt{D(b+I)}+O(\varepsilon^2)\). The harmonic means agree but \(I(a_2)>I(a_1)\), so speed order reverses.

The eigenvalue counterexample has pointwise positive growth; the speed comparison uses sign-changing growth of positive mean. No assertion about source Theorem 5.1, other rearrangement results, or the same-frequency numerical phase comparison. Full proof in [note.tex](note.tex). Independent root mathematical review passed.

