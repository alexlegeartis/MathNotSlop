# Proof of the two logarithmic conjugate-series conjectures

Let \(f\in L^1(\mathbb T)\), fix \(x\), and set \(\psi(t)=(f(x+t)-f(x-t))/2\), \(B_n(x)=(2/\pi)\int_0^\pi\psi(t)\sin(nt)\,dt\). Assume \(G(t)=\int_t^\pi|\psi(u)|/u\,du=o(\log(1/t))\). Fix \(k>\pi\) and \(w_n=1/\log(n+1)\).

**First conjecture.** Let \(K_N(t)=\sum_{n\le N}w_n\sin(nt)\), \(K(t)=\lim_NK_N(t)\), and \(d_n=w_n-w_{n+1}\). The sequence \(d_n\) is positive decreasing and \(O(1/(n\log^2(n+1)))\). Telescoping gives
\[
 2\sin(t/2)K(t)=w_1(\cos(t/2)-1)+\sum_{n\ge1}d_n(1-\cos((n+1/2)t)).
\]
For \(m=\lfloor1/t\rfloor\), bound the sum \(n\le m\) by \(Ct^2\sum n^2d_n=O(\log^{-2}m)\) (split at \(\sqrt m\)); for \(n>m\) the nonoscillating mass equals \(w_{m+1}\) and the cosine part is \(O(d_{m+1}/t)\) by Abel. Thus \(K(t)=1/(t\log(k/t))+O(1/(t\log^2(k/t)))\). With \(L=\log(k/t)\),
\(\int_\epsilon^\pi|\psi|/(tL^2)=G(\epsilon)/L(\epsilon)^2+2\int_\epsilon^\pi G/(tL^3)\) converges as \(\epsilon\downarrow0\).
For \(t\ge1/N\), \(|K_N-K|\le C/(t\log N)\) by Dirichlet, giving error \(o(1)\). For \(t\le1/N\), \(|K_N|\le CtN^2/\log N\), while \(\int_0^\delta t|\psi|\,dt\le2\int_0^\delta tG(t)\,dt=o(\delta^2\log(1/\delta))\). Consequently
\[
 S_N=\sum_{n\le N}w_nB_n(x)=\frac2\pi\int_{1/N}^\pi\frac{\psi(t)}{t\log(k/t)}\,dt+C_\psi+o(1),
\quad C_\psi=\frac2\pi\int_0^\pi\psi(t)\left(K(t)-\frac1{t\log(k/t)}\right)\,dt .
\]
The correction is absolutely integrable. The integrals at cutoffs \(1/N\) converge iff the full improper integral does, since the oscillation between \(1/(N+1)\) and \(1/N\) is at most \(G(1/(N+1))/\log(kN)=o(1)\).

**Final conjecture.** The unweighted partial sums \(A_n=\sum_{j\le n}B_j(x)=o(\log n)\) by the same small-\(t\) bound and unweighted sine-sum estimates; this is also the prior Misra result cited by Mohanty and Ray. Abel summation gives \(S_n=w_nA_n+H_n,\ H_n=\sum_{j<n}d_jA_j\), with \(w_nA_n=o(1)\) and each increment of \(H_n\) equal to \(o(1)/(n\log(n+1))\). For \(S(u)=S_{\lfloor e^u\rfloor}\), \(S(u)-S(vu)\to0\) at each fixed \(0<v<1\). Integral comparison bounds the difference by \(C(1+|\log v|)\) uniformly over \(u\ge1\): when \(vu\ge1\), sum \(1/(j\log(j+1))\) over the interval between indices; when \(vu<1\) use \(O(1+\log u)\). For each \(r>0\), the normalized logarithmic Riesz mean is
\[
 R_r(u)=\sum_{\log n\le u}(1-\log n/u)^r w_nB_n(x)
       =r\int_0^1(1-v)^{r-1}S(vu)\,dv .
\]
Dominated convergence gives \(S(u)-R_r(u)\to0\). Thus Riesz summability implies ordinary convergence to the same value.

**Sharpness companion.** For \(0<a<b<1\), let \(I_j=[N_j^{-b},N_j^{-a}]\) be disjoint rapidly lacunary annuli and \(\psi=\cos((N_j+1/2)t)\) there, zero elsewhere. Extend \(f\) oddly with \(x=0\). Then \(G=O(\log(1/t))\). The improper integral of \(\psi/(t\log(k/t))\) converges by integration by parts on each annulus and all its subintervals, bounded by \(O(N_j^{b-1}/\log N_j)\); the remainder against \(K\) is absolutely integrable. On \(I_j\), \(K_{N_j}-K=-w_{N_j}\cos((N_j+1/2)t)/(2\sin(t/2))+O(d_{N_j}/t^2)\). The error costs \(o(1)\) and the leading term paired with \(\psi\) tends to \(-(b-a)/2\) by the cosine square identity. Choose \(N_j\) large enough for small earlier-block Dirichlet errors; then \(M_j>N_j\) large enough for small errors on all first \(j\) annuli. Require \(M_jN_{j+1}^{-a}\to0\), so the remaining support contributes \(o(1)\) to finite kernels on both subsequences (\(|K_N|\le CN\)). The improper \(K\)-integral's remaining contribution also tends to zero. The two subsequential partial-sum limits thus differ by \(-(b-a)/\pi\). This verifies strictness of the little-o condition.

Source: [Mohanty–Ray, CJM 21 (1969), 535–551](https://doi.org/10.4153/CJM-1969-061-x), two conjectures of the unnamed referee on pp. 537 and 551; original p. 550 already covers \(r=1\). See the PDF for related-work and AI-review declarations.

