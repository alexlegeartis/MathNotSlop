# Proof

We answer all three numbered Open Questions of de Laubenfels (1983), p.105, by one counterexample. There is a closed densely defined accretive \(A\) on a separable Banach space \(X\) which has an m-accretive extension on a larger isometric space, and every positive resolvent range of \(A\) is complemented in \(X\), yet no operator \(B\supset A\) on \(X\) has \(-B\) generating any strongly continuous semigroup.

**Projection constants.** Put \(E_n=C(\{-1,1\}^n;\mathbb C)\) with supremum norm and \(M_n=\operatorname{span}\{\varepsilon_i:1\le i\le n\}\). Averaging any projection onto \(M_n\) over sign flips yields an equivariant projection of no larger norm. Distinct Walsh characters have distinct translation eigenvalues, so this is precisely the first-Walsh-level Fourier projection. Its norm is \(\mathbb E|\sum_i\varepsilon_i|\), by taking the sign of the kernel at the all-positive point. Hölder, with \(\mathbb ES^2=n\) and \(\mathbb ES^4\le3n^2\), shows this is at least \(\sqrt{n/3}\). Let \(Z_n=E_n/M_n\), \(\pi_n\) the quotient map, and \(L_n\) any linear right inverse. Choose \(\delta_n=\min\{1/n,1/\max(1,\|L_n\|)\}\).

**Ambient contraction extension.** Let \(F_n\) be continuous \(E_n\)-valued functions on \([0,\delta_n]\) vanishing at the right endpoint, with supremum norm. Left translations killed at that endpoint give a contraction semigroup \(S_n(t)\), zero for \(t\ge\delta_n\). Put \(\phi_n(s)=1-s/\delta_n\). On \(Y_n=F_n\oplus_\infty Z_n\), define
\[
T_n(t)(f,z)=\left(S_n(t)f+\int_0^t S_n(t-r)(\phi_n L_nz)e^{-r}\,dr,e^{-t}z\right).
\]
It has generator \(G_n(f,z)=(f'+\phi_n L_nz,-z)\) on the \(C^1\) functions with \(f(\delta_n)=f'(\delta_n)=0\), times \(Z_n\). The integral acts for a time interval of length at most \(\delta_n\), so \(\|T_n(t)\|\le1+\delta_n\|L_n\|\le2\). Thus the coordinatewise operators on the \(c_0\)-sum \(Y\) form a strongly continuous uniformly bounded semigroup, with generator \(G\), by approximation with finite supports. Renorm by \(\|u\|_*=\sup_{t\ge0}\|T(t)u\|_0\), between \(\|u\|_0\) and \(2\|u\|_0\). The new semigroup is contractive.

**Restriction and complemented range.** Let \(X\subset Y\) consist of vectors with \(f_n(0)\in M_n\) for all \(n\), equipped with the inherited renorming. Define \(A=-G\) on \(\{u\in X\cap D(G):Gu\in X\}\). It is closed, accretive, and extends to the m-accretive \(-G\) on \(Y\). Its domain is dense: finite supports are dense; approximate each component uniformly with smooth functions having its prescribed endpoint values, flat near the endpoints, and correct the derivative at zero to \(-L_n z_n\) by a small supported bump. This makes \(Gu\in X\).
For data \((g,w)\in X\), the ambient resolvent at \(\lambda>0\) gives
\[
z_n=w_n/(\lambda+1),\qquad
f_n(x)=\int_x^{\delta_n}e^{-\lambda(s-x)}[g_n(s)+\phi_n(s)L_nw_n/(\lambda+1)]ds.
\]
The data belong to \(\operatorname{Ran}(\lambda I+A)\) iff this output is in \(X\) (then also \(Gu=\lambda u-(g,w)\in X\)). This is the graph
\[
w_n=-(\lambda+1)c_n(\lambda)^{-1}\pi_n\int_0^{\delta_n}e^{-\lambda s}g_n(s)ds,\qquad
c_n(\lambda)=\int_0^{\delta_n}e^{-\lambda s}\phi_n(s)ds.
\]
As \(c_n(\lambda)\ge e^{-\lambda}\delta_n/2\), the graph map is uniformly bounded in \(n\) for each fixed \(\lambda\), preserves vanishing coordinate norms, and replacing \(w_n\) by the displayed value gives a bounded projection onto the range.

**No extension on \(X\).** If \(B\supset A\) generates a strongly continuous semigroup with sign \(-B\), its exponential growth bound yields a uniform estimate on \(\lambda\|(\lambda+B)^{-1}\|_0\) at sufficiently large positive \(\lambda\). Let \(\lambda_n=1/\delta_n\), \(\psi(u)=u(1-u)\), and \(c=\int_0^1e^{-u}\psi(u)du\). Map \(e\in E_n\) into \(X\) as data \(J_ne\) supported in the \(n\)-th component, with \(g_n(s)=c^{-1}\psi(s/\delta_n)e,\ w_n=0\). The maps have uniformly bounded norm. For \(e\in M_n\) the ambient resolvent at \(\lambda_n\) gives \(f_n(0)=e/\lambda_n\), so the output is in \(X\) and \(D(A)\); the resolvent of \(B\) agrees there. Thus for all large \(n\), sending \(e\) to \(\lambda_n\) times the first-function evaluation at zero in coordinate \(n\) of \((\lambda_n+B)^{-1}J_ne\) gives a projection onto \(M_n\) with uniformly bounded norm. This contradicts the lower bound \(\sqrt{n/3}\).

This one example answers all three questions. The larger-space affirmative result of Perelmuter (arXiv:2511.17686v3, Theorem 1) is distinct, as are the original Lumer–Phillips scalar example and de Laubenfels' particular bounded semigroup extension constructions.

