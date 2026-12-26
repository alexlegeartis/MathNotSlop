# Fine spectral decompositions need not imply SVEP
**Original questions (1997).** [Boucekkine–Fong, p. 501, Remarks 1–2](https://acta.hu/download.phtml?id=2411#page=9) ask whether Bishop's property (β) and the single-valued extension property (SVEP) pass from finitely many closed invariant subspaces summing to the whole space, and whether such decompositions with arbitrarily small restriction spectra imply decomposability.

**Counterexample.** Let \(U\) multiply by \(z\) on \(L^2(\mathbb T)\), split as \(H_+\oplus H_-\) into nonnegative and negative Fourier modes. Write \(U=\begin{pmatrix}A&C\\0&V\end{pmatrix}\), where \(A,V\) are the forward and backward shifts; \(Cz^{-1}=1\), and \(Cz^{-j}=0\) for \(j>1\).

On \(X=H_+\oplus H_-\oplus H_-\) define
\[
T(h,u,v)=(Ah+Cu+Cv,Vu,Vv).
\]
The closed invariant subspaces \(X_1=H_+\oplus H_-\oplus0\) and \(X_2=H_+\oplus0\oplus H_-\) sum to \(X\); each restriction is unitarily equivalent to \(U\), hence has (β) and SVEP. Yet for \(|\lambda|<1\), \(w(\lambda)=\sum_{n\ge1}\lambda^{n-1}z^{-n}\) is nonzero and analytic, and
\[
T(0,w(\lambda),-w(\lambda))=\lambda(0,w(\lambda),-w(\lambda)).
\]
Thus \(T\) fails SVEP, (β) and decomposability.

For any \(\varepsilon>0\), partition the circle into finitely many measurable arcs with closures of diameter less than \(\varepsilon\), and transport the corresponding reducing subspaces of \(U\) into each of \(X_1,X_2\). These closed invariant subspaces sum to \(X\). Each restriction remains unitary, with spectrum equal to the corresponding closed arc. This refutes the small-diameter criterion as well.

The accompanying note also explains the contraction variant and the exact stabilization of the criterion by a decomposable direct summand, using the classical [Albrecht–Eschmeier quotient theorem](https://doi.org/10.1112/S0024611597000373). Neither original result about the local spectral approximation property is contradicted.
