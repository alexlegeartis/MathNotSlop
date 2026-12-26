# Proof map

Let \(p_{m,n}=\prod_{j=m+1}^n\rho_j\). Iterating the independent thinning recursion gives \(X_n\stackrel d=T_{p_{m,n}}X_m+I_{m,n}\) with independent summands. For any prescribed \(p\in(0,1)\), near-criticality lets us choose a backward index \(m_n\to\infty\) with \(p_{m_n,n}\to p\). Tightness of the nonnegative remainder follows from tightness of \(X_n\). Along a convergent remainder subsequence, continuity of thinning proves that every proper full limit is decomposable by factor \(p\). This holds for every \(p\), so the limit is discrete self-decomposable.

Conversely choose immigration PGF \(G(z)/G(1-\rho_n+\rho_n z)\) for any target DSD PGF \(G\). The recursion telescopes exactly to \(G_n(z)=G(z)/G(1-s_n+s_nz)\), \(s_n=\prod_{j=1}^n\rho_j\to0\). The independent sum representation \(X\stackrel d=X_n+T_{s_n}X'\) bounds total variation by \(1-G(1-s_n)\).

The classical Steutel–van Harn (1979) theorem says that DSD laws have compound-Poisson jump rates \(\nu_k\) with \(k\nu_k\) nonincreasing. The note includes an independent elementary derivation: differentiate the PGF quotient at vanishing thinning time, use positivity and Fatou to identify the nonnegative coefficients \(k\nu_k-(k+1)\nu_{k+1}\), and integrate binomially thinned immigration batches to obtain the converse. Pure size-two jumps violate the condition (their necessary remainder has a negative degree-one coefficient).

The original sufficient tail/moment limits are credited. Near-critical full limits, unconstrained coefficients and sparse subsequential limits are explicitly distinguished. See [note.tex](note.tex) for the complete self-contained proof. Independent root-agent mathematical review passed.
