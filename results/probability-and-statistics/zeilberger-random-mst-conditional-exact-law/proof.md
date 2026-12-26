# Proof summary

Let \(G_j\) be the threshold graph containing all present edges of weight at most \(j\), \(C_j\) its component count, and \(E_n=\{G_K\text{ connected}\}\). Classical Kruskal rank gives \(M_K=\sum_{j<K}(C_j-1)\). Put \(r_s(x)=P(G(s,x)\text{ connected})\) and \(a_s(q)=E[C(G(s,q))]\). Gilbert's recurrence is \(r_1=1\), \(r_s=1-\sum_{k<s}{s-1\choose k-1}r_k(x)(1-x)^{k(s-k)}\). Summing component indicators gives \(a_s(q)=\sum_{k=1}^s{s\choose k}r_k(q)(1-q)^{k(s-k)}\).

For shared clocks \(q\le p\), define \(J_s(q,p)=E[C(G(s,q))1_{\{G(s,p)\text{ connected}\}}]\). Every early component lies in a final component. A final component of size \(k\) contributes its internal expected early count with internal connectivity indicator, namely \(J_k\), times \((1-p)^{k(s-k)}\) for all crossing absences; the outside graph is unrestricted. Summing final component contributions gives \(a_s=\sum_{k=1}^s{s\choose k}(1-p)^{k(s-k)}J_k\). Invert the triangular system to obtain \(J_s\) in \(O(n^2)\) operations per threshold. Thus \(E[M_K\mid E_n]=\sum_{j<K}J_n(jp/K,p)/r_n(p)-K\). The normalized EGF gives a finite coefficient identity. As a degree-\(\binom n2\) polynomial in \(q\), \(J_n\) can be interpolated exactly and summed at \(q=jp/K\) by Bernoulli polynomials in \(O(n^4)\) operations, independent of \(K\).

For the full probability generating function define \(A_{j,s}=E[z^{\sum_{t<j}C_t}]\) and \(L_{j,s}=E[z^{\sum_{t<j}C_t}1_{\{G_j\mathrm{\ conn}\}}]\) on \(s\) vertices. Start \(A_{0,s}=A_{j,0}=1\). Split by the stage-\(j\) component containing vertex 1; the exponent of \(z\) adds across components. Then
\[
 L_{j,s}=A_{j,s}-\sum_{k<s}{s-1\choose k-1}(1-q_j)^{k(s-k)}L_{j,k}A_{j,s-k}.
\]
Including \(C_j\) places a factor \(z\) per stage-\(j\) component:
\[
 A_{j+1,s}=\sum_{k=1}^s{s-1\choose k-1}(1-q_j)^{k(s-k)}zL_{j,k}A_{j+1,s-k}.
\]
Both recurrences are triangular in \(s\). The final normalized polynomial is \(z^{-K}L_{K,n}/r_n(p)\), divisible by the apparent denominator \(z^K\). Degree at most \(K(n-1)\), exact scalar interpolation cost \(O(n^3K^2)\).

For uniform continuous weights set \(f(u)=J_n(pu,p)/r_n(p)-1\), with \(f(0)=n-1\), \(f(1)=0\); the continuous mean is its integral. For fixed connected final graph with edge count \(m\), bridge count \(b\), retain edges independently with probability \(u\). Endpoint derivatives of the mean component count are \(-m\) and \(-b\). Thus Euler–Maclaurin for the polynomial \(f\) gives the mean rounding shift \((n-1)/2+E[m-b\mid E_n]/(12K)+O_{n,p}(K^{-3})\). Differentiating connectivity through independent edge parameters yields \(E[m-b\mid E_n]=\binom n2p-p^2r'_n(p)/r_n(p)\). Graphic rank submodularity gives \(f''\ge0\), so the exact trapezoid kernel bounds the total shift beyond \((n-1)/2\) between zero and \(E[m-b\mid E_n]/(8K)\).

For a general common nonnegative present-edge CDF \(H\) with finite mean, the expected MST weight is \(\int_0^\infty f(H(t))\,dt\). All formulas are finite exact arithmetic; no bit-complexity, large-deviation asymptotic, or measured speed claim.

Independent root review checked the source and proofs, including all endpoint cases and normalizations. The original 2025 closed-form mean challenge is one question. The complete law, continuous mean and rounding estimates are companion refinements, not additional historical questions.
