# Proof overview
See [note.tex](note.tex) for the full self-contained proof. Set \(a=d-1\in(-1/2,0)\), \(0<p<1/\gamma\) and use ordinary arithmetic outer weights. Both (1.15) and (1.17) hold with \(g=1\), since the dyadic weights sum as \(n^{1-\gamma p}\). For \(\gamma>1\), the one-term error is \(-a/(v+a)\). At \(\gamma=1\), orthogonality and the binomial-product Taylor estimate yield
\[
\sum_l 2^{-l}\sum_{v=2^l}^{2^{l+1}-1}\|v(\sigma_v^a-f)+aG_l\|_2^2
\le C_a\sum_{k\ge1}k^2c_k^2,\quad G_l=\sum_{1\le k\le2^l}kc_k\phi_k .
\]
Thus the pointwise dyadic strong residual vanishes almost everywhere. For \(p<1\), geometric summation shows that the normalized full strong means are bounded exactly when \(G_l\) is bounded. Construct \(G_l\) unbounded almost everywhere using finite real orthogonal circulants with logarithmically large prefix row sums, independent signed blocks, summable squared coefficients, and placement at indices \(2^h\). This contradicts even the big-\(O\) estimate under all remaining source assumptions.
