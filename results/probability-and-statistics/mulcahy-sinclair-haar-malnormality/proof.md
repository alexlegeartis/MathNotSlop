# Proof map and verification

1. Gaussian polar decomposition gives the Grassmannian small-ball bound \(2(Ct)^{2k(n-k)}\) without any additive failure term.
2. Principal-angle coordinates give an operator-norm covering with exponent \(2k(n-k)\).
3. Diagonalize \(Q^*DQ\) rather than round block projections. If a commutator is at most \(r\sqrt k\), the columns of \(Q\) are collectively within \(r\sqrt{k}/(\sqrt2\eta)\) of supports of size at most \(\alpha n\). Cover those truncated frames, selecting actual frame representatives at occupied net points. The resulting near-commutation probability is at most \(C^{nk}r^{2k(n-k)-2\alpha nk}\).
4. Independent orbital draws square the small-ball estimate; union with the optimal-dimension projection net leaves exponent \(2k(n-k)-4\alpha nk\ge(1-4\alpha)nk>0\). Complementary projections cover larger ranks.
5. The cut lower bound gives full Hermitian commutation by layer-cake, Cauchy–Schwarz and median splitting.
6. CUE eigenangle counts obey the exact determinant moment generating function. The arcsine image law is atomless, so each fixed narrow spectral interval has expected fraction at most \(\alpha/2\); a Chernoff bound gives exponentially small failure.

The complete derivation is in note.tex. No computational or numerical certificate is required.

Original key: mulcahy-sinclair-2020-arxiv2009.11139-conjecture1.2-haar-real-imag-malnormal
Attempt: probability-2026-12-25-part23:1
Review: independent root mathematical and primary-source PASS (25 December 2026).
Priority screen: exact title/arXiv ID/DOI and semantic modern literature search found no later exact closure, not proof of firstness. Complete official Left to Solve 88,811-row export had zero exact hits. Actual MathNotSlop main blob 9abeae65b72b9100ade2c88e2b3a798137420a38 and historical ledger zero. This is distinct from Vershik's balanced random-commutator problem and does not address the real-orthogonal or exact limiting constants conjectures.
