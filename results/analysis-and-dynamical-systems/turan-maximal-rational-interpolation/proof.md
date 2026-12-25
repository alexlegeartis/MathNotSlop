# Proof of Turán's Problem LXXXII

[Primary question, p. 69](https://real-j.mtak.hu/9373/1/MTA_MatematikaiLapok_1974.pdf#page=71). Let N=p+q+1.

The homogeneous interpolation system has a nonzero polynomial pair. Cancel its common factor, giving coprime A,B. Put d=min(p−deg A,q−deg B), and let m be the number of unmatched nodes. The common factor vanishes at each bad node, so m≤d≤q. There are N−m matches.

Choose ℓ=p+q−d of the matched nodes and impose interpolation at those and at every bad node. The solution space has dimension at least d−m+2, while pairs proportional to A,B in it have dimension d−m+1. For a nonproportional solution P',Q', the cross polynomial BP'−AQ' is nonzero of degree at most ℓ and vanishes at all ℓ chosen good nodes. It is nonzero at all bad nodes, forcing Q' nonzero there. Add a generic multiple of (A,B) times the product of bad-node factors to avoid denominator zeros at the chosen good nodes. The new rational interpolant matches at least ℓ+m.

The larger of N−m and ℓ+m is at least N−ceil(q/2). The bound is attained in the worst case by choosing ceil(q/2) values equal to one, all others zero. A nonzero rational function can match at most p zeros plus the ones. The zero rational function matches the zeros.

For all-nonzero data the reciprocal problem improves the bound to N−ceil(min(p,q)/2), and after ordering the numerator degree at least the denominator degree, an affine transform of the two-valued extremizer proves sharpness. Reciprocal symmetry covers the opposite degree order.

## AI Usage
OpenAI Dot selected the question and developed the dimension exchange argument.

## AI Reviewers
Independent root review of primary question and complete proof; no human peer review or formal verification.
