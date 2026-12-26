# Pointwise two-cycles in the normalized Stern sequence (2017)

## Statement

For Stern's sequence s and Fibonacci numbers F₀=0,F₁=1, put fₘ(x)=s(2ᵐ+⌊2ᵐx⌋)/Fₘ₊₂. Both parity subsequences converge for every x∈[0,1]. Both limits are zero outside the non-dyadic rationals with reduced denominator of odd part three. At these exceptions they are positive with ratio φ.

## Proof

Use the column v(n)=(s(n),s(n+1)) and matrices L=((1,0),(1,1)), R=Lᵀ. The state at n=2ᵐ+⌊2ᵐx⌋ is the product of the matrices indexed by the first m binary digits of x, acting on (1,1). The Euclidean norms are ||L||=||R||=φ and ||L²||=||R²||=1+√2<φ².

If the binary expansion contains infinitely many equal adjacent digits, select an infinite disjoint family of equal pairs. With Dₘ their count within the first m digits, the norm is at most √2 φᵐ [(1+√2)/φ²]^Dₘ. Since Fₘ₊₂~φᵐ⁺²/√5 and Dₘ→∞, the normalized state tends zero. This includes dyadic rationals, using terminating zeros. The endpoint x=1 gives numerator 1 directly.

Otherwise the tail is alternating, which is equivalent to being a non-dyadic rational of the form a/(3·2ᵗ). A tail 0101... has two-step matrix RL with eigenvalues φ² and φ⁻² and a positive top eigenvector (φ,1). After t prefix digits let v be the positive state and α its projection coefficient onto that eigenvector. The limit at m=t+2h is C=√5 α/φᵗ⁺¹. On the next step L leaves the first coordinate unchanged, so the other limit is C/φ. A tail 1010... has two-step matrix LR and top eigenvector (1,φ); the first limit is C=√5 α/φᵗ⁺², and the next step R multiplies the leading first coordinate by φ² while the normalization grows by φ, yielding φC. These limits are distinct and positive.

In particular x=1/3 yields f₂ₕ=1 and f₂ₕ₊₁=F₂ₕ₊₂/F₂ₕ₊₃. Thus the original full pointwise convergence assertion is false: the exceptional rational family instead supports two parity limits, with dyadic members removed.

## Source and context

[Coons–Spiegelhofer 2017, Conjecture 1.53, p.32](https://mcoons-math.github.io/CoonsSpiegelhoferBRchap27Jan2017.pdf#page=32); published 2018. Proposition 1.52 already established almost-everywhere convergence. The separate statistical distribution problem was solved by [Bettin–Drappeau–Spiegelhofer (2019)](https://doi.org/10.4171/CMH/460); no new claim is made for it or for general regular sequences. Independent AI mathematical review passed. No human peer review or Lean certification is claimed.
