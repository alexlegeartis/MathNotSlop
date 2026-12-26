# Arbitrary shrinking sets need not differentiate curvature measures at a normal point

Schneider, *Convex Bodies: The Brunn–Minkowski Theory* (1993), Notes for §4.2 Note 5 p.212 ([source chapter](https://doi.org/10.1017/CBO9780511526282.006)), asks whether the curvature differentiation formula for arbitrary shrinking positive-surface-measure Borel subsets remains true at a normal point. This is repeated in the second edition (2014), Notes for §4.5 Note 2.

## Theorem
For every n≥2 there is a strictly convex C^{1,1} body, twice differentiable at all boundary points, smooth except one point p and with all positive principal curvatures bounded above and below, and a decreasing sequence of compact positive-surface-measure boundary subsets, containing p and shrinking to p, on which the asserted formula fails for all m<n−1.

## Proof
Write d=n−1. Modify the lower hemisphere f₀(x)=1−√(1−|x|²) of the unit ball centered at e_n, preserving its upper hemisphere g₀=2−f₀. Choose a smooth nonnegative ψ supported in B(0,1), equalling |u|²/2 for |u|≤1/2. For p_j=2^{−j−3}e₁ and r_j=|p_j|², add the bumps δ r_j²ψ((x−p_j)/r_j) to f₀, with δ>0 sufficiently small. The support balls are disjoint and lie inside |x|<1/4. The resulting f stays below g₀, has D²f≥I/2 and locally Lipschitz gradient, and is twice differentiable at zero with Hessian I because perturbations are o(|x|²) and their gradients o(|x|). Its epigraph intersected with the hypograph of g₀ gives the required body K. The boundary equals the sphere outside the perturbed region. All principal curvatures stay uniformly positive and bounded.

Let P_j be the lower graph over the closed ball B̄(p_j,r_j/4). Here the perturbation Hessian is δI, slopes converge uniformly to zero, and every principal curvature tends uniformly to 1+δ, whereas every principal curvature at p=(0,0) is 1. The graph shape matrix is (I+∇f ∇fᵀ)^{−1/2}D²f(I+∇f ∇fᵀ)^{−1/2}/√(1+|∇f|²). The localized outer normal tube Jacobian on the smooth patches is ∏(1+tκ_i); comparing coefficients in Steiner's formula yields C_m(K,P_j)=∫_{P_j}H_{d−m}dH^d. The single point p has unique normal and hence contributes no curvature mass or surface mass.

Take β_i={p}∪⋃_{j≥i}P_j. They are nested compact shrinking sets of positive surface measure. The curvature ratio is the average of H_{d−m} on the tail patches and converges to (1+δ)^{d−m}≠H_{d−m}(p)=1 if m<d. The m=d ratio is always one.

## Scope
No claim about restricted differentiation bases: Schneider credits Aleksandrov and his earlier 1979 work for such hypotheses. One original question, repeated in second edition. See the TeX note for the full verification.

## AI Usage and Reviewers
OpenAI Dot developed the proof, checked sources and screened priority. The coordinating OpenAI Dot independently verified the source and proof. No human or Lean verification claimed.
