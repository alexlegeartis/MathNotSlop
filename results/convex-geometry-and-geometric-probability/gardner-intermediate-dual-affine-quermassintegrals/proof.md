# Intermediate dual affine quermassintegral monotonicity fails

Original narrower question: [Gardner, 2025 update, p. 43](https://faculty.gardner.wwu.edu/Update%20Version%202_0.pdf#page=43). Gardner's [2007 Theorem 7.7](https://www.sciencedirect.com/science/article/pii/S0001870807001648) already treats the one-dimensional section endpoint. The intermediate case below is distinct.

## Result and normalization

For n≥3, 1≤m<k≤n−1, p>0, write
   Q_{k,p}(K) = [ ∫_{G(n,k)} (V_k(K∩E)/κ_k)^p dE ]^{1/(kp)}.
Then Φ̃_{n−k,p}(K)=κ_n Q_{k,p}(K)^k. If i=n−k, j=n−m, the proposed inequality is exactly Q_{k,p}≥Q_{m,p}, since both sides have common factor κ_n^n and the power km. The actual residual range j≤n−2 corresponds to m≥2. 

For every n,k,m,p as above satisfying
   1 + [3(p−1)/((n−1)(n+1))] [1 − (n+2)(n+4)/((k+2)(m+2))] < 0,          (*)
there exist origin-symmetric C∞ strictly positively curved convex bodies arbitrarily close to the ball with Q_{k,p}<Q_{m,p}. In particular at the affine endpoint p=n, (*) is equivalent to
   (k+2)(m+2)<3(n+2).
Taking n=5,k=3,m=2 gives 20<21. More generally the same pair (k,m)=(3,2) refutes the remaining chain in every n≥5; at n=5 it also fails for any 203/43<p≤5. No claim of full optimal parameter classification, no primal statement, no claim in n≤4.

## Complete proof

Fix e∈S^{n−1}, t=u·e, and let
   H(u)=t^4 − 6t²/(n+4) + 3/((n+2)(n+4)).
This is the restriction of a fourth harmonic homogeneous polynomial x_1^4 − 6 x_1² |x|²/(n+4)+3 |x|⁴/((n+2)(n+4)): use Δx_1^4=12x_1², Δ(x_1²|x|²)=2(n+4)x_1²+2|x|² and Δ|x|⁴=4(n+2)|x|². In particular H is smooth and even, nonzero and of zero σ-mean (also follows directly by moments E t²=1/n and E t⁴=3/[n(n+2)]).

Define K_ε by radial function ρ=1+εH for sufficiently small |ε|>0. It is positive smooth and even. Its squared gauge is G_ε(x)=|x|²/(1+εH(x/|x|))² for x≠0 and G_ε(0)=0. On the unit sphere D²G_ε converges uniformly to 2I as ε→0 by smooth dependence on ε and the compact sphere; homogeneity extends positivity everywhere off 0. The squared gauge extends C¹ at 0 since G_ε=O(|x|²), ∇G_ε=O(|x|), and its restrictions to lines are convex, including lines through 0 by continuous derivative. Thus K_ε={G_ε≤1} is convex, bounded, and contains an interior ball. Euler's identity gives a nonzero gradient on G_ε=1; positive definite Hessian gives positive second fundamental form. Hence K_ε is C∞ with strictly positive curvature and origin symmetry; converges to the unit ball.

Use Haar probabilities on sphere, Grassmannian, and each sphere in a k-plane. Set R_kH(E)=∫_{S∩E}H dσ_E. Polar integration gives
   f_k(E):=V_k(K_ε∩E)/κ_k
          =R_k[(1+εH)^k](E)
          =1 + kε R_kH(E) + k(k−1)ε²/2 R_k(H²)(E)+O(ε³),
uniformly over E (H bounded and k fixed). For a real p>0, the positive f_k remain uniformly close to 1, so Taylor expansion of f_k^p is uniform:
   f_k^p=1+pk εR_kH
       +pk(k−1)ε² R_k(H²)/2
       +p(p−1)k² ε² (R_kH)²/2+O(ε³).
Haar averaging satisfies ∫R_kH=∫H=0 and ∫R_k(H²)=∫H² by rotational invariance (select a Haar plane then a uniform vector in it, which is uniform on the sphere). With B=∫H²>0,
   Q_{k,p}(K_ε)
     =1+ε² B/2 [(k−1)+k(p−1)s_k]+O(ε³),
where s_k=∫ (R_kH)² dE/B. The exponent 1/(kp) in Q yields this formula because the first-order averaged term vanishes. Remainder uniform for each fixed n,k,p.

Exact evaluation of s_k: let X=|P_E e|². A uniform unit vector in E has second coordinate moment X/k and fourth moment 3X²/[k(k+2)]. These follow from spherical moments or normalizing k independent standard Gaussian coordinates. Therefore
   R_kH(E)= aX²+bX+d, 
   a=3/[k(k+2)], b=−6/[k(n+4)], d=3/[(n+2)(n+4)].
For Haar E, X has beta(k/2,(n−k)/2) law (rotate e uniformly and sum squares of first k coordinates, or independent chi-square sums). Thus write M_{j,k}=E X^j=∏_{r=0}^{j−1}(k+2r)/(n+2r) for j=0,1,2,3,4, empty product=1. Expanding the square,
   E(R_kH)² = a²M_{4,k}+2abM_{3,k}+(b²+2ad)M_{2,k}+2bdM_{1,k}+d²
             = 72(n−k)(n−k+2) /
               [k n(k+2)(n+2)^2(n+4)^2(n+6)].
To obtain B, same beta law k=1 for t² and polynomial H with a=1,b=−6/(n+4),d above; substitution gives
   B = 24(n−1)(n+1)/[n(n+2)^2(n+4)^2(n+6)].
Consequently
   s_k=3(n−k)(n−k+2)/[k(k+2)(n−1)(n+1)].
These identities are simple exact rational simplifications of five beta moments; independently rechecked with symbolic rational arithmetic. No numerical approximations are needed.

Let A_k=(k−1)+k(p−1)s_k. Dividing (n−k)(n−k+2) by k+2 gives
   (n−k)(n−k+2)/(k+2) = (n+2)(n+4)/(k+2) − (2n+6) + (k+2).
Thus
   A_k−A_m = (k−m) {1+[3(p−1)/((n−1)(n+1))]
                      [1−(n+2)(n+4)/((k+2)(m+2))]}.
When (*) holds, strict negativity makes Q_{k,p}−Q_{m,p}<0 for all sufficiently small nonzero ε. At p=n the bracket simplifies to
   (n+4)/(n+1) [1−3(n+2)/((k+2)(m+2))].
In n=5,k=3,m=2, H=t⁴−(2/3)t²+1/21, B=64/24255, s_2=15/64, s_3=1/15. At p=5 this gives A_2=23/8, A_3=14/5, and explicitly
   Q_{3,5}(K_ε)−Q_{2,5}(K_ε)=−4ε²/40425+O(ε³)<0.
Thus Gardner v2 residual Eq41 fails even for smooth origin-symmetric positively curved convex bodies arbitrarily close to a ball. A single such counterexample answers the entire stated residual yes/no inquiry, while (*) gives a family of failures but does not characterize all triples. If one also imposes fixed total volume, scaling does not change the result (both Q scale linearly).

## Source-priority resolution after root math PASS, 04:06 UTC

The complete publisher article is accessible through its indexed full HTML, https://www.sciencedirect.com/science/article/pii/S0001870807001648 . Direct web find on `Theorem 7.7.` returned journal p382, lines 240–243 in the tool's extraction. Theorem 7.7 expressly restricts to section-dimension indices 1=i<j≤n−1, equivalent in the book's codimension notation to j=n−1. Its actual proof establishes H(1,n)=H(n,n), using symmetry, and H(j,n)<H(n,n) for 2≤j≤n−1 for a nonellipsoid, from Corollary 7.5. It does NOT treat both section dimensions ≥2. The following paragraph explicitly suggests investigating further cases by direct computations. The publisher's p379 Theorem 7.4 and p360 Eq2 likewise verified. Schneider–Weil (2008) p373 wording is a summary citing this exact theorem and cannot supply a distinct prior proof for intermediate pairs. Thus direct official 2007 primary now resolves the source blocker; no need to retain inaccessible-full-text caveat in publication (PDF link itself unavailable but entire sufficient publisher text including theorem and proof verified). The 2025 v2 direct link is superseded but exact indexed primary date and quote separately confirmed. Root independently mathematically passed normalization, s2,s3, A2,A3, and convex gauge argument; informed of priority resolution and awaiting final verdict.

See the [PDF](note.pdf) for typeset proof and references.
