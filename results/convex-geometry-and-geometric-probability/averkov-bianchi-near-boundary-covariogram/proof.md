# Boundary covariograms need not determine local boundary germs

## Exact original and related work

Gennadiy Averkov and Gabriele Bianchi, *Retrieving convex bodies from restricted covariogram functions*, Advances in Applied Probability 39(3) (Sept. 2007), 613–629, DOI [10.1239/aap/1189518630](https://doi.org/10.1239/aap/1189518630). [Journal PDF p.617, immediately after Theorem 3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C08433A72AC670F7067143D562CB6E01/S0001867800001968a.pdf/retrieving_convex_bodies_from_restricted_covariogram_functions.pdf#page=5); [author arXiv v1, Feb. 28 2007, p.5 after Theorem 5](https://arxiv.org/pdf/math/0702892v1#page=5). They ask whether GC(∂DK) implies LC for C²₊ convex bodies in d≥3. Here DK=K−K, GC(X) means gK=gH on an open neighborhood of X, and LC requires every boundary point of either body to have a congruent local piece of the other via a translation or reflection in a point, explicitly phrased using matching intersections with small closed Euclidean balls centered at those boundary points (definitions p.616). Their planar answer is positive, Theorem 3(ii). Their higher-dimensional examples after Theorem 4 have both same boundary-near covariogram and LC; these do not answer the question. Their Remark 11's patch swaps and Bianchi's 2005 Cartesian-product counterexamples for full covariograms in d≥4 are theoretical analogues, not this smooth local failure.

For every d≥3 we construct C∞ convex bodies of strictly positive principal curvatures with DK=DH and gK=gH on an open neighborhood of their common difference-body boundary, but for which LC fails. Additionally, equality fails on every neighborhood of the origin (short direct consequence of Bianchi 2016 Proposition 3.1(ii) below). Claims concern equality only near the support boundary, not the full-covariogram problem.


## 1. Bodies and quantitative localization

Use (z,t)∈R^{d−1}×R, further split z=(x,y)∈R×R^{d−2}. Let η be the convolution of |t| with a C∞ even probability bump on (−1/4,1/4), positive there. Then η is even, η(t)=|t| for |t|≥1/4, η′(t)>0 for t>0, and η″(0)>0. Start from the convex body |z|²+η(t)≤1. Its boundary has nonzero gradient and positive second fundamental form: restricted to the tangent space, the Hessian is 2|ξ|²+η″(t)q², and a nonzero vertical tangent vector (ξ=0) can occur only for t=0, where η″(0)>0. It has symmetric vertical fibers [−F(z),F(z)] on its horizontal projection, a disk of radius sqrt(1−η(0)). The function F is smooth and strictly concave on the interior of this disk, and on |z|≤3/4 it is exactly 1−|z|².

Fix a=1/40. Choose even smooth cutoff functions b_x on the x-line and b_y on the y-space that equal 1 in neighborhoods of 0 and vanish outside |x|≤a and ||y||≤a, respectively. Choose χ_x,χ_y, equal to 1 for block norms ≤4a and 0 for block norms ≥5a. Set

    P(x,y)=ε x² b_x(x) χ_y(y),
    Q(x,y)=2ε ||y||² b_y(y) χ_x(x).
    U_{στ}=F+σP+τQ,      σ,τ∈{−1,+1}.

Take ε>0 small enough that |P|+|Q|<1/100, ||∇P||+||∇Q||<a/4, and ||D²P||+||D²Q||<1 everywhere. Both supports lie inside |z|≤sqrt(26)a<3/4. Thus each U is strictly concave and retains positive curvature as an upper graph, and changes nothing near the projection boundary. Define K by upper graph U_{++} and lower graph −U_{--}(−z); define H by upper U_{-+}, lower −U_{+-}(−z). The upper graphs of −K and −H are then U_{--} and U_{+-}, respectively. The vertical intervals are nonempty: on the perturbations' supports F>0.98 and elsewhere they are unchanged. Concavity of the upper graphs and convexity of the lower graphs give convex bodies; their boundary is smooth with positive curvature, using the original hypersurface outside the modified graphs. Both are full-dimensional.

For upward normal proportional to (s,1), let z_{στ}(s) be the unique horizontal coordinate of its support point on the body with upper graph U_{στ} (one of K,−K,H,−H). For a finite s it is in the interior of the projection, since along its boundary ring every outer normal is horizontal (uncut base). Set z0=s/2. If ||z0||≤1/2 then

    ||z_{στ}−z0||<a/8.

Indeed on the ball of radius a around z0 the unperturbed graph is quadratic, so the loss of F(z)+s·z on its boundary relative to its center is a², while the perturbation difference is at most a²/4. A maximizing point on that ball is interior, and by concavity globally maximizing. Its stationarity equation and the gradient bound give the estimate. If ||z0||>1/2 then none of the four support points lies in the closed union of the two perturbation supports: otherwise stationarity there gives ||z_{στ}−s/2||<a/8 and ||z_{στ}||≤sqrt(26)a. This also shows coincident unmodified germs at all four support points in this last case. Indeed if two strictly concave functions give the same values at both of their maximizers, their maximum values and maximizers coincide, irrespective of any differences elsewhere. Exactly horizontal normals likewise have unmodified common support points (vertical rim of the projection).

When ||z0||≤1/2, write z0=(x0,y0). If |x0|≥2a, all four support points are in the open region P=0. The maximizers and graph germs of (K,H) coincide, as do those of (−K,−H), by the same maximum comparison. If instead ||y0||≥2a, use Q=0 and pair (K,−H) and (−K,H). It remains only the crossing core, where |x0|,||y0||<2a. There all four maximizing coordinates belong to

    W={ (x,y) : |x|<3a and ||y||<3a }.

On this product domain U_{στ}(x,y)=1+A_σ(x)+B_τ(y) with
A_σ=−x²+σε x²b_x(x), B_τ=−||y||²+2τε ||y||²b_y(y).

## 2. Difference-body equality and equality of local lens volumes

In the common/swapped-germ regimes, hK(u)+h_{−K}(u)=hH(u)+h_{−H}(u). In the crossing core, maximize over W since the global maximizing points already lie there. The support value of U_{στ} is 1+sup_x[A_σ(x)+s_x x]+sup_y[B_τ(y)+s_y·y]; summing the paired signs gives the same equality. Horizontal normals were covered above, and the equality for downward normals follows by evenness of the two support sums. Thus K−K=H−H=:D.

For any unit u let w be the support point of D with normal u. For J=K,H, write p=p_J(u) and q=p_J(−u) for its two antipodal support points (individually determined by the normal); then w=p−q and J∩(J+w)={p}. The last assertion follows by applying the two support inequalities in direction u to points of the intersection; equality forces the unique supporting point p. Compactness implies exact localization: for any prescribed open neighborhoods of p,q, for translations t' in a sufficiently small full neighborhood of w, every X∈J∩(J+t') lies in the first neighborhood, and X−t' lies in the second. Else a sequence of exceptions has a convergent subsequence violating the previous singleton statement. This works also for empty intersections.

In the common-germ regime that localization gives gK=gH near w directly, since the two bodies' neighborhoods at both contacts are identical. In the swapped-germ regime use gH=g_{−H} and the same argument. For crossed upper normal u, use t'=(v,r) near w and write V_v={z∈W:v−z∈W}. The localization puts every intersection fiber over such a z. For every z∈V_v, its exact vertical length for J is

    [U_J(z)+U_{−J}(v−z)−r]_+.

Indeed all the upper graphs on W lie between 0.97 and 1.01; lower graphs there have negative values between −1.01 and −0.97, since W is symmetric. The contact translation has r>1.94, so, shrinking the neighborhood if necessary, r>1.9. On those fibers the translated upper endpoint exceeds the original upper endpoint, and the translated lower exceeds the original lower. Hence the formula computes actual intersection lengths everywhere in V_v, even when they vanish. By Fubini, g_J is its integral over V_v. The involution (x,y)→(v_x−x,y) preserves V_v and volume. Its action in the K formula exactly swaps A_+ with A_− while leaving the B terms intact:

    A_+(x)+A_−(v_x−x)+B_+(y)+B_−(v_y−y)
      → A_−(x)+A_+(v_x−x)+B_+(y)+B_−(v_y−y).

The transformed integrand is the H formula. This proves equality near each w with an upward (or horizontal) normal. Evenness of covariograms handles downward normals. The union of these neighborhoods is open and contains ∂D, proving GC.

## 3. Failure of LC, even with the literal closed-ball formulation

At z=0, all upper graphs have value 1 and zero derivative. Their vector of inward quadratic coefficients, in the two horizontal blocks, is as follows:

    K top:     (1−ε, 1−2ε),
    H top:     (1+ε, 1−2ε),
    −H top:    (1−ε, 1+2ε).

These are distinct and both blocks have positive dimension. Thus the upper germ of K at (0,1), with outward normal e_d, cannot agree after translation with either upper germ of H or −H. A hypothetical translation or point reflection matching closed-ball truncations transfers an open quadratic patch about (0,1) (inside the truncating ball) to a surface patch on the boundary of the target intersection. It belongs to the union of the actual target boundary and the cutting sphere. No nonempty relatively open subset of the patch lies on any sphere: substitution of a non-affine quadratic graph into a sphere's equation has a nonzero polynomial term of degree four. Consequently the complement of the cutting sphere is dense in the patch, and closedness of the actual target boundary places the entire patch there. Its outward normal is fixed, since the target body and its truncation share that boundary patch and the truncation is a full-dimensional subset of the body. For a reflection first replace H by −H and use the resulting translation. Then the outward normal at the translated point is e_d, so it must be the unique top support point of H or −H, contradicting the coefficients above. This excludes every radius in the stated LC condition.

Research led by OpenAI Dot (Astra 6.2), independent root mathematical review passed. The optional origin-region assertion is not needed for the result. No external or formal review.
