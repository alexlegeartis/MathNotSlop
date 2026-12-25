# Reitzner (2006): the ball is neither extremum of expected intermediate intrinsic volume at fixed host intrinsic volume

Full theorem; independent coordinating OpenAI Dot mathematical and source review passed 25 December 2026. Key reitzner-2006-fixed-intrinsic-volume-ball-extremizer, geom25-468. Distinct from geom25-466/467 non-Gaussian limit (different mechanism, no dependence on that proof or previous MathNotSlop worst-rate note). Stronger than initial suggested proof via rate comparison: every nontrivial sample size, elementary radial ordering and shadow-system argument.

## Exact source and scope

Matthias Reitzner, Random Polytopes, Oberwolfach Report 56/2006 (Konvexgeometrie), §1 p3326, DOI10.4171/OWR/2006/56, https://publications.mfo.de/bitstream/handle/mfo/2986/OWR_2006_56.pdf?isAllowed=y&sequence=1#page=6 ; directly retrieved text. Just after discussing expected intrinsic volumes, author proposes to determine if the ball is an extremal body among all K with *given intrinsic volume V_i(K)*, stating known only for i=d. This is the scale constraint under examination, replacing the initial convenience of unit volume. It cannot mean imposing both fixed d-volume and V_i equal to that of volume-matched ball, because isoperimetric inequalities would force the ball itself and make question vacuous. We answer the explicit fixed-V_i expectation question, not volume constraint simultaneously, not distribution orders, not exact extremizers, no assertion about i=d.

## Theorem
For d≥2, 1≤i<d, n≥i+1, any prescribed v>0, the d-dimensional ball of intrinsic volume V_i=v is neither a maximizer nor minimizer of E V_i(K_n) among full-dimensional compact convex K with V_i(K)=v, iid uniform n samples and their hull. More precisely some full-dimensional origin-symmetric K_+,K_- of that same V_i have E V_i((K_-)_n)<E V_i((B_d)_n)<E V_i((K_+)_n). For n≤i all those expectations are zero (hull dimension ≤n−1), trivial constant objective. Thus all nontrivial sample sizes and all intermediate intrinsic volumes refute extremality, stronger than mere existence counterexample.

## 1. Radial comparison lemma for expected hull volume
If two radially symmetric absolutely continuous laws in R^i with radius in [0,1] and densities positive inside B^i have radii R and S with S strictly larger in the common quantile coupling (R=F_R^{-1}(U), S=F_S^{-1}(U), S>R a.s.), then for n≥i+1 the expected i-volume of the iid sample hull under S strictly exceeds the corresponding expectation under R.

Indeed hold fixed all other n−1 sample points and their compact convex hull K (possibly lower-dimensional), and an unoriented line Re for the remaining sample's uniform direction. The sign of its direction is independently symmetric. For t∈R, write H(t)=vol_i(conv(K,{t e})). Orthogonal projection to e^perp of this hull is independent of t, namely conv(P_eperp K ∪ {0}). For each horizontal q in that domain the fiber heights are the attained values
 (1−λ)<x,e>+λ t
over x∈K, 0≤λ≤1 with (1−λ)P_eperp x=q. The feasible set is compact and independent of t. Upper endpoint is supremum of affine functions of t (convex), lower infimum (concave), so fiber length convex in t. Fubini gives convex H(t), also for i=1 counting measure in dimension zero. Conditional sign average G(t)=(H(t)+H(−t))/2 even convex, nondecreasing t≥0. Therefore replacing one radius under this coupling cannot decrease expected volume, even while other points come from a mixture of the two laws. Repeat across n samples.

Strictness for any one replacement: fix r0∈(0,1) with Pr(R≥r0)>0. Condition on e. There is a positive-probability event of the n−1 other points all lying in ηB^i and at least i of them lying in small neighborhoods of i affinely independent vertices of an (i−1)-simplex in e^perp of size comparable to η; possible since n−1≥i and all densities positive in ball, choose scaled neighborhoods using rotations. Take η≪r0 small. The selected simplex has (i−1)-volume ≥c_iη^{i−1} and affine span almost parallel to e^perp, so its pyramid with apex r0 e has i-volume ≥c'_i r0 η^{i−1} by determinant continuity (choose neighborhood perturbations small fixed fraction of η and η≪r0); this statement in i=1 just uses one point near origin and a segment of length≥r0−η. Hence G(r0)≥½ H(r0)≥c'_i r0 η^{i−1}/2 > κ_i η^i≥G(0) if η sufficiently small. By convexity G strictly increases for t≥r0: every positive secant slope after r0 is at least (G(r0)−G(0))/r0>0. On this positive-probability event, and independent radius event R≥r0, the quantile coupling S>R gives strictly positive improvement. Averaging over signs, line, other samples and radii proves strictness. This is classical convexity along one-vertex shadow system, with proof included.

## 2. Three strictly ordered projection laws

Write k=d−i>0, B^j the Euclidean unit j-ball, κ_j its volume. The projection of uniform B^d onto i coordinates has density on B^i proportional to (1−|x|²)^{k/2}. Denote by μ_0. Compare with μ_+ uniform on B^i and μ_- with density proportional to (1−|x|)^k (on B^i). All are radially symmetric with positive continuous densities in interior. Their radial densities have the common factor r^{i−1} times the indicated weights (i=1 still valid). Likelihood ratio f_-/f_0 proportional ((1−r)/(1+r))^{k/2}, strictly decreasing on (0,1); f_0/f_+ proportional (1−r²)^{k/2}, strictly decreasing too. For two positive normalized densities whose ratio strictly decreases, ratio crosses 1 exactly once, their CDFs strictly ordered at every r∈(0,1) (integrate the positive difference before crossing or negative tail after crossing). Thus under common quantile U∈(0,1), R_-<R_0<R_+ a.s. Apply §1:
 E |conv(iid μ_-)|_i < E |conv(iid μ_0)|_i < E |conv(iid μ_+)|_i
for all n≥i+1.

## 3. Ball ratio and full-dimensional thin hosts
Kubota V_i(K)=β(d,i)∫_{G(i,d)} |P_L K|_i dL. Ball B^d projection B^i has volume κ_i for every L, projected samples always iid μ_0 by rotational symmetry. Hence
 E V_i((B^d)_n)/V_i(B^d) = E|conv(iid μ_0)|_i/κ_i.
Construct two origin-symmetric full-dimensional hosts:
 K_+(δ)=B^i×δ B^k,
 K_-(δ)={(x,y)∈R^i×R^k: |x|+|y|/δ≤1},
 δ>0.
Their projected uniform laws onto first i coordinates are μ_+ and μ_- respectively, exactly (fiber volume δ^k κ_k or δ^k κ_k(1−|x|)^k). For each sign, anisotropic map (x,y)↦(x,δy) sends uniform K_±(1) to uniform K_±(δ) by constant Jacobian, giving a simultaneous coupling of all n samples. As δ↓0 both K_±(δ) and the associated hulls converge in Hausdorff to embedded B^i and respective projected sample hulls. Intrinsic volume Vi is continuous for compact convex sets incl lower dimensions, equals ordinary i-volume for embedded i-dimensional sets, and is bounded here by a fixed enclosing ball intrinsic volume, so dominated convergence:
 lim_{δ↓0} [E V_i((K_±(δ))_n)/V_i(K_±(δ))] = E|conv(iid μ_±)|_i/κ_i.
Denominator tends κ_i>0. By strict inequalities of §2 (for each fixed nontrivial n), for sufficiently small δ the two ratio values strictly straddle the ball ratio. Finally scale B^d and each K_± by their positive homothety factor making V_i=v. Uniform laws transport under scalar dilation and intrinsic volumes i-homogeneous, so ratios unchanged. This gives strict opposite inequalities at fixed host Vi, proves theorem with every n≥i+1 and d>i. No asymptotic-rate argument required.


## Related work and scope
The 2006 original source is cited above. This is a fixed-V_i comparison, not fixed ambient volume, actual extrema, or i=d. The proof uses classical ingredients but supplies the two strict comparisons for each nontrivial sample size. Exact current catalogue and live LTS 88919 rows gave no direct match; no absolute firstness claim.
