# The Even-Dimensional Non-Integrable Dvoretzky Question (2009)

## Original question

Dmitri Burago, Sergei Ivanov and Serge Tabachnikov, *Topological aspects of the Dvoretzky theorem*, [arXiv:0907.5041v1, p. 3](https://arxiv.org/pdf/0907.5041#page=3), July 29, 2009, published in J. Topology and Analysis 2(4) (2010), 453–467, [DOI](https://doi.org/10.1142/S1793525310000410). Theorem 2 gives the earlier odd-dimensional counterexamples and Theorem 3 the four-dimensional counterexample. Immediately before Theorem 3, the authors say they “suspect that it holds in all even dimensions”. The exact remaining scope is n≥6 even, as n=2 is known positive. The question concerns separate continuously assigned convex bodies in the planes, not sections of a fixed ambient body. The relevant distance from a centered ball is the logarithm of the outer/inner tight dilation ratio.

## Theorem

For every even integer n≥4 there exists δ_n>0 with the following property. For every integer N≥n, there is a continuous assignment W↦K_W to all unoriented n-dimensional linear subspaces W⊂R^N of centrally symmetric compact convex bodies K_W⊂W, with smooth positively curved boundaries, such that

  log( max_{|u|=1,u∈W} h_{K_W}(u) / min_{|u|=1,u∈W} h_{K_W}(u) ) > δ_n.

Here h denotes the support function. Consequently the distance from any comparably centered Euclidean ball is uniformly bounded away from zero, independently of N. In particular restriction to oriented planes proves the even-dimensional extension of BIT Theorem 3.

## 1. A concrete normalizer orbit

Write n=2m, m≥2, and use the standard Euclidean decomposition R^n=E_1⊕⋯⊕E_m into coordinate 2-planes. Define T={independent rotations within E_j}, a maximal torus of SO(n), and H=N_{O(n)}(T). Let V=F_n^4 be the finite-dimensional real vector space of restrictions to S^{n−1} of even polynomials of degree at most 4 with mean zero, with the O(n)-invariant L² inner product for normalized spherical measure. Let S(V) be its unit sphere. Put

  P(x)=Σ_j ||proj_{E_j}x||⁴,    |x|=1,
  p_0=(P−∫P)/||P−∫P||_2.

P is nonconstant because its maximum is 1 and e.g. its value on a unit vector with equal squared components in all E_j is 1/m. Its maximizing set is the union of the m coordinate unit circles: if a_j=||proj_{E_j}x||², then a_j≥0, Σa_j=1, and Σa_j²=1 iff all but one a_j vanish. The circles are disjoint connected components. Thus an orthogonal transformation fixing p_0 permutes the E_j, and conversely every orthogonal block permutation fixes P. This is precisely H: it normalizes T, and conversely a normalizer permutes the irreducible real 2-plane representations of T (equivalently it conjugates the m elementary rotation factors, or preserves the eigenspaces of generic torus elements). Consequently the orbit

  M=O(n)·p_0 ≅ O(n)/H

is a compact smooth embedded submanifold of S(V). Since H includes both determinant signs, SO(n) is transitive on M and M≅SO(n)/N_{SO(n)}(T). In particular H^0=T.

Here is an elementary calculation of the Euler index on M. Choose A∈ Lie(T) with distinct positive angular speeds a_j linearly independent over Q, so exp(tA) is dense in T. The infinitesimal action of A on M defines a smooth tangent vector field Y. If Y(p)=0, the integral curve exp(tA)p is constant, and hence Tp=p. Write p=g p_0. This forces g^{-1}Tg⊂H; since the left subgroup is connected and has dimension m, it equals H^0=T. Then g∈H and p=p_0. Thus Y has exactly one zero. On the tangent at p_0, identify T_{p_0}M with so(n)/t and then t^⊥ using an invariant inner product. The derivative of Y is ad_A, restricted to t^⊥: the stabilizer torus fixes p_0, and differentiation of its linear isotropy action gives this adjoint action. It is skew-adjoint, and has no kernel because A has pairwise distinct nonzero rotation frequencies (centralizer in so(n) is t). Hence its determinant is positive (product of positive squares from the nonzero skew 2×2 blocks). The zero has index +1. Poincaré–Hopf, valid also for nonorientable compact M, gives χ(M)=1; the single explicit vector-field zero suffices directly for the degree computation below.

## 2. A degree-zero O(n)-equivariant self-map of S(V)

Let G=O(n), let D=dim V, and give S(V) the round metric. The compact embedded M has a G-invariant tubular neighborhood of radius η>0, with η<π/2. For x in this tube there is a unique normal geodesic expression

  x=cos r·p+sin r·ν,

where p∈M, 0≤r<η, and ν is a unit vector in the normal space of M in T_p S(V) when r>0. Choose a smooth function θ on [0,η] equal to π−r near r=0, equal to r near r=η, with 0<θ(r)<π for all 0<r≤η (take any smooth cutoff convex combination of π−r and r). Define

  f(x)=cos θ(r)·p+sin θ(r)·ν    (inside the tube, r>0),
  f(p)=−p                     (p∈M),
  f(x)=x                      (outside the tube).

This is well-defined and G-equivariant. It is smooth at the tube seam (equal to identity nearby). It is smooth at r=0 because there it equals −cos r·p+sin r·ν=x−2⟨x,p⟩p, with p the smooth tubular projection. Thus f maps S(V) to itself, and reverses the normal orbit points.

We compute the ordinary degree without making an equivariant transversality assumption. Orient the sphere S(V) as boundary of the unit ball in V; orient I×S(V) by dt followed by the sphere orientation. Consider

  F(t,x)=(1−t)x+t f(x)  in V.

Outside the tube this is x. Inside it is
  [(1−t)cos r+t cos θ(r)]p + [(1−t)sin r+t sin θ(r)]ν.
For r>0 the second coefficient is strictly positive for 0≤t≤1. For r=0 the expression is (1−2t)p. Thus the zero set is exactly {1/2}×M.

To calculate its contribution to the ordinary degree, choose a smooth scalar cutoff ζ(t,x) supported in the tube and in 0<t<1, equal to 1 in an open neighborhood of {1/2}×M. Perturb F to F_ε=F+ε ζ Y(p), for any fixed ε>0. This perturbation need not be G-equivariant because it is used only to compute the ordinary degree; f itself remains equivariant. On the tube, Y(p)∈T_pM is orthogonal to p and every normal ν. Consequently no new zeros can occur: the p/ν components vanish only at t=1/2, r=0. At this set the perturbation vanishes exactly at the unique zero p_0 of Y. Outside the support, the original expressions are unchanged. Hence F_ε has the single zero (1/2,p_0).

At this point D_tF_ε=−2p_0; on the normal directions to M in T_{p_0}S(V), D_x F_ε is the identity because f in the inner tube is −cos r·p+sin r·ν, so the first-order normal derivative of f is +I and the tubular p is fixed to first order. On tangent directions to M the derivatives of x and f cancel at t=1/2, leaving εDY. Derivatives of ζ or other terms give no contributions since Y(p_0)=0 and ζ is locally constant. Choose local oriented basis of the sphere tangent arranged as tangent M then normal, with p_0 first to yield the positive ambient orientation. The local determinant in the product orientation is −2 times the positive determinant of εDY times the positive normal determinant. Thus the unique zero is nondegenerate of degree −1. By relative degree of a map on the oriented cylinder (or excision of a small ball about its unique zero), the degree of the normalized boundary maps at t=1 minus that at t=0 is −1. Since ζ vanishes at the endpoints and f and id already take values on the unit sphere,

  deg(f)−deg(id)=−1,  so deg(f)=0.

This is the desired null-homotopic equivariant map, valid for every m≥2. The ordinary nullhomotopy follows from the degree classification of self-maps of a sphere (D−1≥1). The argument is a direct local orbit-index realization. A broad earlier equivariant self-map classification is Costenoble–Waner (2004), specifically Proposition 4.3 and Theorems 4.4/4.6 in *Equivariant vector fields and self-maps of spheres*, J. Pure Appl. Algebra 187 (2004), 87–97, DOI https://doi.org/10.1016/j.jpaa.2003.07.009, full publisher text https://www.sciencedirect.com/science/article/pii/S0022404903002007. Their local orbit-index construction starts with any embedded orbit, so this general machinery substantially predates the present proof; we do not claim new equivariant degree theory. The additional specific observation is the quartic normalizer orbit of Euler characteristic one and its application to the exact BIT even-dimensional question.

## 3. From the map to a uniformly nonround field of polynomials

BIT's Lemma 1.3 (preprint p.6) states for any compact Lie group G, if a G-space F admits a G-equivariant nullhomotopic self-map, then the associated bundle with fiber F*F over BG has a section. Apply with G=O(n), F=S(V), and f as above. All hypotheses hold, including for the disconnected O(n). For clarity, form the doubly infinite mapping telescope of f; its underlying homotopy type is contractible. Indeed each compact sphere map lies in a finite sub-telescope, which retracts to its last sphere, and the next inclusion induces zero on all homotopy groups by nullhomotopy of f. Thus the telescope is weakly contractible and has CW homotopy type, equivalently contractible up to homotopy. The associated bundle of this telescope over a CW base admits a section by extending over cells (fiber contractible). On consecutive cylinder pieces indexed by j, map into F*F with join parameter s by (x,f(x),s) for j even, and (f(x),x,1−s) for j odd. At glued endpoints these definitions agree. This is G-equivariant. In particular the associated bundle of F*F over each unoriented G(n,N) has a continuous section, from its O(n) principal orthonormal-frame bundle or by pullback of the universal construction. The space F and the map are independent of N.

Apply BIT Lemma 1.1 (preprint pp.4–5) with d=4, k=2, to get an O(n)-equivariant continuous map from S(F_n^4)*S(F_n^4) to S(F_n^8). Explicitly, a join element with weights a,b≥0, a+b=1, and unit mean-zero polynomials P,Q gives (1+aP)(1+bQ). This spherical polynomial is nonconstant: both factors are nonzero (unit mean-zero polynomials or the constant 1), and at least one is nonconstant. To verify the product claim, extend the factors to real homogeneous polynomials of degree 4 by multiplying lower even-degree terms by powers of |x|². If their product were a constant on the unit sphere, homogeneity would give identity of their product with c|x|⁸ on all R^n. c=0 is impossible since both nonzero; c≠0 forces each homogeneous factor to be a constant times a power of |x|² by the unique factorization of real multivariate polynomials and the irreducibility of |x|² (n≥2). That contradicts nonconstancy on the sphere of at least one factor. Subtract the mean of the product and normalize in L², giving the desired continuous equivariant map, including at a=0 or b=0 by the join conventions.

It follows that there is a continuous assignment W↦Ψ_W∈S(F^8_W) on G(n,N), where the polynomials are viewed on the Euclidean unit spheres of the corresponding subspaces. No orientation choice or orientation symmetrization is needed.

## 4. Smooth convex bodies and a uniform gap

The unit sphere of finite-dimensional F_n^8 is compact. In particular there is a uniform (depending only on n) bound on the supremum of |Ψ| and on ||∇²_S Ψ+ΨI|| as Ψ ranges over it. Fix a positive ε_n small enough that for all such Ψ,

  1/2 ≤ h(u):=1+ε_n Ψ(u) ≤ 3/2,
  ∇²_S h+h I ≥ (1/2)I.

The homogeneous extension H(x)=|x|h(x/|x|) is convex: its Hessian on tangential directions at nonzero x is positive, radial directions have zero derivative by homogeneity, and restrictions to lines through 0 are convex since H is positive and 1-homogeneous. Hence H is the support function of a centrally symmetric compact convex body with nonempty interior. The positive definite sphere curvature-radius matrix gives a smooth strictly convex boundary of positive curvature via x(u)=h(u)u+∇_S h(u); this is the usual smooth support-function parametrization. Define K_W by this support function using Ψ_W. All bodies have 1/2 B_W⊆K_W⊆3/2 B_W; the continuous polynomial field implies continuous support functions in local orthonormal frames, hence continuous local Hausdorff variation in the bundle.

Since Ψ has mean zero and normalized L²-norm 1, its minimum ≤0, maximum ≥0, and oscillation is at least 1 (the sup norm is at least 1 and its sign-changing range spans that norm). Thus

  max h / min h = 1 + ε_n (max Ψ−min Ψ)/(1+ε_n min Ψ) ≥ 1+ε_n.

The distance from a centered Euclidean ball in the source's intended homothetic sense is exactly log(max h/min h), independent of the radius of that ball. We may choose δ_n=(1/2)log(1+ε_n)>0 to ensure the strict bound. Even allowing displacement of the center cannot improve the sandwich ratio for a centrally symmetric K: if a+rB⊆K⊆a+RB, central symmetry also gives −a+rB⊆K⊆−a+RB. Averaging the two inner inclusions gives rB⊆K by convexity, and membership of any x∈K in both outer balls gives x∈RB by their Minkowski average. The next corollary strengthens this homothetic separation to arbitrary affine ellipsoids, without changing the continuous field.


## 5. A uniform affine-ellipsoid gap

Use the multiplicative Banach–Mazur distance d_BM(K,B): the infimum of λ≥1 for which a+TB⊆K⊆b+λTB for some invertible linear map T and translations a,b. For the centrally symmetric bodies here both translations may be removed. For the inner inclusion, average the two translates contained in K using convexity; for the outer inclusion, any x∈K belongs to both translated ellipsoids reflected about zero, so average its two representations to obtain x∈λTB.

**Corollary.** For every even n≥4, the same field of the theorem satisfies d_BM(K_W,B_W)≥1+c_n for some c_n>0 independent of N and W. Equivalently, it has a uniform positive logarithmic gap from every ellipsoid.

**Proof.** Fix n and set R(x)=x_1²+⋯+x_n². For any unit Ψ∈F_n^8, the support h=1+ε_nΨ on the sphere is the restriction of a homogeneous real polynomial J of degree eight; multiply each homogeneous component of degree 2k by R^{4−k}. If the corresponding body were an ellipsoid, its center would be zero by central symmetry and boundedness. Its support on the sphere would equal √q for a positive-definite quadratic form q. By homogeneity this gives the polynomial identity

  J² = q R⁷.

Both R and q are irreducible over the real polynomial ring: any nontrivial factorization of a homogeneous quadratic consists of two homogeneous real linear factors and would create a nonzero real zero in dimension at least two. Unique factorization forces q to be proportional to R, for otherwise the irreducible factor q occurs on the right with multiplicity one. But then h>0 implies h is constant on the sphere, contradicting the mean-zero and unit-norm conditions on Ψ. Thus no member of the full unit-polynomial family is an ellipsoid.

The family of all its bodies in a fixed Euclidean R^n is Hausdorff-compact and satisfies 1/2 B⊆K⊆3/2 B. If its distances from B had infimum one, there would be unit polynomials Ψ_j, their bodies K_j, invertible linear maps T_j and λ_j→1 such that, after centering as above,

  T_j B ⊆ K_j ⊆ λ_j T_j B.

Replacing each T_j by its positive-definite symmetric representative (T_j T_j^T)^{1/2} keeps the ellipsoid unchanged. The fixed ball inclusions force all eigenvalues of T_j into [1/(2λ_j),3/2]. Pass to subsequences so that T_j→T is positive definite and Ψ_j→Ψ in the compact unit sphere. The inclusions give K_Ψ=TB in the limit, an ellipsoid, which is impossible. The infimum of the distances is therefore strictly greater than one; take a smaller positive gap c_n. Each K_W is isometric to a member of this compact family, so the gap holds uniformly over W and N. ∎

## Related work and scope

The broad non-integrable question already appears in [Makeev (2001)](https://www.mathnet.ru/eng/znsl1481). BIT's own earlier results, and their Lemmas 1.1 and 1.3, are credited. Earlier general theory of equivariant sphere degrees includes [Marzantowicz (1990)](https://doi.org/10.2140/PJM.1990.144.299), [Bartsch (1992)](https://doi.org/10.1016/0040-9383(92)90048-M), and [Costenoble–Waner (2004), Prop. 4.3](https://doi.org/10.1016/j.jpaa.2003.07.009). The quartic normalizer orbit and the full even-dimensional application are the specific contribution. [Dol'nikov–Karasev (2011)](https://doi.org/10.1007/s00039-011-0109-8) gives related polynomial-field results, including special positive quadratic and complex cases. The affine-ellipsoid corollary strengthens the field's separation from roundness but is not a separate historical question. We do not claim a new general equivariant-degree theorem or a counterexample to ordinary Dvoretzky for sections of one ambient body.

## AI Usage and Review

OpenAI Dot developed the construction and proof and prepared the note, including the affine-ellipsoid corollary. A separate OpenAI Dot researcher independently reviewed the original question, the complete topological and convex-geometric proof and its scope, and compared the result with subsequent related literature. A further independent OpenAI Dot researcher verified the affine-ellipsoid corollary. This is an independent AI mathematical and source review, not human peer review or formal verification.
