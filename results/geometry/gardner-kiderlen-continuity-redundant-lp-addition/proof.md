# Gardner–Kiderlen (2018), removing continuity from the characterization of L_p addition

Frozen 2026-12-26 UTC, exact full original historical question, geom26-454. Pending independent root audit. Main result is a proof via the classical scalar semiring classification and a new finite-halfspace saturation argument. No prior novelty overclaim.

Primary: R. J. Gardner and M. Kiderlen, Operations between functions, Communications in Analysis and Geometry 26(4) (2018), 787–855, DOI 10.4310/CAG.2018.v26.n4.a5, https://intlpress.com/site/pub/files/_fulltext/journals/cag/2018/0026/0004/CAG-2018-0026-0004-a005.pdf#page=65 . Exact printed p851 after Corollary 10.9 (also Theorem10.8 p849): “We do not know if the hypothesis of pointwise continuity from below is necessary in Theorem 10.8 and Corollary 10.9.” The rest of the assumptions are monotonicity, associativity, weak homogeneity, identity and point-boundedness on finite support functions of nonempty compact convex sets containing 0. Published Section 10 assumes n≥2. Direct primary text Property5 p812, point-boundedness p849, Theorem10.8 p849, open comment p851 all checked. Important chronology: authors' 2015 Aarhus report CSGB2015-11, https://pure.au.dk/ws/files/97725186/math_csgb_2015_11.pdf#page=50, Theorem10.8 pp48–49 initially claimed this stronger result without continuity, but journal final added the condition and explicitly asked whether it is dispensable. Cite both and do not claim first statement; we answer the published question with a separate direct finite-body proof avoiding extension to unbounded convex sets. Note the earlier extension formula in relative interiors is problematic for origin-boundary sets (no origin-containing compact set can lie in relint K if 0 not in relint K), but we need not diagnose all reasons for the change. Earlier Milman–Rotem, Characterizing addition of convex sets by polynomiality of volume and by the homothety operation, Commun. Contemp. Math. 17(3) (2015), 1450022, DOI10.1142/S0219199714500229, Theorems2.2/6.1 and §6 require continuity from below on compact sets in homothety characterization. Their method of unbounded extension and zero-support halfspaces precedes the question. Classical K.R. Pearson, Interval semirings on R1 with ordinary multiplication, Journal of the Australian Mathematical Society 6(3) (1966), 273–288, DOI10.1017/S1446788700004274, Theorem1 printed278, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/196C40D3D201D117A3FE8963413E2342/S1446788700004274a.pdf/interval_semirings_on_r1_with_ordinary_multiplication.pdf#page=6 . Source gives exact scalar positive-associative continuous homogeneous classification in its Proposition3.4; Proposition3.3 proves scalar continuity under monotonicity and weak homogeneity. These classical facts credited fully.

## Statement
Let n≥2, K_o be the nonempty compact convex subsets of R^n containing origin (allow lower-dimensional sets, origin on boundary). For any K write h_K its support function. Suppose operation *: K_o × K_o → K_o satisfies:
1) monotonicity under inclusion separately in both variables;
2) associativity (not assumed commutative);
3) weak homogeneity: there exists Q⊂[0,∞) dense, containing 0, such that (r q1 H)*(r q2 H)=r((q1 H)*(q2 H)) for all H∈K_o, r≥0 and q1,q2∈Q;
4) identity {0};
5) point-boundedness: for each fixed unit u there exist a_u,b_u>0 such that h_K(u),h_L(u)<a_u implies h_{K*L}(u)<b_u.
Then there exists a single p∈[1,∞] such that h_{K*L}(u)=(h_K(u)^p+h_L(u)^p)^(1/p) for finite p and max for p=∞, all K,L,u.
In particular * is Firey L_p addition and automatically Hausdorff/pointwise continuous, so continuity from below was redundant. Exact published question resolved negatively (not necessary). The whole closed-body δ-finite theorem is already known; only the compact point-bounded theorem is our target.

## Proof
Fix u∈S^{n−1}, abbreviate h(K)=h_K(u), write H_s={x:u·x≤s} for s≥0. Monotonicity and identity imply K∪L⊂K*L. Set
F(s,t)=sup{h(K*L):K,L∈K_o,h(K)≤s,h(L)≤t}, s,t≥0.
Then F is nondecreasing in both arguments and F(s,t)≥max(s,t), by testing [0,su], [0,tu], or one input identity.

### Finiteness and scalar homogeneity
Choose any positive q∈Q. For given K,L with h(K)≤s,h(L)≤t, take H=(rq)^{-1}conv(K∪L), with r>0 so that max(s,t)/r<a_u. Then K,L⊂rqH and h(qH)=max(h(K),h(L))/r<a_u. By monotonicity, weak homogeneity for q,q and point-boundedness:
h(K*L)≤h((rqH)*(rqH))=r h((qH)*(qH))<r b_u.
Take fixed r large enough for s,t: F finite. If s=t=0 any r>0 works, hence F(0,0)=0 (also follows later).

For q1,q2∈Q positive,
F(q1,q2)=sup_{H∈K_o,h(H)≤1} h((q1 H)*(q2 H)).
Indeed the displayed terms are admissible, and any admissible K,L are contained in q1H,q2H respectively with H=conv(q1^{-1}K∪q2^{-1}L) satisfying h(H)≤1. Same representation holds with rq1,rq2. Thus F(rq1,rq2)=r F(q1,q2) for r>0. By Prop3.3(b,c) of Gardner–Kiderlen (or its monotone dense-ray squeeze), F is continuous and fully positively homogeneous on the open positive quadrant. Detailed squeeze: for a positive point (s,t), choose q1,q2∈Q approaching s,t and let r_−,r_+ be min/max of all coordinate ratios of both (s,t) and a nearby (s',t') to (q1,q2). Both vectors lie between r_−(q1,q2) and r_+(q1,q2), so both F values lie in [r_− F(q1,q2), r_+ F(q1,q2)]. With q and (s',t') approaching the fixed point, r_+/r_−→1, proving continuity using F(s,t) finite positive. Density then extends homogeneity to all positive s,t.

### Finite halfspace saturation
For a≥0, z∈R^n with u·z>a, and any compact J⊂H_a, there exists M large with
J⊂conv(D_M∪{z}),  D_M=H_0∩MB^n.
Proof: for x∈J with u·x≤0 take x itself in D_M for large M. For 0<u·x≤a, put λ=(u·x)/(u·z)∈(0,a/(u·z)]<1 and y=(x−λ z)/(1−λ). Then u·y=0 and |y| bounded uniformly on J since denominator bounded below. So y∈D_M for M large. Convex combination gives x. This argument works for boundary and lower-dimensional compact sets and uses no compact-limit continuity of *.

Consequently, if s,t≥0 and 0≤a<F(s,t), then every J∈K_o with h(J)≤a is contained in K*L for some K,L with h(K)≤s,h(L)≤t. Choose K0,L0 with h(K0*L0)>a and z∈K0*L0 with u·z>a. Enlarge K0 to K=conv(K0∪D_M) leaving h(K)≤s, take L=L0. Then result contains both z and D_M by monotonicity and identity, and hence J. One can instead enlarge second input if useful. No assumption of origin interior.

### Associativity of scalar envelope
For s,t,w>0, let T be supremum of h((K*L)*M) over all compact origin-containing inputs with three supports ≤s,t,w. It is at most F(F(s,t),w). Conversely, given 0<a<F(s,t), any J with h(J)≤a can be dominated by a K*L with correct bounds by saturation. Hence every h(J*M) with h(M)≤w is at most T. Taking supremum gives F(a,w)≤T. Let a↑F(s,t)>0 and use only already proved scalar continuity in the positive quadrant to get equality. By the same saturation for pair (L,M), supremum h(K*(L*M)) equals F(s,F(t,w)). Associativity of * therefore implies scalar associativity:
F(F(s,t),w)=F(s,F(t,w)) (s,t,w>0).

Pearson Theorem1 (exactly GK Prop3.4) classifies continuous positive homogeneous associative operations on (0,∞). Possibilities two projections, min, max or (s^p+t^p)^{1/p}, p≠0 real. Because F≥max, only max or p>0 remains. Thus for this direction F=M_{p(u)}, p(u)∈(0,∞]. By monotonicity and F≥max, F(s,0)=s and F(0,t)=t (for s,t>0 take other positive coordinate downward to zero in explicit formula); F(0,0)=0 as above. Therefore all compact J,D with h(D)=0 satisfy
h(D*J)=h(J*D)=h(J)
since h(J) lower bound by identity and upper by F.

### Exact pointwise recovery, without extending *
For actual K,L, put s=h(K),t=h(L). Always h(K*L)≤F(s,t). If s=0 or t=0 equality follows immediately. If s,t>0 fix 0<a<s and 0<b<t. Choose arbitrary J,J'∈K_o with h(J)≤a,h(J')≤b. Let z∈K attain h(K)=s, z'∈L attain h(L)=t. By saturation choose M,N large so J⊂conv(D_M∪{z})⊂D_M*K and J'⊂conv(D_N∪{z'})⊂L*D_N. Thus by monotonicity, associativity and the zero-support identity just proved:
h(J*J') ≤ h((D_M*K)*(L*D_N)) = h(D_M*(K*L)*D_N) = h(K*L).
Take supremum over J,J' to get F(a,b)≤h(K*L). Let a↑s,b↑t, using scalar continuity again: h(K*L)≥F(s,t). Equality follows. No commutativity used, and no continuity from below for * invoked anywhere.

### Single exponent and convexity
For fixed u this proves pointwise recovery M_{p(u)}. Put q(u)=2^{1/p(u)} (q=1 when p=∞). For nonzero v take K=[0,v]. Then h_{K*K}(u)=q(u) max(0,u·v). In all directions u·v≤0 it is zero, so K*K is contained in the nonnegative ray R_+v. Indeed vanishing on both signs of all vectors perpendicular to v gives containment in line, and vanishing at −v excludes negative portion. Compactness and identity give K*K=[0,a(v)v] for a(v)≥1. For u·v>0, necessarily q(u)=a(v). Thus q is constant on every open hemisphere. Any two non-antipodal directions lie in some common hemisphere (choose v=u+w); antipodal pair joined via third non-antipodal unit direction, possible n≥2. Hence q constant and p(u)=p is constant (p↦2^{1/p} injective over (0,∞]).

Finally K=[0,e1],L=[0,e2]. Since their support at e1,e2 is respectively (1,0) and (0,1), h_{K*L}(e1)=h_{K*L}(e2)=1, and by positive homogeneity of supports and our formula h_{K*L}(e1+e2)=2^{1/p} (1 if p=∞). Subadditivity forces 2^{1/p}≤2, hence p≥1. We have exactly L_p addition. Conversely these operations satisfy the hypotheses and are pointwise continuous including zero, so full conclusion.

## Original scope, prior, and chronology
Fresh current main README raw 882035 bytes Git blob 6f731bb97513aaf92fe756934cbca7542edde2d7, no exact author/title/DOI/scope match. Full official LTS https://lefttosolve.com/api/solved 93992 and Vibe https://vibemathed.com/api/dataset 1546 exact no match; committed aggregate /tmp/mns5148-events.jsonl author/title/DOI none before derivation. Targeted modern searches for Gardner Kiderlen continuity from below necessity, Thm10.8/Cor10.9, DOI; archive searches EulerSolve, aiXiv, Zenodo, ProbXiv, TrueTuring/Omega, Hexagon no exact answer found. Earlier 2015 author's stronger claim discovered only after independent finite scalar envelope proof; 2018 journal directly and explicitly again states exact question unresolved, with continuity assumption added. Distinguish repaired theorem from previously announced first statement, and credit 2015 preprint openly. No absolute novelty claim. A few preliminary closure/semigroup counterexample ideas came before corpus gate; abandoned, then exact scalar envelope proof independently conceived while fresh export processed. One explicit original question (Theorem10.8 and compact Cor10.9 equivalent), do not count twice; 2018 final precise source, prior Milman–Rotem homothety characterization with continuity is an immediate corollary, not separate new question. Suggested ★3 or ★4 for a focused structural question. AI Usage: OpenAI Dot sourced published and preprint versions, independently derived finite-halfspace saturation and scalar recovery, checked scalar theorem in primary, drafted and screened priority. Independent root review requested.

Independent root audit: PASS (December 26, 2026).
