# Proof

## Original question

> Does the second part of Theorem 1 remain true if extreme thickness chords require an endpoint direction in the extreme points of the unit ball, not their closure? (Paraphrase, Lassak–Martini, 2014, p. 409.)

Author-supplied full text: https://www.researchgate.net/publication/271736741_Reduced_Convex_Bodies_in_Finite_Dimensional_Normed_Spaces_A_Survey (printed p409, lines 398–417 in indexed extraction). Publisher https://doi.org/10.1007/s00025-014-0384-4, Results Math 66 (2014), 405–426, online May 6. The separately phrased question before Theorem 1 asks whether its second conclusion remains true if extreme thickness chords use ext(B), rather than cl(ext(B)). Their definition on p407: a chord with endpoints on opposite minimum-width supporting hyperplanes, norm-length equal to thickness, parallel to a radius of B terminating in cl(ext(B)). The theorem itself establishes that every extreme point of a reduced body belongs to such a chord using the closure. We refute the proposed strengthening, in dimension four (and all greater dimensions), without changing the norm/body meaning. No claim d=3.

## Explicit construction and complete proof
Use coordinates (x,y,z,w) in R^4. Write q=(z,w). Let
 C = {(x,y,0,2): |x|+|y| <= 1}, a translated planar diamond.
 a=(0,0,0,0), a'=(1,0,0,0), p_t=(0,0,t,t^2) for t=1/j, j=1,2,...
 R=conv(C union {a,a'} union {p_t}).
 This is compact (include limit a) and full-dimensional (the diamond spans two dimensions, and relative to its q=(0,2), the q-projections of a,p_1 give two independent directions). The w=0 face is [a,a'], so a is extreme.

 Write c_*=(-1,0,0,2). Define b_t=p_t-c_*=(1,0,t,t^2-2) for t=1/j, j>=2. Also
 e_+=(1,1/2,0,-2), e_-=(1,-1/2,0,-2), e_0=(2,0,0,-2).
 Let E={e_+,e_-,e_0}, and
 G=(p_1-C) union {b_t:j>=2} union E,
 B=conv(G union -G).
 Although G itself has missing limit b=(1,0,0,-2), it is the midpoint of e_+,e_-; thus B is also the convex hull of a compact set obtained by adding ±b, and is compact. It is centrally symmetric. Its linear span is all R^4: p_1-C supplies the x,y plane via differences, and q(b_{1/2})=(1/2,-7/4), q(p_1-c_*)=(1,-1) are independent. Hence 0 interior, and B is the unit ball of a legitimate norm.

 Every generator of B belongs to R-R: b_t and p_1-C by definition; e_± are a' minus (0,∓1/2,0,2) in C, and e_0=a'-c_*. Therefore B⊂R-R.
 For any convex body K in this norm its thickness is
 Δ_B(K)=min_{u≠0} (h_K(u)+h_K(-u))/h_B(u).
 Indeed distance between two parallel hyperplanes with Euclidean linear functional u and difference of levels d is d/max_{b∈B}u·b. Consequently Δ_B(K)≥1 iff B⊂K-K. Our R has Δ≥1, and its w-range [0,2] and B's w-range [-2,2] imply Δ≤1. Thus Δ=1.

 To prove reducedness, suppose compact convex S⊂R still has Δ_B(S)≥1, equivalently B⊂S-S.
 For t=1/j, define L_t(x,y,z,w)=w−2tz. On each p_s it has value s^2−2ts=(s−t)^2−t^2. On [a,a'] value 0; on all C value 2. Hence its unique minimum in R is p_t (value −t²), and maximum is exactly C (value 2), since for s∈(0,1] we have s²−2ts<2. Uniqueness and exact face follow also on the convex hull because all generating points outside the indicated min/max faces have strict inequalities and the generator set is compact.
 For every t with j>=2, B contains b_t=p_t-c_*, and L_t(b_t)=−t²−2 equals the minimum of L_t on R−R. Any representation b_t=s-s' with s,s'∈S⊂R must use s=p_t and s'∈C (indeed s'=c_*). Thus S contains all p_t and their limit a.
 For t=1, B contains every p_1-c, c∈C; by precisely the same uniqueness argument every such representation must use p_1 and c. Hence S contains p_1 and all C.
 Finally e_0=(2,0,0,-2) belongs to B. Any representation s-s'=e_0 inside R has w(s)=0,w(s')=2, so s∈[a,a'] and s'∈C. Its x-coordinate equals2, the sum of maximal x(s)=1 and maximal −x(s')=1; this forces s=a'. Thus S includes every generator of R, and S=R. This proves reducedness.

 No norm-unit chord from a has direction in ext(B), even *without* requiring the support-plane condition in the thickness-chord definition. By finite-dimensional compact-generator convexity, every extreme point of B belongs to the compact generator set G∪(-G)∪{±b}, and ±b are nonextreme midpoints. Therefore ext(B)⊂G∪(-G). Check a−R=-R:
 - Every b_t and every point of p_1-C has z>0, while -R has z≤0.
 - Every point of -(p_1-C), -b_t, and -E has w>0, while -R has w≤0.
 - Every point of E has w=-2. The w=-2 face of -R is -C, whose x,y coordinates satisfy |x|+|y|≤1. The points e_± and e_0 lie outside this diamond.
 Hence ext(B)∩(a−R)=∅. As B is symmetric, ext(B)∩(R−a)=∅ too. A norm-length-1 chord from a parallel to a radius terminating at an extreme B-point would have difference exactly ±that point, impossible. In contrast b=(1,0,0,-2) belongs to the closure of ext(B): each b_t is the unique L_t-minimizer on B. To verify the last assertion, all generators lie in R−R and equality L_t=−t²−2 holds only if the minuend is p_t and subtrahend in C. For j>=2, among generators the only possible projection q=(t,t²−2) is b_t; all negative generators have positive w, e's q=(0,-2), and p_1-C q=(1,-1). Thus b_t exposed. The chord c_*a has vector b, lies between w=0 and w=2 supporting hyperplanes of R, and ||b||_B=1 because w(B)∈[-2,2]. It realizes exactly the existing theorem with closure.
 
### Optional all dimensions >=4 
For m>0 put R'=R×[-1/2,1/2]^m and B'=B×[-1,1]^m. Then B'⊂R'−R', Δ=1 by the w-direction. In fact to prove reducedness one cannot merely assume products of arbitrary reduced bodies are reduced without checking, but the known product lemma in Lassak–Martini p416 (equal-thickness product in max norm) applies. A direct proof here is also easy: for each forced p_t (or top c with p1−c), pair every cube extreme vector σ∈{−1,1}^m with the above forced difference generator; then any representation inside R' has exactly the forced R-coordinate and first cube endpoint σ/2 (or −σ/2 for the second endpoint). For e_0 likewise. Thus the product of every generator of R with every cube vertex belongs to any S with B'⊂S−S. Hence S=R'. Also ext(B')=ext(B)×{−1,1}^m (standard product characterization), so no norm-length-1 chord from (a,σ/2), extreme of R', can have direction in ext(B'). This gives all d≥4.

## Related Work
Fresh official entire LTS /api/solved 89,212 rows, exact DOI/source/title/phrase plus author pair no hits. Actual current repository README blob 52816b87ea3d21d22e2e15b7f40b969e4d365567, no DOI or extreme-thickness counterpart. Targeted multiple exact searches for "extreme thickness chord", closure, counterexample, and later reduced-body surveys give only original question and related general results; no direct published resolution located. Publisher metadata verified, full paper read in author-uploaded ResearchGate reproduction, not publisher subscription PDF. No absolute novelty claim. Separate P1/P2 and Conj1 settled by Richter 2018 10.1007/s13366-017-0368-0 (publisher abstract verified), not counted here. Other questions remain unrelated. 


## AI Usage

Research led by OpenAI Dot, which developed the proof and exposition.

## AI Reviewers

Independent OpenAI Dot mathematical and source review passed on 25 December 2026. No human peer review or Lean formalization is claimed.

