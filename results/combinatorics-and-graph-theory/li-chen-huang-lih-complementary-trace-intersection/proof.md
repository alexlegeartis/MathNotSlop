
# Li–Chen–Huang–Lih 2013, Problem 12: two complementary trace levels

Full analytical answer, independently AI-reviewed. Original: Wei-Tian Li, Bor-Liang Chen, Kuo-Ching Huang, Ko-Wei Lih, “Intersecting k-Uniform Families Containing all the k-Subsets of a Given Set,” Electronic J. Combin. 20(3) (2013), #P38, DOI 10.37236/3213, §5, printed p. 7 (the statement is just before Lemma 13), https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p38/pdf/#page=7, primary indexed lines 556–560. Exact original asks, for integers n<m, k≤n<2k−3, d<c<k and c+d=n, to characterize the maximum intersecting subfamilies of k-sets having exactly c or exactly d points in [n]. This is Problem 12, not Problems 3/4 of the same paper. Their Lemma 13 solves only sufficiently large m, with the internal-star case below. They credit Wang–Zhang 2011 for the different balanced two-block case with both admissible trace sizes at most half of either block; it is outside the asymmetric complementary trace domain here (c>n/2). The 2017 Wang–Zhang “containing a given family” DOI 10.1016/j.disc.2016.07.027 solves Problems 3/4 through r=k, and Frankl 2020 DOI 10.37236/8682 gives their value in his Thm.4. A 2025 paper on Frankl's cross-intersecting conjecture also cites the 2020 solution to the value in Problems 3/4; it does not settle P12. Exact target/author/title/DOI and variant prior searches including 2025–26 did not find another full answer. Independent complete live LTS solved-export scan of 81,755 records matched none by title, DOI or exact EJC paper identifier. No absolute priority claim.

## Answer

Write X=[n], Y=[m]∖X, s=m−n, a=k−c, b=k−d, N=C(n,d). We have 1≤a<b, 1≤d<n/2, a+b=2k−n. The two available levels consist of A: c points in X and a in Y, and B: d points in X and b in Y. Use binomials C(s,j)=0 when j>s.

* If s<a+b (equivalently m<2k), the entire available family is uniquely maximum (size N[C(s,a)+C(s,b)]), even if a level is empty.
* If s=a+b (m=2k), the maximum is N C(s,b), and every maximum family chooses one of each complementary pair in [m], independently.
* If a+b<s<2b, the entire B level is uniquely maximum (size N C(s,b)).
* If s≥2b, define
  M_X=N[(c/n)C(s,a)+(d/n)C(s,b)],
  M_Y=N[(a/s)C(s,a)+(b/s)C(s,b)].
  The maximum is max(M_X,M_Y). Every maximum family is precisely all available members containing a fixed element of X if M_X is the larger, or all available members containing a fixed element of Y if M_Y is the larger. At a tie both classes are allowed, with no additional maximizers.

All formulas work in the stated original ranges, including m<2k as literally allowed in Problem 12 even though the main definition earlier imposed m≥2k. The argument actually only uses 1≤d<c<k≤n and c+d=n. No ambient unconstrained EKR-maximum claim.

## Fibres and the exact shadow objective

Index fibres by U∈binom(X,d). Let B_U⊂binom(Y,b) be the outside traces of choices having inside trace U. Let A_U⊂binom(Y,a) be the outside traces of choices having inside trace X∖U. Two A-sets always intersect in X, and an A-set in fibre U can fail to meet a B-set only in the same fibre U. The two different B-fibres U,V must be cross-intersecting outside exactly if U∩V=∅; each single B-fibre has its common nonempty inside U. For each fixed B selection satisfying these cross conditions, maximize A by adding all a-sets meeting every member of B_U. Thus, putting A0=C(s,a), B0=C(s,b), its best total size is
   N A0 + Σ_U [ |B_U| − |∂_a (overline B_U)| ],
where overline B_U={Y∖B:B∈B_U} consists of r=s−b element sets, and ∂_a comprises all a-subsets of at least one complement. In any maximum A is exactly that completion.

For s<a+b all ambient k-sets meet; s=a+b means their only disjointness is exact complementation, which exchanges A and B. Hence the first two claims. When a+b<s<2b no two B-sets can be disjoint, so the choice decouples over U. Here r>a and B0>A0: if b≤s/2 this is monotonicity of binomial coefficients, otherwise use C(s,b)=C(s,s−b) with a<s−b<s/2. For a nonempty proper B_U, normalized shadow is strictly larger than its normalized size:
  |∂_a overline B_U| / A0 > |B_U| / B0.
Indeed use the Lovász form of Kruskal–Katona, writing |B_U|=C(t,r) with r≤t<s. It bounds the shadow below by C(t,a), and C(t,a)/C(t,r) decreases strictly on t≥r for a<r (the reciprocal is a positive constant times ∏_{j=a}^{r−1}(t−j)). Thus the gain is <(B0−A0)|B_U|/B0 when partial, equal at empty/full, and strictly maximized at full. This proves the third claim.

## Single-fibre chord estimates for s≥2b

Set p=b/s, x_U=|B_U|/B0, G=B0−A0>0, H=p B0−(1−a/s) A0. The value G is the gain of a full fibre, and H the gain of an exterior star on either level, within one fibre. For e=a or b, where r=s−b≥b, the Lovász shadow bound is
  |∂_e overline B_U|/C(s,e) ≥ f_e(x_U),
where f_e(0)=0 and at x_U>0, |B_U|=C(t,r), f_e(x_U)=C(t,e)/C(s,e). If e=r equality here by definition. The values at x=0,p,1 are 0, 1−e/s, 1 since C(s−1,r)=p C(s,r); these are the actual minimum shadow values at the three knots (empty, complete r-layer on an (s−1)-set, full). The function is above the two chords joining the knots and *strictly* above between them when e<r. For 0<x<p this is the ratio argument above. For p<x<1, use strict concavity of C(t,e) as a function of C(t,r) on [s−1,s] when e<r. Indeed F=C(t,e), K=C(t,r)=FQ with Q a positive constant times ∏_{j=e}^{r−1}(t−j); K'/F'=Q+Q'(F/F') is strictly increasing since Q is increasing, Q'>0 is nondecreasing, and F/F'=(Σ_{j=0}^{e−1}(t−j)^{−1})^{−1} is positive increasing. Hence F'/K' strictly decreases. For e=r the two chords equal the line f_e(x)=x (this only occurs at e=b, s=2b). For e=a the bound is always strict away from endpoints and knot; at the nontrivial knot equality means overline B_U is the entire r-layer on an (s−1)-set, so B_U is an exterior star. This equality follows by iterating Lovász from any lower shadow to the immediate shadow. One-step equality in the Lovász bound holds exactly for the complete layer; see Keevash, “Shadows and intersections: stability and new proofs,” Adv. Math. 218 (2008), 1685–1703, §1, https://people.maths.ox.ac.uk/keevash/papers/kk-journal.pdf#page=2 (cites Lovász problem 13.31). Iteration is strict if the first step is strict, since C(t,j) is strictly increasing for t≥j. In particular the gain of fibre U lies below the piecewise linear interpolation of (0,0),(p,H),(1,G), with equality only at the knots and the stated star condition at p.

In the independent-set graph on traces (the Kneser disjointness relation on d-sets of X), if U,V are disjoint then B_V misses ∂_b overline B_U. The chord from (p,1−p) to (1,1) therefore gives, whenever x_U>p,
   x_V ≤ p(1−x_U)/(1−p).
For any U define q_U=(x_U−p)_+/(1−p), z_U=(1−x_U/p)_+. The support of q is an intersecting family of traces; and for disjoint U,V with q_U>0, z_V≥q_U. The fibre's gain is at most H+(G−H)q_U−H z_U.

## Strict expansion on the trace graph and optimization

The Erdős–Ko–Rado theorem with equality for n>2d says each intersecting family of d-subsets has at most α=C(n−1,d−1) members, and every attaining one is a star. Let T be any intersecting trace family and Γ(T) the set of traces disjoint from some member of T; these sets are disjoint, and let R be the remaining traces. For each i∈X, T together with all members of R containing i is intersecting. Averaging its size over uniform i bounds |T|+(α/N)|R| by α, giving
   |Γ(T)| ≥ (N/α−1)|T|.
Moreover, strict when 0<|T|<α. For if equality holds, for every i the augmented family is a maximum star, with center j(i)∈ I=∩_{U∈T}U, so I≠∅. If |I|≥2, choose i∉I, choose j'∈I distinct from j(i), and take a d-set containing j(i) but avoiding i,j' (feasible since n−2≥d). It belongs to the maximum star at j(i) but to neither T nor the added family at i, impossible. If I={j}, for every i one has R∩star(i)=star(j)∖T. A residual member would belong to some star(i) and not to another, impossible. Thus R is empty, and equality in the average forces |T|=α. If d=1 there never is a nonempty smaller T, so the strict statement is vacuous. This proof of strictness does not assume a separate classification of imprimitive tensor products.

Using layer cake for T_t={U:q_U>t}, the gap bound gives
   Σ_U z_U ≥ (N/α−1) Σ_U q_U,
and 0≤Σ_U q_U≤α. If H≤0, gains at x≤p are ≤0, and at x≥p they are ≤Gq_U; hence total ≤αG. Equality forces q=1 at a maximum independent support T, no other B could survive because a full fibre forbids all B in a disjoint trace, and the maximal independent T dominates its exterior. By EKR completion, exactly an X-centered star (u∈T iff its trace contains the fixed X element; A_U full precisely when u∉T). If H>0, sum gives at most
   NH+(G−NH/α) Σ_U q_U ≤ max(NH, αG).
Both endpoints attained by full X- or Y-centered stars of the two allowed levels. If αG>NH, need Σ q=α as before. If NH>αG, need q≡0 and equality in each fibre (and z≡0), hence all B_U exterior stars; their centers agree along every disjoint pair because two b-stars at different centers contain disjoint b-sets for s≥2b (put the two centers in opposite halves and choose disjoint extras). The trace disjointness graph is connected: two d-sets differing by one point have a common disjoint d-set since n−(d+1)≥d, and the single-exchange graph is connected. Thus all centers agree, and A completes to that same exterior star. At equality NH=αG, H>0. Each fibre must attain its chord, so x_U is 0,p,1 and q is the indicator of some T. Equality in the strict expansion above forces T empty or maximum; if empty, z≡0 and all external stars match, and if maximum, all remaining fibres are blocked, giving the internal star. No additional ties.

Finally N A0+αG = M_X and N A0+NH = M_Y. This finishes the full all-parameters classification, neither an asymptotic nor an algorithm.


Independent AI mathematical review passed; no external or formal verification.
