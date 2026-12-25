# The sharp minimum-facet bound for 4-polytopes (Bezdek–Bezdek–Makai–McMullen 1990)
Freeze 2026-12-25, root proof and source audit completed. Two explicitly numbered historical conjectures on same p95; same proof group, distinct ledger keys. Conj1 appears new exact finite bound; Conj2 already follows from 1991 incidence order theorem even if not explicitly identified, so not a greenfield independent result. The separate exact finite optimality of joins in 5D is NOT proved.

Primary: A. Bezdek, K. Bezdek, E. Makai Jr., P. McMullen, “Facets with fewest vertices”, Monatshefte für Mathematik 109 (June 1990), 89–96, DOI10.1007/BF01302928. Official https://link.springer.com/article/10.1007/BF01302928. Author-uploaded primary PDF printed p95, actual page 7, directly extracted: https://www.researchgate.net/profile/K-Bezdek/publication/226494970_Facets_with_fewest_vertices/links/00b7d52758278d6164000000/Facets-with-fewest-vertices.pdf#page=7 . Definition p89: m(v,d)=maximum over v-vertex convex d-polytopes of the minimum number of vertices of a facet (authors call smallest universally guaranteed upper bound). Exact Conjecture1 p95 m(v,4)≤√(8v+9)−3; exact Conjecture2 immediately after lim_{v→∞}m(v,5)/v=1/2 (OCR loses denominator; surrounding text and context unambiguous). Authors §4/p92 already prove dual cyclic polytopes provide sharp lower examples at infinitely many v; §3 Theorem2 joins polygons give sharp order conjectured in d5. Adjacent final supplement about exact optimality of joins in d5 not resolved here.

## Complete proof of Conjecture1
Let P be an arbitrary 4-polytope with M vertices, k=min facet vertex count. Dualize to Q=P* after translation to interior origin. Q has N vertices and M facets; every vertex is in at least k facets. Write I for number vertex–facet incidences, E=#edges of Q, r_F for #vertices in facet F. I=Σ_F r_F≥Nk and ≥4M, k≥4.

Each vertex figure is a 3-polytope, so if d_x is graph degree of x in Q, incident facet number ≤2d_x−4 by Euler and each face ≥3 edges. Thus I≤4E−4N, and k≤2(N−1)−4=2N−6 gives N≥N0=(k+6)/2. When k is odd, additionally d_x≥(k+5)/2 gives 4E≥N(k+5).

Each facet F is a convex 3-polytope with ≤3r_F−6 edges. Since a Q-edge with both endpoints in F is an edge of F, at least (r_F−3)(r_F−4)/2 unordered pairs of F's vertices are nonedges of Q. Any nonedge pair of Q belongs to at most two distinct facets: the intersection of three distinct facets of a 4-polytope is a face of dimension at most one, because a ridge belongs to exactly two facets; a one-dimensional face has only its two adjacent endpoints. Thus
  Σ_F(r_F²−7r_F+12) ≤ 4(C(N,2)−E) =2N(N−1)−4E.
Using Cauchy I²≤M Σ_F r_F² and 4E≥I+4N, obtain
  I²/M−6I+12M≤2N²−6N.  (1)
For odd k use 4E≥N(k+5) instead to obtain
  I²/M−7I+12M≤2N²−(k+7)N. (2)

Set M0=k(k+6)/8. We prove M≥M0. Suppose M<M0. The basic N≥N0 ensures Nk≥4M0>4M. Since I≥Nk, the functions I↦I²/M−6I and I↦I²/M−7I are strictly increasing on I≥4M. Hence substituting Nk in (1) gives necessary D(N,M)≤0, where
 D(N,M)=N²k²/M−6Nk+12M−2N²+6N.
For odd k, (2) gives stronger necessary D(N,M)+N≤0.
For fixed N,k, derivative in M of D is 12−(Nk/M)²≤−4 on M≤M0, strictly less if M<M0. Therefore D(N,M)>D(N,M0)+4(M0−M) under the assumed strict deficit.
At M=M0 direct expansion yields
  D(N,M0)=A x²−6x,  x=N−N0≥0,  A=6(k−2)/(k+6).
(In particular the constant vanishes at N0; derivative there −6.) Its real minimum is −9/A=−3(k+6)/(2(k−2)).

Even k≥8: M0 integer because k=2p gives p(p+3)/2, integer. Hence M0−M≥1; and −9/A ≥−7/2 for k≥8. D(N,M)>0 contradiction.
Even k=6: M0=9, N0=6, A=2; x integer, min_{x≥0 integer}(2x²−6x)=−4 (x=1,2). M0−M≥1 and strict derivative bound yield D>0 contradiction.
k=4: M0=5, and every 4-polytope has ≥5 facets, contradiction.
Odd k≥5: N≥(k+7)/2≥6, while 9/A≤11/2 for k≥5. Therefore D(N,M)+N >−9/A+N>0 regardless of rounding, contradiction.
All cases impossible. Thus M≥k(k+6)/8 and k≤√(8M+9)−3. Since P arbitrary, Conj1 exactly true. At infinitely many M=s(s−3)/2, cyclic C(s,4) is simplicial and 2-neighborly; every vertex figure triangulated sphere has s−1 vertices and thus exactly 2s−6 triangular facets, so dual has minimum facet k=2s−6 exactly giving equality. This sharpness is already original §4, credited.

## Conjecture2 and quantitative consequence
For any 5-polytope P with v vertices choose smallest facet F (w vertices). By the proved bound, F has a facet G (a ridge of P) with ≤√(8w+9)−3 vertices. Its other incident facet F' of P has ≥w vertices by minimality, and F∩F'=G. Consequently
 v≥2w−√(8w+9)+3.
Solving gives w≤(v−1+√(4v+1))/2. Indeed if 2w−v+3≤0 trivial, else square it against √(8w+9), obtaining 4w²+4(1−v)w+v²−6v≤0. This follows the general recurrence on original p95 with sharp constant.
For v≥6 take join of two polygons with floor(v/2),ceil(v/2) vertices in affine independent planes in R^5. The only facets are join of either polygon with an edge of the other, so min facet vertices floor(v/2)+2. Hence
 floor(v/2)+2 ≤m(v,5)≤ floor((v−1+√(4v+1))/2).
Divide by v and squeeze: limit=1/2, original Conj2 exact. No claim of exact optimum for each v in d5. Lower construction explicitly known in 1990 Thm2.

## Priority and categorization
Complete raw MathNotSlop README length 668286 chars and official live LTS /api/solved corpus86721 rows screened exact title, DOI BF01302928, all authors, formula and synonyms: zero hits. All previous accessible geometry ledger searched author/title, no duplicate. Targeted ordinary literature (including arXiv, AI repositories AIRR/Hexagon/EulerSolve indexed) manuscript exact title and formula: no direct finite proof for Conj1. No assertion absolute chronological firstness.
Important adjacent prior: H. Edelsbrunner and M. Sharir, “A hyperplane incidence problem with applications to counting distances”, 1991, primary https://pub.ista.ac.at/~edels/Papers/1991-01-HyperplaneIncidence.pdf (Lemma2.1 and Thm2.2). They give I(v,F)=O(F√v+v), and sharper general I(v,F)=O((vF)^{2/3}+v+F). Their hypotheses no 3 collinear points, no 3 hyperplanes meet a 2-flat, common supporting halfspaces hold for all vertices/facet supports of 4-polytope: translate origin inside, normalize facet equations a_i·x=1. Any 3 supports with common 2-flat must have normal rank≤2 and consistent equations, hence a linear dependency with coefficients summing to 0, giving 3 collinear vertices a_i of dual, impossible. UBT (or Euler bound on dual using 4 facet vertices and vertex figures) gives v≤F(F−3)/2, so F=Ω(√v); Lemma2.1 yields minimum facet size ≤I/F=O(√v). The original recurrence with this order already implies Conj2, and their Remark2 even notes standard K3,3 forbidden incidence estimate O(F v^{2/3}+v) sufficient for same limit. Hence do not portray order or Conj2 as new mathematical content; explicit connection and finite bound from exact Conj1 here. The sharp finite Conj1 with constant and additive normalization does not follow from big-O. 2005 Brass–Moser–Pach Research Problems in Discrete Geometry p297 Problem7 related total incidence question cites Edelsbrunner–Sharir; not exact Conj1. Kalai 1994/97 and Meisinger–Kleinschmidt–Kalai 2000 citations concern bounded small-dimensional faces/quotients, not finite smallest-facet bound. Root checked the exact primary p. 95 statements, incidence bounds, parity and integer case analysis, and the five-dimensional recurrence.


## AI Usage
OpenAI Dot selected and screened the historical conjectures, derived the sharp incidence inequality and parity argument, and obtained the quantitative five-dimensional consequence.

## AI Reviewers
Root review checked the source's numbered conjectures, all counting and rounding steps, and the prior incidence-order implication. No human peer review or formalization is claimed.

