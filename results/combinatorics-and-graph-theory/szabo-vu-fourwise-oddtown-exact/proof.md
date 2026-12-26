# Szabó–Vu (2005): exact extremal 4-wise oddtown size

Complete proof of the highlighted large-n four-wise case. Independent AI mathematical and source review completed.

Primary T. Szabó and V. H. Vu, Exact k-wise intersection theorems, Graphs and Combinatorics 21(2) (2005), 247–261, DOI 10.1007/s00373-005-0609-0. Exact §5 p259 PDF https://www.research-collection.ethz.ch/server/api/core/bitstreams/0c567c00-2015-4580-b949-5ad804a045e8/content#page=14, author preprint https://page.mi.fu-berlin.de/szabo/PDF/k-wise.pdf#page=13. Short exact excerpt: “The first unknown case is that of the 4-wise oddtown families, where the size of the extremal family is between \(3n-12\) and \(3n-9\).” The preceding sentence conjectures Construction A optimal for every k≥3 for sufficiently large n. Their Theorem 1.2 gives this interval in the k=4 case for n≥11. We settle the highlighted k=4 case for all n≥10, not the general k conjecture. The 2006 Szabó project description https://people.inf.ethz.ch/emo/Internships/IPs06/TSza.pdf repeats the 4-wise exact extremal question and interval; not a separate count. If interpreted as asking all tiny n as well, n<10 not classified here. The 2005 primary expressly concerns sufficiently large n.

## Main theorem
A 4-wise oddtown is a simple family \(\mathcal F\subseteq2^{[n]}\) such that each member has odd size and every four distinct members have even common intersection. For every \(n\ge10\), the maximum is
\[
|\mathcal F|_{\max}=3(n-4).
\]
The lower construction is already due to Szabó–Vu (Construction A). Our upper bound strengthens the previous \(3n-9\) by exactly closing the gap. A related rank theorem: if such a family of distinct sets has binary incidence rank \(d\ge5\), then \(|\mathcal F|\le3d-6\). This rank bound is also sharp for all d≥5 with ground-set size d+2 via the same construction.

## Multilinear notation and elementary peeling
Work over \(\mathbb F_2\); identify sets with binary incidence vectors, and define symmetric multilinear forms
\[
 T_j(v_1,\ldots,v_j)=\sum_{a=1}^n\prod_{i=1}^j(v_i)_a.
\]
Repeated operands may be collapsed, because all coordinates are 0 or 1. The hypotheses are \(T_1(x)=1\) for each x∈F, and \(T_4(x,y,z,t)=0\) for distinct members. Let \(V=\operatorname{span}_{\mathbb F_2}\mathcal F\), d its dimension. The odd hyperplane \(\{x\in V:T_1(x)=1\}\) has \(2^{d-1}\) points when d≥1; for d≤3 this gives at most four members, and d=0 means empty.

Use the peeling step of Szabó–Vu Lemma 2.1: choose a largest t∈{1,2,3} for which some t distinct members \(A_1,\ldots,A_t\) have odd intersection. It exists for any nonempty family. The linear functional \(\ell(x)=T_{t+1}(x,A_1,\ldots,A_t)\) is 1 on every \(A_i\), and 0 on all other members (maximality if t<3, hypothesis if t=3). Thus after deleting these t members, the remaining family has rank at most d−1 and retains the 4-wise oddtown property. This is the known part of the proof.

## Affine four-dimensional core
We require the following two facts.

First, a rank-4 family has at most seven members. If it had eight, it would consist of the entire odd affine 3-space \(Q=\{x\in V:T_1(x)=1\}\). For distinct x,y,z in Q their sum w=x+y+z is another point of Q, distinct from all three. Hence
\[
0=T_4(x,y,z,x+y+z)=T_3(x,y,z)
\]
because the expansion has three identical summands. All triple intersections are therefore even. For any distinct x,y∈Q, choose an affine 2-plane through y avoiding x, with other points a,b,c; then \(a+b+c=y\) and none of a,b,c equals x or y. Consequently \(T_2(x,y)=T_3(x,y,y)=\sum_{q\in\{a,b,c\}}T_3(x,y,q)=0\). Finally express x itself as the sum of three other points of an affine plane through x; then \(1=T_1(x)=T_2(x,x)=0\), a contradiction. This proves the rank-4 bound without finite checks.

Second, assume the family is seven distinct odd vectors \(C=Q\setminus\{w\}\) in a rank-4 space U, satisfying the 4-wise restriction. Let
\[
D=\{u\in U:T_1(u)=0,\quad T_4(u,x,y,z)=0\ \text{for all distinct }x,y,z\in C\}.
\]
It is a linear subspace of the three-dimensional even direction space of Q. We prove \(\dim D\le1\).

Suppose u,v∈D are independent. If three members \(x,y,z\in C\) have \(T_3(x,y,z)=1\), then their affine sum must be w: otherwise \(x+y+z\in C\) is distinct, and the preceding fourfold expansion gives zero. More importantly, for any nonzero u∈D, if \(x+u\) is neither in \(\{x,y,z\}\) nor w, then \(x+u\in C\) is a fourth distinct member and
\[
0=T_4(u,x,y,z)=T_4(x+u,x,y,z)+T_4(x,x,y,z)=0+T_3(x,y,z)=1,
\]
impossible. The same holds for y and z. Translation by u is a perfect matching of Q; restricted to C, it leaves exactly the one point w+u unmatched. Any triple whose every point is paired within that triple or left unmatched must consist of the unmatched point and one u-pair, because it has odd size. Thus every odd-intersection triple in C contains w+u and a u-pair. Applying this also to v, such a triple must be exactly
\[
\{w+u,w+v,w+u+v\}.
\]
Indeed w+u,w+v are distinct and the u-partner of w+v is w+u+v, another member of C. No other triple can have odd intersection.

Choose \(x\in C\) outside that possible exceptional triple. Then all distinct triple forms involving x vanish. For any \(y\in C\setminus\{x\}\), choose an affine plane through y in Q that avoids both x and w. It exists: a 3-dimensional binary vector space has seven 2-dimensional linear subspaces, and each nonzero direction (x−y or w−y) belongs to exactly three, so at most six are forbidden. Its other three points \(a,b,c\) belong to C and are distinct from x,y, with sum y. Hence
\[
 T_2(x,y)=T_3(x,y,y)=T_3(x,y,a)+T_3(x,y,b)+T_3(x,y,c)=0.
\]
Choose an affine plane through x avoiding w (at most three directions forbidden). Its other three members of C sum to x. Pairing with x now gives \(T_1(x)=T_2(x,x)=0\), contradicting oddness. Therefore \(\dim D\le1\).

Both affine-space facts are exact over the incidence-vector field; no assumption on realizability of arbitrary multilinear forms is used beyond coordinate product/repetition and odd linear form.

## Rank bound
For d=5, the peeling step and rank-4 bound imply \(|F|\le3+7=10\) (less when remaining rank≤3). Assume equality 10. Then t=3, and after deleting an odd-intersection triple \(A_1,A_2,A_3\) the remaining core C consists of seven vectors spanning a rank-4 subspace U. Its members are precisely the odd affine hyperplane Q of U minus a single point w, since Q has eight points. The peeling functional \(\ell\) is nonzero and vanishes on U, so \(U=\ker(\ell|_V)\). Consequently \(u=A_1+A_2\) and \(v=A_1+A_3\) belong to U, are even, and are independent: both nonzero, distinct (all A_i distinct), and over \(\mathbb F_2\) this is exactly independence of two nonzero vectors. For every distinct x,y,z in C, each A_i is outside C, so \(T_4(A_i,x,y,z)=0\) by hypothesis. Multilinearity implies \(T_4(u,x,y,z)=T_4(v,x,y,z)=0\). Thus u,v∈D, contradicting \(\dim D\le1\). This rules out equality 10 and establishes \(|F|\le9=3d-6\) for d=5.

For d≥6 induct. Peel at most three members, rank d'≤d−1. If d'≥5, induction gives \(|F|\le3+3d'-6\le3d-6\). If d'≤4, the small rank bounds give \(|F|\le3+7=10\le3d-6\). Done. This proof sharpens the known generic rank bound by three at k=4; the only additional obstruction is the rank-five equality case.

## Convert rank into ground-set bound
We use a precise published estimate from the primary paper, Theorem 3.1 p253 (PDF p9). Define W to be the span of incidence vectors of basis sets, i.e. nonempty even intersections of three distinct members of F, and let \(b=\dim W\). Such a vector is orthogonal to every F element: for one of its three defining members the inner product equals its even size, for any other member it is a four-wise intersection. Thus \(W\subseteq V^\perp\), so d≤n−b.

Theorem 3.1 of Szabó–Vu is for k-wise oddtown l-multisystems with \(b\le k-2\). For simple families \(l=1\) and \(k=4\), if b≤1 the theorem therefore bounds
\[
 |F|\le\max\{5n/3,\ 7(n-2)/3\}.
\]
This follows by taking i=0,1 in their exact bound \(\max_{0\le i\le b}(2^{i+1}l+k-1)(n-2i)/3\). For n≥11 both terms≤3n−12. For n=10 the maximum is 56/3<19, hence the integer bound is ≤18=3n−12. (The bound for b=0 alone is smaller; including i=1 when unavailable only weakens.) If b≥2, then d≤n−2. When d≥5 the rank theorem gives \(|F|\le3d-6\le3n-12\); if d≤4 then at most seven members, also smaller for n≥10. These two alternatives cover every b, including b>2 where the source's theorem need not apply.

For lower bound take two disjoint pairs P,Q of ground points. For each of the n−4 remaining points i, include \(\{i\}\), \(\{i\}\cup P\), and \(\{i\}\cup Q\), a total of 3(n−4) distinct odd sets. Any four distinct sets cannot share a point outside P∪Q since such a point belongs to only three sets, and their intersection inside P∪Q is a union of whole pairs, hence even. This is a specialization of the known Construction A. Its rank is n−2 (the private singleton indicators and the two pair indicators span, with disjoint supports), so choosing n=d+2 shows the rank theorem is sharp for d≥5. This latter rank statement remains valid even when n<10 and does not assert ground-set maximality there.

## Related Work and provenance
Primary exact 2005 conjecture §5 and Theorem3.1 verified, also original rank peeling Lemma2.1. Cao–Hwang–West 2007 obtains general bound ≤3n for k4 in its broader setting, not this exact constant; Liu–Liu 2009 general restricted intersections similarly distinct. Sudakov–Vieira 2018 extends eventown and composite-moduli questions, not this k4 exact case. O'Neill–Verstraëte 2022 and Johnston–O'Neill 2025 consider stricter intersection conditions/cross families; Dong–Ouyang–Wei arXiv:2606.11139v2 (Dec14 2026) obtains sharp asymptotics for all parity vectors with all lower intersection parities prescribed, not the original problem where only weights and 4-wise intersections restricted; no exact 3n−12 bound located. Existing MathNotSlop Dec24 note on cross-oddtown partition rank (O'Neill–Verstraëte 2020/22) concerns different cross families and incidence-rank conjectures, not simple 4-wise exact maximum. Current MNS README blob a13bfa1cf788aafce7db3f30851a90d3670e583c and indexed exact searches found no equivalent.
Direct LTS full 92,252 records no hit for oddtown/author/source ID. aiXiv/EulerSolve direct no match, Hexagon oddtown query 0 works; ProbXiv oddtown query five results on different questions (Frege, q-analogue, large-t cross-family tuples, composite moduli, multipartite covers), no exact question. TrueTuring direct404 (archive limitation). DataCite title search yielded ten, known distinct arXiv items plus two French Oddtown I/II records currently inspected for scope. No absolute novelty claim.
No separate count for general rank lemma, lower construction, or 2006 repetition. No claim for all k or n<10. No prize. AI Usage: OpenAI Dot subagent devised the affine core obstruction, independently checked proof and primary literature, performed small exact parity-system explorations (not required in final proof), and checked priority. An independent OpenAI Dot reviewer verified the source's exact highlighted first unknown case, Theorem 3.1, the rank-four and punctured-core arguments, the rank-five obstruction, induction and rank-to-ground conversion.

DataCite two additional French title results resolved to Valentin Ovsienko's 2013 popular expositions in CNRS Images des mathématiques, URLs https://images.math.cnrs.fr/oddtown-and-eventown-i/ and https://images.math.cnrs.fr/oddtown-et-eventown-ii/. Full texts inaccessible via indexed/open tool, exact 4-wise searches no relevant result. Metadata alone does not exclude any unknown claim inside, so retain this minor archive limitation. All other DataCite items concern explicitly different modulo/composite, q-analogues, lattice paths, supersaturation, stronger k-wise parity conditions or cross roles.
