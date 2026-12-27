# Füredi–Quinn 1984 Conjecture 1: the rank profile of the level-trace-extremal families

Frozen at scheduled II14:25 pass on December 27, 2026. **Complete affirmative candidate, root independent review pending.** Exact key furedi-quinn:1984:traces-of-finite-sets:conjecture1-rank-profile; attempt scheduledII-20261227-1425-furedi-quinn-cubical-euler-moment-inversion. One historical question; no new count for old partial cases or for the 1994 reprise.

## Exact source and scope

Zoltán Füredi and Frank Quinn, *Traces of finite sets*, Ars Combinatoria 18 (1984), 195–200, author archived PDF https://www.renyi.hu/~furedi/PUBS3/furedi_035_quinn_traces.pdf#page=2 . Visual screenshot printed p196 (§2) confirms Conjecture 1: if F is a K^t_l-extremal family and F_j is its j-element level, then |F_j|=|F(n,t,l)_j|. Here K^t_l denotes all l-subsets of a t-element set, forbidden as traces on *any* t-subset. Theorem 1 and Sauer's theorem give maximum size sum_{i=0}^{t-1} C(n,i), and construct F(n,t,l) explicitly in §1. The source proves l=1 and l=t−1 by complement, and notes l=0,t trivial. P197 also credits Anstee for t=3,l=2. 

Füredi–Pach, *Traces of finite sets: extremal problems and geometric applications*, written February 1992, published 1994 in Extremal Problems for Finite Sets, pp251–282, reposes exact Conj5.2 on printed copy pp5–6 at https://www.renyi.hu/~furedi/PUBS3/furedi_135_pach_traces.pdf#page=5 . Nicolas Bousquet 2013 thesis printed p74, https://perso.liris.cnrs.fr/nbousquet/these.pdf#page=80, explicitly notes exact same rank-profile conjecture in adjacent Problem6. The more demanding characterization of all extremizers is not claimed.

## Theorem

For integers 1≤t≤n, 0≤l≤t, suppose F⊂2^[n] has size sum_{i=0}^{t−1} C(n,i), and for every t-set S at least one l-subset H⊂S is absent as a trace of F on S. Then its complete rank polynomial depends only on n,t,l. In particular it agrees with the known Füredi–Quinn extremal construction, settling Conjecture 1.

In fact let r=n−t, U=2^[n]\F, and write P(n,r,l;z)=sum_{u∈U} z^{|u|}. Then the explicit polynomial identity is

    P(n,r,l;z)= z^l sum_{k=0}^r (z−1)^k sum_{j=0}^{r−k} C(n,j) C(n−j−l,k).

The rank polynomial of F is (1+z)^n−P(n,r,l;z). This is an alternative explicit formula to the original rank counts. Every coefficient in P is nonnegative because it is a counting polynomial; the binomial-basis expression need not have nonnegative monomial terms individually.

## 1. Elementary cubical shattering facts (self-contained)

For a family U⊂2^X let sh(U) be the subsets S⊂X for which every pattern on S occurs as a trace, and st(U) the subsets S for which one full coordinate cube with free coordinates S is contained in U. The latter means some fixed a⊂X\S has a+2^S⊂U, where + is disjoint union. Write lower-extremal if |st(U)|=|U|; equivalently the equalities st(U)=sh(U) and |st(U)|=|U|=|sh(U)| hold, as proved below. Such families are often called ample or shattering-extremal.

Pick a coordinate x and let A,B be its 0/1 slices on X\x, I=A∩B, W=A∪B. Separation according to whether x belongs to a shattered set gives exact identities

    |st(U)|=|st(A)∪st(B)|+|st(I)|,
    |sh(U)|=|sh(W)|+|sh(A)∩sh(B)|.

Here st(I)⊂st(A)∩st(B), and sh(W)⊃sh(A)∪sh(B). Induction on |X|, starting with the empty ground set and allowing empty families, gives the sandwich inequalities

    |st(U)|≤|U|≤|sh(U)|.

In particular the Sauer bound follows from VC dimension.

If U is lower-extremal, the first identity and the sandwich bound force A and B lower-extremal and st(I)=st(A)∩st(B). Induction on ground-set size proves sh(A)=st(A), sh(B)=st(B). Because sh(I)⊂sh(A)∩sh(B)=st(I), I is lower-extremal and both equalities hold. Also
|st(W)|≥|st(A)∪st(B)|=|A|+|B|−|I|=|W|, so W is lower-extremal; by inductive equality sh(W)=st(W). The second identity now gives |sh(U)|=|W|+|I|=|U|, proving the equivalence claimed, including base cases. In particular every face restriction of a lower-extremal family obtained by fixing some coordinates is again lower-extremal.

Let C(U) be the finite cubical complex consisting of all coordinate cubes whose vertices lie in U. Its Euler characteristic is the alternating sum of its numbers of cells of each dimension, with empty complex χ=0. If U is nonempty lower-extremal, then χ(C(U))=1. Indeed, separating cells by whether x is free gives χ(U)=χ(A)+χ(B)−χ(I). If both A,B are nonempty then both contain the empty set in their strongly shattered sets, hence so does I by st(I)=st(A)∩st(B); therefore I≠∅. By induction the result is 1+1−1=1. If only one slice is nonempty there is no crossing cell and the same result holds. This proves the Euler statement directly, without invoking contractibility or a topological realization theorem for ample classes. The sandwich inequality, equality and slice closure are standard facts (Bollobás–Radcliffe 1995, Chalopin–Chepoi–Moran–Warmuth 2018 etc.) and are included for clarity; no claim that these are new.

## 2. Complement cubical reduction

For each r-element free-coordinate set T, its complement S has size t. The missing trace H of weight l gives an r-cube H+2^T contained in U. Hence st(U) contains all sets of size ≤r. But |U|=sum_{i=0}^r C(n,i), because binomial symmetry and the given size of F. The lower sandwich inequality is exactly saturated. Consequently st(U)=sh(U)={S:|S|≤r}, so U has VC dimension r and is lower-extremal.

For each T of size r select one such cube Q_T. Their union U' strongly shatters all sets of size ≤r. The lower sandwich inequality gives |U'|≥|U|; as U'⊂U, equality follows. Thus every vertex of U lies in one chosen top cube, and all ranks of U lie in [l,l+r].

There is only one possible r-cube for each free set T: two different fixed patterns on its complement would differ at some coordinate x, and together their two full T-cubes shatter T∪{x}, contradicting VC dimension r. This also shows that all top-dimensional cubes of U have bottom corner weight l.

More generally for T⊂[n] with |T|=j≤r, define cube-origin family on [n]\T

    U_T={a⊂[n]\T: a+2^T⊂U}.

If U_T shatters S, then U shatters S∪T; hence VC(U_T)≤r−j. On the other hand for every free set S of size r−j in [n]\T, the top cube with free set S∪T in U projects to a full S-cube in U_T with fixed bottom weight l (since coordinates removed from its free set were zero at the bottom). Therefore U_T strongly shatters all sets of size ≤r−j. Sandwich gives its exact maximum size sum_{i≤r−j} C(n−j,i), lower-extremality, and bottom-weight condition. This includes j=r, when the origin family is a single vertex of weight l.

For later induction, the preceding paragraph can be applied to ANY family of size sum_{i≤r} C(n,i) containing a top r-cube with bottom weight l in every free direction; the proof did not require a separate original F once this cubical property is given.

## 3. Euler moments determine every vertex rank

Proceed by induction on r for these maximum families with constant weight-l top cube origins, uniformly over n,l with 0≤l≤n−r. For r=0, U is one weight-l vertex and P=z^l.

Suppose r≥1; the rank polynomials of all U_T with j≥1 depend only on n−j,r−j,l by Section2 and the induction hypothesis. For k=0,...,r, fix a k-set S and restrict U to the face where every coordinate in S is 1 (others free). This restriction is nonempty because U shatters S. It is lower-extremal by the slice lemma. Its cubical Euler characteristic is consequently 1, including k=0.

Sum these Euler equalities over all C(n,k) choices S. A j-cell of C(U) has a free set T of size j and bottom corner a in U_T. It is entirely contained in the face fixing S to ones if and only if S⊂a. In particular it is counted exactly C(|a|,k) times, NOT depending on its free-coordinate positions or top rank. By finite double counting,

    C(n,k)=sum_{a∈U} C(|a|,k)
          +sum_{j=1}^r (-1)^j sum_{|T|=j} sum_{a∈U_T} C(|a|,k).        (1)

The last sums are fixed by induction. Hence the r+1 moments sum_{a∈U} C(|a|,k), k=0,...,r, depend only on n,r,l. All vertex ranks lie in [l,l+r]. If two rank lists differ by numbers d_i at ranks l+i, then their moment differences vanish against every polynomial of degree ≤r (the binomial functions C(x,k) are a basis). Taking the degree-r Lagrange polynomial for each of the r+1 ranks gives d_i=0. This proves uniqueness of the rank profile, in particular equality with F(n,t,l) from the exact original construction and the full conjecture.

## 4. Explicit alternate binomial formula

Let P_{n,r}(z) be U's rank polynomial, keeping l fixed. Equation (1) is precisely the first r+1 derivative/Taylor coefficients at z=1 of

    sum_{j=0}^r (-1)^j C(n,j) P_{n−j,r−j}(z) = z^n mod (z−1)^{r+1}.

Write P=z^l Q, with deg Q≤r by the rank support. Dividing by z^l, a unit modulo (z−1)^{r+1}, and noting the left degree≤r, yields the actual polynomial equality

    sum_{j=0}^r (-1)^j C(n,j) Q_{n−j,r−j}(z)
       = sum_{k=0}^r C(n−l,k)(z−1)^k =: R_{n,r}(z).

Ordinary finite binomial inversion along the diagonal n−r=t gives

    Q_{n,r}(z)=sum_{j=0}^r C(n,j) R_{n−j,r−j}(z)
       =sum_{k=0}^r (z−1)^k sum_{j=0}^{r−k} C(n,j) C(n−j−l,k).

Indeed, composing the two triangular transforms has coefficient C(n,h) sum_{j=0}^h (-1)^j C(h,j)=0 for h>0 and 1 for h=0, so no additional hypothesis is involved. The formula was independently checked by enumerating the original explicit Füredi–Quinn order construction for every n≤10, 1≤t≤n, 0≤l≤t. All rank vectors matched exactly in integer arithmetic. This finite check is ancillary; the proof is unrestricted.

## Priority and chronology

The target was selected during a source survey, before a proof. Exact source was verified visually on the original 1984 p196, with 1994 Conj5.2 and 2013 Bousquet thesis reprises. Independent candidate arose by trying the top-cube origin family, lower-extremal Euler and summing constraints on fixed all-one faces; no exact earlier proof was in hand before this mechanism.

After deriving the complete mechanism, fresh exact main README at SHA 6df033007a79cf62d164e80ffc52df8385003543 (992621 characters) had zero matching Füredi–Quinn/rank-profile/Traces of finite sets. Native LTS98044 solved records, 41826034 bytes SHA c4579891dc12, exact zero. Native EVE full decompressed corpus 24698680 characters, source gzip hash 8a039be7142f clear; Euler 688262 chars, Luminary307097, Vibe6456061, TT catalog119211, Evidence12798780 and MathDiscoveries461096 each exact zero. Native IIS q=Quinn one unrelated and ProbXiv q=Quinn six unrelated, no relevant detail comments. Targeted external source searches and exact aiXiv/Zenodo/Hexagon/TrueTuring/Euler/IsItSolved searches yielded the primary and 2013 repeated open question only, adjacent shattering-extremal elimination results and Frankl–Pach disjoint representability/uniform trace questions distinct. No external exact priority located yet, no absolute novelty claim. Classical shattering/cubical Euler facts are ingredients credited, not alternate exact solutions. Direct native archives do not prove absence from all literature. The proof does not claim elimination, corner peeling, characterization of all extremal set systems, or the uniform trace problem.

Root independent audit pending. No Git.
Source-year clarification: the original scanned p195 footer prints volume 18 (1983), but journal's official issue catalogue https://combinatorialpress.com/ars/vol18/ explicitly dates volume XVIII August 1984 and article pp195–200 (1984), as does first author's bibliography. Cite 1984 (some references cite 1983). Use F. Quinn unless full forename independently confirmed. Original t=0 is vacuous/trivial F=empty, included by this observation. Modern Li–Ma–Rong survey arXiv2507.23375, published 2026, exact p14 Theorem36 repeats original total-cardinality theorem only; text find Quinn and rank did not reveal the rank-profile conjecture's solution. Anstee updated 2025 survey DS20v2 p5 Thm1.8 likewise repeats original total cardinality only. Anstee1985 general forbidden configuration bounds and 2022 Anstee–Nikov extending complete object have distinct abstracts; 1985 full proof not yet retrieved, so no claim of exhaustive source review.


## Independent mathematical and primary-source review, 27 December 2026
Independent OpenAI Dot subagent reviewed the proof in full, including both shattering split identities, sandwich inequalities and equality propagation, Euler gluing (nonempty lower-extremal slices have nonempty intersection), the complement top-cube construction and uniqueness, inherited maximum cube-origin families, Euler averaging over fixed-one faces and rank support, and finite binomial inversion. All steps pass. Original PDF retrieved as 1,343,050 bytes SHA-256 prefix aa3afadcee5a; independent OCR of pp195–197 confirms exact Conjecture 1 on p196, cardinality theorem, and existing partial cases. Author's 1994 manuscript retrieved as 285,260 bytes SHA a87b1b0e5112; Conjecture5.2 pp5–6 matches. Bousquet 2013 p74 exact repeat independently verified. Official journal issue https://combinatorialpress.com/ars/vol18/ and first author's publication page both date the paper 1984; PDF footer 1983 noted. Independent targeted modern searches found no direct exact resolution. Bollobás–Radcliffe 1995 author manuscript has no Quinn reference and is used only for shattering facts; Mészáros–Rónyai 2013 and Chalopin et al 2018 concern elimination/collapsibility, not this rank result. No human or Lean review. Root publication approval pending.