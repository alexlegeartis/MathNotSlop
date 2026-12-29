# Sharp upper densities for forbidden accumulation ratios (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

We determine the sharp upper asymptotic density of infinite sets of positive integers whose ratio sets have no accumulation point in a prescribed open subset of (0,1). The extremum equals the largest measure of a compact set avoiding the forbidden ratios, is attained, and is the decreasing limit of explicit finite graph independence bounds. A shape-dependent improvement of the earlier measure bound has an exact equality criterion.

## The question

In [Strauch (2013), §1.15(V), printed p.150](https://www.sav.sk/journals/uploads/0123133210Strauc.pdf#page=42), the author asks for an improvement of the upper-density bound $1-|X|$ when the open forbidden set $X\subset(0,1)$ contains no accumulation point of the ratio set of an infinite set of positive integers. The bound is already proved by [Strauch and Tóth (1998), Theorem 6, (17)](https://matwbn.icm.edu.pl/ksiazki/aa/aa87/aa8714.pdf#page=10). The sharp single interval bound $(1-b)/(1-ab)$ is credited in the 2013 source to Konyagin (1999) and Grekos (2006). We address arbitrary open sets.

## The result

Write R(A)={a/b:a,b∈A} for A⊂N infinite; R(A)' is its set of accumulation points in R. Let D(X)=sup{overline d(A): A⊂N infinite, R(A)'∩X=∅}. Lebesgue measure is denoted by |·|. Define the family of compact subsets K of [0,1] such that

    for every 0<x<y in K, x/y ∉ X.                         (1)

Then the exact sharp upper-density function is

    D(X) = max_K |K|.                                      (2)

The maximum on the right exists and the supremum on the left is attained. For a finite-dimensional decreasing evaluation of (2), partition [0,1] into the 2^j closed dyadic cells I_{j,i}; boundaries overlap only on a null set. Define G_j a finite graph on these cells: connect distinct cells I,J when every pair x∈I,y∈J has x>0,y>0 and min(x,y)/max(x,y)∈X. With α(G_j) the maximum cardinality of an independent vertex set,

    D(X) = inf_{j≥0} 2^{−j} α(G_j)                        (3)

and the finite bounds decrease monotonically. The edge predicate is explicit; for finite unions of open intervals it reduces to containment of a closed interval of ratios in X. For arbitrary open X no claim of decidability from an unspecified description of X is made.

There is also a direct improvement of the stated bound with a complete equality criterion. Put Y=[0,1]\X, M=|Y|, and

    C(X) = ∫_Y∫_Y 1_{0<min(x,y)<max(x,y), min(x,y)/max(x,y)∈X} dx dy.

Then

    D(X) ≤ sqrt(M²−C(X)) ≤ M=1−|X|,                      (4)

and D(X)=M if and only if C(X)=0. Thus the original inequality is strictly improvable for exactly those forbidden sets for which C(X)>0. It is not possible to improve the bound strictly for every X, nor to improve it as a function of |X| alone: for every 0≤β≤1, X=(0,β) has D(X)=1−β. For example, for X=(1/3,2/3), C(X)>0 because pairs within (0,1/3) with ratio in X form a positive-area set. The known sharp single-interval formula is a prior result and may be stronger than (4); (2)–(3) give exact value for arbitrary X, not a claim that (4) improves every known bound.

## Proof of (2): upper inequality

Let d=overline d(A). Choose integers N_k→∞ along which |A∩[1,N_k]|/N_k→d. Define finite measures μ_k=N_k^{-1} ∑_{a∈A, a≤N_k} δ_{a/N_k} on [0,1]. By compactness for finite positive measures of mass≤1 on a compact metric space, pass to a weakly convergent subsequence with limit μ. For each continuous nonnegative test function f,
∫f dμ_k ≤ N_k^{-1}∑_{a=1}^{N_k} f(a/N_k)→∫_0^1 f(x)dx.
Thus 0≤μ≤Lebesgue measure and μ([0,1])=d. Let K be the closed support of μ (if μ=0, take K={1}); then |K|≥d.

If 0<x<y belong to K and x/y∈X, openness of X gives disjoint relative open neighborhoods U,V of x,y (bounded away from zero) whose quotient values u/v lie in a compact interval J⊂X. The positive support masses μ(U),μ(V) imply, by weak convergence and the open-set lower limit inequality, that for all large k both U and V contain a positive multiple of N_k of the scaled points. Choose one denominator b/N_k in V; all numerators a/N_k∈U give distinct quotients a/b∈J. Their number tends to infinity, so R(A) has infinitely many distinct elements in the compact set J, which therefore contains an accumulation point. Contradiction. Thus K satisfies (1), proving D(X)≤sup_K |K|.

## Existence of optimizer

Nonempty compact subsets of [0,1] form a compact metric space in Hausdorff distance. The admissibility condition (1) is closed: if K_j→K and 0<x<y in K violate (1), approximating x,y by points from K_j produces a forbidden quotient for sufficiently large j, by continuity and openness. Lebesgue measure is upper semicontinuous in Hausdorff distance: for any ε>0 all sufficiently large K_j lie in the closed ε-neighborhood of K; as ε↓0 its measures decrease to |K|. Hence the supremum is achieved, writing K_* an optimizer. The family contains {1}. If |K_*|>0, its maximum m>0; scaling K_* by 1/m preserves (1) and yields measure |K_*|/m; optimality forces m=1. For zero optimum choose {1}. Therefore an optimizer can always be chosen with 1∈K_*.

## Proof of (2): lower inequality and attainment

Fix an optimizer K⊂[0,1]. If |K|=0, the infinitely sparse set A={2^{2^j}:j≥1} has ratio accumulation set {0} on [0,1] (all ratios of distinct elements tend to 0 as the larger index tends to infinity), and density zero. Suppose |K|>0. Choose δ_j↓0 with K∩[δ_j,1] nonempty, say δ_j=1/(j+1) after discarding finitely many indices. Inductively choose integers N_j→∞ so large that N_j δ_j>N_{j−1} and N_{j−1}/(N_j δ_j)→0, 1/(N_j δ_j²)→0. For example require both latter ratios ≤1/j and N_j≥j N_{j−1}/δ_j. Let E_j be all integers m∈[1,N_j] such that m=ceil(N_j x) for some x∈K∩[δ_j,1]. Then distinct blocks E_j are disjoint, and the union of their mesh cells covers K∩[δ_j,1] (boundary null), giving |E_j|/N_j ≥ |K∩[δ_j,1]|. Define A=∪_j E_j. Its upper density is at least lim_j |K∩[δ_j,1]|=|K|.

Show that R(A)'∩X=∅. Fix a compact interval J⊂X. If numerator and denominator lie in different blocks and the larger block index tends to infinity, the smaller/larger ratio is ≤N_{j−1}/(N_j δ_j)→0, hence eventually avoids J. For ratios from one block E_j with j→∞, choose corresponding x,y∈K∩[δ_j,1] (rounding errors ≤1/N_j in scaled coordinates), ordering them with x≤y. The ratio of scaled integers differs from x/y by at most 2/(N_j δ_j²)→0. The number x/y is outside X by (1), or equals 1 when x=y. Since J has positive distance from the closed complement of X in R, all sufficiently large such ratios avoid J. Ratios formed only from finitely many blocks comprise a finite set. Every r∈X lies in the interior of a compact interval J⊂X; there are thus only finitely many distinct ratios in J, and r cannot be an accumulation point. The upper inequality now forces overline d(A)=|K|. This proves attainment and (2).

## Proof of (3)

Any admissible compact set K intersects a collection of dyadic cells forming an independent set in G_j: if two occupied cells were adjacent, any two of their points in K would violate (1). Thus |K|≤2^{−j}α(G_j). Conversely choose an independent family of maximum size and let K_j be its union of closed cells. Its measure is a_j=2^{−j}α(G_j). A fine-scale independent family occupies an independent family of parent cells, because if two parent cells are joined, every pair of their distinct child cells is joined; each parent contains only two child cells. Hence a_{j+1}≤a_j. Extract a Hausdorff convergent subsequence K_j→K, with |K|≥lim_j a_j by upper semicontinuity. If 0<x<y in K violate (1), choose approximating points x_j,y_j in K_j, each lying in some selected cell. For sufficiently large j their selected cells are distinct, bounded away from zero, and every ratio of points from those cells lies in X, by shrinking cell diameters and openness. This would give an edge of G_j, contradicting independence. Thus K admissible, so D(X)≥|K|≥lim_j a_j, completing (3).

## Proof of (4), equality, and sharpness by measure alone

Take an optimizer K with 1∈K. Then K⊂Y because each 0<x<1 in K is paired with 1 in (1). The measurable set of forbidden ordered pairs Q in Y×Y defining C(X) is disjoint from K×K. Therefore C(X)≤M²−|K|². If C(X)>0, inequality (4) is strict.

If C(X)=0 and M>0, take S to be the closed support of the measure 1_Y dx. Since Y is closed, S⊂Y, and |S|=M (the measure of Y outside its support is zero). If 0<x<y in S have x/y∈X, suitable disjoint relative neighborhoods U,V of x,y have all ratios in X, and by the support property their intersections with Y both have positive measure. This forces C(X)>0, contradiction. Hence S is admissible and D(X)≥|S|=M. If M=0 then (4) directly gives D(X)=0. Thus the equality criterion is exact.

For every β∈[0,1], choose X=(0,β), whose measure is β. The compact interval K=[β,1] is admissible since for 0<x<y in it, x/y≥β. Thus D(X)≥1−β, and the old bound supplies equality. At β=1 the optimizer {1} has zero measure; at β=0 all [0,1] is allowed. No stricter universal function of |X| is possible.


The [revised Strauch–Porubský Sampler (2018), §3.21.1](https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf#page=566) records the earlier bound. The contribution here is the general shape extremum and its attainment, finite graph characterization and exact equality condition, not the known single-gap formula.

## AI Usage
Research and first drafting were led by OpenAI Dot.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the proof, source and scoped priority.
