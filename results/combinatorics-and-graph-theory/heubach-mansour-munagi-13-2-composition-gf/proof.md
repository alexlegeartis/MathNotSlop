# Explicit generating function for 13–2-avoiding compositions (Heubach–Mansour–Munagi 2009)
Primary source: Silvia Heubach, Toufik Mansour, Augustine O. Munagi, Avoiding permutation patterns of type (2,1) in compositions, Online Journal of Analytic Combinatorics 4 (2009), p7 immediately before Lemma 4.5, https://www.calstatela.edu/sites/default/files/heubachetal.pdf#page=7 . Exact task is an explicit expression for AC_[d]^{13-2}(x,y), counting all compositions by sum and number of parts over [d], for every d; book 2009 repeats same. A composition avoids if no adjacent a<b is followed by later c with a<c<b. Source Lemma 4.5 gives a recurrence on allowed alphabets; not the explicit expression requested. Gaur September 2026 https://github.com/pragyaangaur/Compositions-Avoiding-13-2 computes OEIS A189077 up to n=70 by brute force, forbidden-mask DP and recursive GF series; README explicitly says no closed-form GF. Our formula uses neither the recursive state graph nor coefficient-by-coefficient enumeration. No absolute novelty claim is made.


> Finding an explicit expression for $AC_{[d]}^{13-2}(x,y)$ remains an open question.
>
> [Heubach, Mansour and Munagi (2009), p. 7](https://www.calstatela.edu/sites/default/files/heubachetal.pdf#page=7)

## Theorem

For arbitrary finite ordered positive-integer alphabet A, z_a=x^a y, define for each nonempty S subset A sorted s_1<...<s_m, M_S(i,j)=z_{s_j} if j<=i+1, 0 otherwise. For p outside S, let u_{p,S}(j)=z_{s_j} if there is no c in S with p<c<s_j, 0 otherwise; p=⊥ gives all z. For a∈S use e_a its standard indicator. Define
 B(p,S,a)=u_{p,S}(I-M_S)^{-1}e_a.
Then for every d (indeed every finite A)
 F_A(x,y)=1+ sum over ordered distinct lists (a_1,...,a_k) in A, k>=1, of product_{h=1}^k B(a_{h-1}, {a_h,...,a_k}, a_h), with a_0=⊥.
This is a finite rational expression, with individual matrices no larger than d×d. Inverse can be eliminated, not an implicit linear system: replace B by minus determinant of bordered matrix [[I-M_S,e_a],[u,0]] divided by det(I-M_S); inverse exists in formal series since every entry of M has zero constant term. More explicitly, subtract row i−1 (original row) from row i, i=m down to2. This changes neither determinant nor invertibility and gives tridiagonal matrix with diagonal (1-z_{s1},1,...,1), subdiagonal −1, superdiagonal −z_{s_{i+1}}. Its determinant is the path matching polynomial sum: for each disjoint edge set E in path on m vertices, factor (-1)^|E| product_{(i,i+1)∈E} z_{s_{i+1}} times product of diagonal entries for unmatched vertices. This yields explicit polynomial denominator, and numerator determinant of size m+1, no recursion. For infinite alphabet N, same sum over all finite ordered distinct lists is locally finite coefficient-wise: support sum ≤ n, all z positive x-degree; it defines both bivariate GF and specialization y=1. Wilf equivalence 31-2 is known from authors, no separate new result.

Proof. Partition any nonempty word at its last occurrences in chronological order: the sequence of distinct letters so removed is (a_1,...,a_k). The h-th nonempty block is in S_h={a_h,...,a_k} and ends with a_h. Every letter of S_h\{a_h} necessarily occurs later in subsequent blocks, and a_h occurs at terminal position; no earlier removed letter occurs in this block or later. For a rise s<t within block h, every potential middle letter strictly between s,t from S_h occurs after t, except possibly a_h if t is last; but then a_h=t is not intermediate. Thus the rise is compatible with avoidance iff s,t have no intermediate element of S_h. Descents and equalities always allowed. Across boundary p=a_{h-1} to the first letter t of this block, same criterion with S_h since all future letters come from S_h and each has a last occurrence at or after t (t itself cannot be intermediate). This proves necessity and sufficiency, independent of choices of different blocks. Conversely any such collection of blocks ending a_h has exactly the specified last-occurrence order; this is a unique decomposition, no overcount. Weight of a nonempty block is u_{p,S}(I+M+M²+...)e_a, exactly B, including single-letter block. Product then sum and empty word give the theorem. Row-difference and matching determinant identity by permutations of tridiagonal matrix (disjoint adjacent transpositions) fully explicit. Prefix u defined for arbitrary p outside S; valid at first p=⊥.

Supplementary computational check (not proof): evaluated independent block-walk sums and brute pattern tests for every alphabet subset of [6] size <=5 through sum12 (62 alphabets), full [12] agrees published 1,1,2,4,8,16,31,60,115,218,411,770,1434. ## Related Work

Gaur's later coefficient table is explicitly credited. Original asks explicit expression, does not require simple product or complexity bound; emphasize nonrecursive finite rational expression with small structured determinants rather than generic transfer matrix on exponential forbidden states. Limitations: factorial number of summands, no fast coefficient computation claim. Independent reviewer confirmed source, combinatorial decomposition, matrix entries, boundary effects, and determinant. Additional independent bivariate enumeration agreed for alphabets (1,2,3,4), (1,3,5), (2,3,6,9), (1,2,4,7,9) through sum 13. The exact book repetition is Research Direction 5.1(3), printed p177, referring to Lemma 5.25. Publisher DOI10.61091/ojac-403, issue4, Paper #3, pp1–9 (31 December 2009).

## AI Usage

OpenAI Dot located the original question and derived the last-occurrence block formula. 

## AI Reviewers

Independent OpenAI Dot mathematical and computational review passed; exact source and current Gaur repository scope checked. No human or Lean verification is claimed.
