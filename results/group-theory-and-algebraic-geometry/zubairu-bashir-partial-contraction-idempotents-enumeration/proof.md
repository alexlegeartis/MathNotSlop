# Counting Idempotent Partial Contractions of a Finite Chain (2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Exact historical question and scope

M. M. Zubairu and Bashir Ali (author ordering as paper, also listed as Ali Bashir in some records), *On certain combinatorial problems of the semigroup of partial and full contractions of a finite chain*, Bayero Journal of Pure and Applied Sciences 11(1) (November 2018 Special Conference Edition), 377–380, DOI 10.4314/bajopas.v11i1.60s. Question (2), printed p379 PDF3: for S=CP_n, what is |E(S)|? The source first defines CP_n as all partial maps on [n] satisfying |α(x)−α(y)| ≤ |x−y| for all domain points, says E(S) denotes all idempotents, and asks the cardinality explicitly. This is the unrestricted partial contraction semigroup: no monotonicity, no injectivity, and the empty map included. The [2018 article](https://doi.org/10.4314/bajopas.v11i1.60s) is also available as the [author's copy, printed p. 379](https://www.researchgate.net/profile/Ali-Bashir-3/publication/331170648_On_certain_combinatorial_problems_of_the_semigroup_of_partial_and_full_contractions_of_a_finite_chain/links/5e19946f92851c8364c2f46f/On-certain-combinatorial-problems-of-the-semigroup-of-partial-and-full-contractions-of-a-finite-chain.pdf#page=3).

The same authors' *On the Idempotents of Semigroup of Partial Contractions of a Finite Chain*, OKU Journal of the Institute of Science and Technology 4(3) (2021), 233–241, DOI 10.47495/okufbed.799385, [publisher's article, p. 240](https://dergipark.org.tr/en/download/article-file/1307229#page=8), explicitly establishes Theorem 3 p235 (fixed set is convex in the domain), gives several restricted height/width counts, and p240/PDF8 explicitly leaves counts of height r between 3 and n−3 in CP_n and CT_n open. We give all height and width counts of CP_n at once; this is a refinement of 2018 Q2 and answers the partial-contraction half of the 2021 refinement, not a separate enumerative result in this note. The other 2018 questions and the full-contraction half of the 2021 question are outside this result.

## Theorem

Let e_{n,r,k} denote the number of idempotents of CP_n with image size r (height) and domain size k (width). Put


$$
E(x,u,v)=\sum_{n\ge0}\sum_{r,k=0}^n e_{n,r,k}x^nu^rv^k,
$$


with CP_0 containing only the empty map. For each r≥1 and a vector of positive integral gaps d=(d_1,\dots,d_{r-1}), define a normalized set of labels


$$
s_1=0,\qquad s_j=d_1+\cdots+d_{j-1}\ (2\le j\le r),\quad D=s_r,
$$


where the sole gap vector for r=1 is empty, with D=0. Define the r×r formal power series matrix


$$
G_d(x)_{ij}=\frac{x^{\max\{1,\,|s_i-s_j|\}}}{1-x},\qquad
H_{d,i}(x,v)=\frac{1}{1-x}\,e_i^{\,T}(I_r-vG_d(x))^{-1}\mathbf1 .
$$


Here e_i is the standard coordinate vector and $\mathbf1$ the all-ones vector in r dimensions. Since G_d(0)=0, every inverse is a well-defined matrix over $\mathbb Z[v][[x]]$. Then


$$
\boxed{E(x,u,v)=\frac{1}{1-x}+\sum_{r\ge1}(uv)^r
 \sum_{d_1,\dots,d_{r-1}\ge1}x^{D+1}
 H_{d,1}(x,v)H_{d,r}(x,v).}
\tag{1}
$$


Every coefficient involves finitely many gap vectors, because D≥r−1 and x^{D+1} is present. In particular $|E(CP_n)|=[x^n]E(x,1,1)$ explicitly answers the original question.

Equivalently, let h_{d,i}(m;v)=[x^m]H_{d,i}(x,v). These polynomials are computed by the finite recurrence


$$
h_{d,i}(0;v)=1,\qquad
h_{d,i}(m;v)=1+v\sum_{a=1}^m
   \sum_{\substack{1\le j\le r\\|s_i-s_j|\le a}}
       h_{d,j}(m-a;v)\quad(m\ge1).
\tag{2}
$$


For r≥1, the full width polynomial is


$$
\boxed{\sum_{k\ge r}e_{n,r,k}v^k =
v^r\sum_{\substack{d\in\mathbb Z_{>0}^{r-1}\\D\le n-1}}
 \sum_{\ell=0}^{n-1-D}
 h_{d,1}(\ell;v)h_{d,r}(n-1-D-\ell;v).}
\tag{3}
$$


For r=0 it is 1. This exact formula contains no enumeration over candidate maps: for each gap vector it uses convolution and dynamic computation on r states, with at most O(n²r²) scalar additions for (2) evaluated at v=1, and polynomial coefficient work for all widths. Across n, the number of possible gap vectors with D≤n−1 is at most 2^{n−1} (compositions of positive span D≥1 plus empty); this is a singly exponential times polynomial arithmetic procedure for all counts, rather than evaluating (n+1)^n partial maps one by one. Formula (1) is a rational transfer kernel per gap vector, not a generating function defined recursively by the unknown semigroup cardinalities. We make no claim of polynomial-time total enumeration or a simple elementary closed form in n.

## Proof

Write D_α for the domain of α. A partial self-map is idempotent precisely if its image is its fixed-point set S and hence is contained in D_α. Indeed, α²=α as partial maps, including equality of domains, gives α(x)∈D_α and α(α(x))=α(x) for all x∈D_α; the converse is immediate. If r=0 this forces the empty map. For r≥1, write S={a_1<...<a_r}. For any two endpoints a_i≤z≤a_j with z∈D_α,membership in the Lipschitz class implies


$$
\alpha(z)\le a_i+(z-a_i)=z,\qquad
\alpha(z)\ge a_j-(a_j-z)=z.
$$


Thus every domain point between a_1 and a_r is fixed; this is exactly the relative convexity in the domain proved in Zubairu–Ali 2021, Theorem 3, explicitly credited. All points of $[a_1,a_r]\setminus S$ are obligatorily omitted. Conversely a choice of image set S and tail assignments whose images belong to S fixes S pointwise and ensures idempotency as soon as the contraction inequalities hold.

Let $\ell=a_1-1,\ m=n-a_r$, and normalize S by subtracting a_1. This yields exactly the labels s_i above and D=a_r−a_1, with n=ℓ+(D+1)+m. Neither the absolute position of S nor any nonfixed internal domain point remains an independent choice. On the left of a_1 list the selected domain points in order of increasing distance from that anchor; on the right list selected points in increasing distance from a_r. Start at coordinate distance 0 from the anchor with image state i=1 or i=r respectively. Subsequent selected points occur at distances separated by positive integers a_1',...,a_q' and have image states j_1,...,j_q ∈[r]. Between two successive selected points with image labels s_i,s_j the contractive condition is precisely $a_b'\ge |s_i-s_j|$. Require $a_b'\ge1$ as successive domain points are distinct. These successive conditions are sufficient, not merely necessary: in the sorted domain, the difference between images across a string of consecutive domain points is bounded by the sum of corresponding distances by the triangle inequality, which is exactly the distance of the first and last domain points. Inside S all successive images equal the domain coordinates, so the conditions there hold automatically. The left tail and right tail attach at fixed extreme points and can be chosen independently; the same triangle inequality ensures cross-tail conditions and conditions against all other fixed points.

For an allowed tail step from state i to state j, length contributes x^{a_b'} and defining a new (nonfixed) domain point contributes v. Summing over all positive lengths satisfying the step condition gives


$$
v\sum_{a_b'\ge\max(1,|s_i-s_j|)}x^{a_b'}=vG_d(x)_{ij}.
$$


After the final chosen tail point, or immediately from the anchor if q=0, any nonnegative number b of omitted terminal positions is allowed, contributing $1/(1-x)$. A finite walk through image states is therefore weighted by (1/(1−x)) e_i^T(vG_d)^q \mathbf1. Summing q≥0, the formal geometric series gives exactly H_{d,i}. This representation is bijective: tail step lengths specify the actual selected positions, labels specify the map there, and b gives the omitted positions after the last choice. There is no multiplicity from the values of any auxiliary extension of the map to undefined sites.

The central span contributes x^{D+1} because every position from a_1 through a_r is part of the ground set regardless of whether defined, and (uv)^r because S is the fixed domain portion and simultaneously the complete image. The left and right terms contribute the remaining n, k; combining all d and tails gives the nonempty image part in (1). For each n≥0 exactly one empty map supplies the first summand. Formula (2) follows by removing the first step, allowing the case of no step (the polynomial 1 at each m for an entirely omitted tail), and summing admissible step lengths. Finally the coefficient of x^n u^r in (1) is (3). All idempotents are counted exactly once, and those counted are contractions and idempotent. This proves the claimed total cardinality and all width/height refinements.

## Checks and illustrative counts

For r=1, $H=(1-(1+v)x)^{-1}$; formula (3) gives $nv(1+v)^{n-1}$, recovering the elementary single-image count. For r=2 with sole gap d≥1, both rows of G have the same sum and


$$
H_1=H_2=(1-(1+v)x-vx^d)^{-1}.
$$


Consequently the height-two term in (1) is


$$
(uv)^2\sum_{d\ge1}\frac{x^{d+1}}{(1-(1+v)x-vx^d)^2},
$$


an explicit formula for all widths, not just near-total domains. For r=n≥1 only the identity occurs. The first totals indexed by n=0,1,\dots,12 are


$$
1,2,6,21,74,262,925,3287,11753,42349,153723,562143,2070335.
$$


Height totals at n=4 are (1,32,32,8,1) and n=6 are (1,192,466,202,53,10,1). These values follow from the coefficient recurrence above.


## Related work

The relative convexity of the fixed set and restricted height and width counts are prior work by [Zubairu and Ali (2021), Theorem 3 and p. 240](https://doi.org/10.47495/okufbed.799385). [Ojo, Al-Kharousi and Umar (2021), Lemmas 2.1–2.3](https://doi.org/10.4236/ojdm.2021.113007) investigate order-preserving partial contractions and their order-decreasing subsemigroup, and use the fixed endpoints to count idempotents there. [Umar and Zubairu (2021), Lemma 10](https://doi.org/10.12958/adm1816) characterize the fixed convex transversal for full contractions. [Akinwunmi and Makanjuola (2019)](https://doi.org/10.67897/njma.2019.non1bmd6) consider partial-contraction semigroup cardinalities and associated parameters, not the unrestricted idempotent count. The new result is the gap-dependent transfer formula for the unrestricted partial semigroup.

## AI Usage
OpenAI Dot developed the mathematical argument, searched the related literature and prepared this note.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the original question, the complete proof and the related work, confirming the count and coefficient recurrence.
