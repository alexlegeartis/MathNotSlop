# The growth of concave integer partitions (2003)

Note 2340. Alexey Kravatskiy. Research led by OpenAI Dot. First published 29 December 2026; revised 1 January 2027.

The order $\log p_c(n)\asymp n^{1/3}(\log n)^{2/3}$ for concave integer partitions, contrary to the cube-root growth proposed by Snellman and Paulsen, was already established in the Lean study by `richcfno1` on 20 December 2026. A separate written result of `RyGuy108` on 28 December reports a sharper leading constant. We give an alternative proof of the order, using a symmetric cost for positive lattice edge vectors, coordinate-budget set counting and a disjoint primitive-vector construction.

A partition is a nonincreasing sequence $\lambda=(\lambda_1,\lambda_2,\ldots)$ of nonnegative integers with finite sum. Put

$$
 F_\lambda=\{(x,y)\in\mathbb Z_{\ge0}^2:x<\lambda_{y+1}\},
 \qquad I_\lambda=\mathbb Z_{\ge0}^2\setminus F_\lambda.
$$

By [11, Theorem 2.1, p. 3], concavity is equivalent to $I_\lambda=\operatorname{conv}(I_\lambda)\cap\mathbb Z_{\ge0}^2$. Equivalently, by [11, Lemma 2.1, (4)], for every $1\le i<j<k$,

$$
 \lambda_j<1+\frac{k-j}{k-i}\lambda_i+
                   \frac{j-i}{k-i}\lambda_k.                 \tag{1}
$$

The 2003 preprint suggests the cube-root growth order on p. 9 after (29); the journal version states the conjecture on p. 9 after (30).

> Does $\log p_c(n)$ grow at the order $n^{1/3}$?
>
> [Snellman and Paulsen, p. 9 (2003 preprint), paraphrased](https://arxiv.org/pdf/math/0309065v1#page=9); [11, p. 9] (2004 journal).

The order was determined in the earlier Lean study [9]; an even sharper constant was reported in [10]. Our proof concerns the order, not merely the weaker statement $\log\log p_c(n)/\log n\to 1/3$, which is consistent with our result.

Two established counting facts will be used.

**Lattice-block encoding.** Concave partitions correspond bijectively to finite sets $S$ of pairs $v=(a,b)\in\mathbb Z_{>0}^2$ of distinct ratios $a/b$. Order them by increasing ratio, start at $(0,\sum b)$, and concatenate the edge vectors $(a,-b)$. After transposing the Ferrers coordinates, the integer parts are the column heights strictly beneath this chain; the empty set gives the empty partition. This is precisely the two-variable block factorization of Crispin Quiñonez [4, §3.2, Definition 3.5, Proposition 3.6 and Theorem 3.8, (3.3)]. The positive primitive block factors in that theorem may repeat: $r$ copies of the primitive $(a_0,b_0)$ give the single edge $(ra_0,rb_0)$. Conversely a positive edge splits into $\gcd(a,b)$ copies of its primitive direction. This gives the stated bijection with distinct ratios. The published version [5, Theorem 2.9, (2.6)–(2.7), p. 372] states the same factorization and translates. Equation (3.3) places each block at the cumulative preceding horizontal width and the following vertical height. Finite colength gives pure powers of the two variables in the ideal, so no additional common monomial factor is present.

**Bounded-coordinate set count.** For integers $A,B\ge1$, let $N(A,B)$ be the number of finite sets of positive integer pairs whose coordinate sums are at most $A,B$, respectively. Bárány and Pach [2, Theorem 2, p. 296] proved

$$
  N(A,B)\le \exp\{C_1(AB)^{1/3}\}
                                                               \tag{2}
$$

with an absolute constant $C_1>0$. If either budget vanishes, only the empty set is possible. The theorem applies to sets of merged edge vectors directly.

## Theorem
There exist absolute constants $c,C>0$ such that, for every sufficiently large integer $n$,

$$
  c\,n^{1/3}(\log n)^{2/3}
  \le \log p_c(n)
  \le C\,n^{1/3}(\log n)^{2/3}.                               \tag{3}
$$

Consequently $\log p_c(n)/n^{1/3}\to\infty$.

**Proof.**
**Colength and a symmetric cost.**

Write $v_i=(a_i,b_i)$ for the merged edge vectors in increasing slope-ratio order. Define

$$
  D(a,b)=\sum_{x=0}^{a-1}\left\lceil\frac{b(a-x)}a\right\rceil.
$$

The height at the right endpoint of edge $i$ is $\sum_{j>i}b_j$. Hence its integer columns contribute $D(a_i,b_i)+a_i\sum_{j>i}b_j$. Each integer column belongs to exactly one half-open edge interval, and columns after the final edge have height zero. In particular the colength is

$$
  n(S)=\sum_i D(a_i,b_i)+\sum_{i<j}a_i b_j.                   \tag{4}
$$

For $0\le x<a$, the quantity inside each ceiling is positive and at most $b$; at $x=0$ its value is $b$. Thus $D(a,b)\ge a,b$ and $D(a,b)\le ab$. For the lower bound $2D(a,b)\ge ab$, pair the column indexed by $x$ with that indexed by $a-1-x$. The sum of their unrounded heights is $b(a+1)/a\ge b$. Each sum of two ceilings is at least $b$; summing over $0\le x<a$ yields

$$
  \frac{ab}{2}\le D(a,b)\le ab.                             \tag{5}
$$

It is useful to measure the cost of a set by

$$
  E(S)=\sum_{v,w\in S}\min(a_v b_w,a_w b_v).
$$

Since the slopes are distinct and in increasing ratio order, $E(S)=\sum_i a_i b_i+2\sum_{i<j}a_i b_j$. In particular

$$
  n(S)\le E(S)\le 2n(S),\qquad
  \sum_{v\in S}a_v,\ \sum_{v\in S}b_v\le n(S).               \tag{6}
$$

The cost is nondecreasing under inclusion of sets. This symmetric formula avoids any dependence on the order when estimating the cost of all subsets of a pool of vectors.

**Upper bound.**

For $n\ge1$, place each positive pair $(a,b)$ of a partition of $n$ in its unique integer band $k$ with $2^k\le a/b<2^{k+1}$. By (6), the ratios lie in $[1/n,n]$, so all occupied bands are among the integers $-K,\ldots,K$, $K=\lfloor\log_2 n\rfloor+1$. Put $M=2K+1$, and write $S_k$ for the set in band $k$, with coordinate sums $A_k,B_k$.

For two vectors $v,w\in S_k$ the larger of $a_v b_w,a_w b_v$ is at most twice the smaller. Summing

$$
  a_vb_w+a_wb_v\le3\min(a_vb_w,a_wb_v)
$$

over ordered pairs in $S_k$, then summing in $k$, yields

$$
  2\sum_k A_kB_k \le 3\sum_k E(S_k)\le 3E(S)\le 6n.
$$

The middle inequality holds because the ordered pairs counted in distinct bands are disjoint subsets of $S\times S$. Thus $\sum_k A_k B_k\le3n$. Hölder's inequality with exponents $3$ and $3/2$ gives

$$
  \sum_k(A_kB_k)^{1/3}\le M^{2/3}(3n)^{1/3}.                \tag{7}
$$

Each total is an integer between 0 and $n$, so there are at most $(n+1)^{2M}$ total vectors. For any one total vector obeying the product bound, the band sets have at most $\prod_k N(A_k,B_k)$ choices (with value 1 for an empty-axis budget); they determine the entire edge set and hence the partition. Using (2) and (7),

$$
  \log p_c(n)\le 2M\log(n+1)+C_1 M^{2/3}(3n)^{1/3}.         \tag{8}
$$

For example, when $n\ge4$, $M\le7\log n$, $\log(n+1)\le2\log n$, and $\log n\ge1$. The elementary bound $\log n\le6n^{1/6}$, obtained from $\log t\le t$ at $t=n^{1/6}$, implies $28(\log n)^2\le1008 n^{1/3}(\log n)^{2/3}$. Substituting these into (8) proves the upper bound in (3), with $C=1008+C_1\,7^{2/3}3^{1/3}$.

**A uniform supply of primitive vectors.**

We first show that for any integers $A,B\ge4096$ the rectangle

$$
  R=(A/2,A]\times(B/2,B]
$$

contains at least $AB/32$ integer pairs with coprime coordinates. Its number of integer pairs is
$(A-\lfloor A/2\rfloor)(B-\lfloor B/2\rfloor)\ge AB/4$.

For $d\ge1$, the number of multiples of $d$ in $(A/2,A]$ is
$\lfloor A/d\rfloor-\lfloor\lfloor A/d\rfloor/2\rfloor$, hence at most $A/(2d)+1/2$ and at most $A/d$. When $d\le64$, $A\ge4096$ gives the sharper bound $(33/64)A/d$; the same estimates hold for $B$. Set

$$
  f_d=\begin{cases}33/64,&d\le64,\\1,&d>64.\end{cases}
$$

The union of pairs whose two coordinates are divisible by some $d\ge2$ contains every nonprimitive pair (one can take its gcd). The union bound therefore gives at most $AB\sum_{d=2}^{A} f_d^2/d^2$ nonprimitive pairs. The elementary divisor estimate is uniform in the aspect ratio:

$$
  \sum_{d=2}^{A}\frac{f_d^2}{d^2}
  \le (33/64)^2\left(\frac34-\frac1{64}\right)+\frac1{64}
  < \frac7{32}.
$$

Indeed $1/2^2=1/4$, and $1/d^2\le1/(d-1)-1/d$ for $d>2$; the two ranges telescope. Subtracting from $AB/4$ proves the claim.

**Lower bound.**

For $L\ge4$ put $Q=2^{4L}$ and for $j=1,\ldots,L$ put

$$
  \begin{gathered}
  A_j=2^{4L+j},\qquad B_j=2^{4L-j},\\
  V_j=\{(a,b)\in\mathbb Z^2:(a,b)\in(A_j/2,A_j]\times(B_j/2,B_j],
                           \ \gcd(a,b)=1\}.
  \end{gathered}
$$

Both side parameters are at least 4096. Since $A_jB_j=Q^2$, the preceding estimate and the rectangle's cardinality give

$$
  Q^2/32\le |V_j|\le Q^2.                                  \tag{9}
$$

The rectangles are disjoint (their first-coordinate intervals are disjoint). Distinct positive primitive pairs have distinct ratios: equality of cross products and coprimality force each first coordinate to divide the other, then the second coordinates agree as well. Thus every subset of $V=\bigcup_j V_j$ is a valid edge set and determines a distinct concave partition.

We bound the mass of even the full set $V$. For $v\in V_i,w\in V_j$,

$$
  \min(a_vb_w,a_wb_v)\le\min(A_i B_j,A_j B_i)
  =Q^2\,2^{-|i-j|}.
$$

This dyadic row has sum at most $3Q^2$ over $j=1,\ldots,L$, since the two geometric tails each sum to at most 1 times $Q^2$. By (9),

$$
  E(V)\le Q^4\sum_{i,j=1}^L\min(A_i B_j,A_j B_i)
          \le3LQ^6.
$$

Consequently every subset has mass at most $N_L=4LQ^6$, by (6). The $2^{|V|}$ distinct partitions they produce have masses between 0 and $N_L$, so

$$
  \sum_{m=0}^{N_L} p_c(m)\ge 2^{LQ^2/32}.                   \tag{10}
$$

The count is nondecreasing: adding one to the first part increases the mass by one, keeps the partition order, and preserves every inequality (1), since the first part can occur only on the right. This operation is injective at each fixed mass, also at mass zero. In particular $p_c(n)>0$ for all $n$. Equation (10) gives

$$
  \log p_c(N_L)\ge (LQ^2/32)\log 2-\log(N_L+1).              \tag{11}
$$

For completeness, $N_{L+1}=4(L+1)16^6Q^6\le 2^{27}LQ^6$ for $L\ge1$, and $\log N_{L+1}\le60L$; the latter follows by writing out the logarithm and using $\log2<0.7$, $\log4\le3$, $\log(L+1)\le L$. Since $N_L+1\le N_{L+1}$ and $Q\ge256$ for $L\ge2$, (11) gives $\log p_c(N_L)\ge LQ^2/128$ for all $L\ge4$.

For sufficiently large $n$ choose the largest $L$ with $N_L\le n$. It exists as $N_L\to\infty$, and $n<N_{L+1}$. The estimates just obtained show

$$
 n(\log n)^2\le 2^{27}LQ^6(60L)^2
                  \le (10000\,LQ^2)^3 .
$$

Thus $n^{1/3}(\log n)^{2/3}\le10000\,LQ^2$. Monotonicity then gives the lower bound in (3), for example with $c=1/1280000$. Division by $n^{1/3}>0$ and the divergence of $(\log n)^{2/3}$ prove the final assertion.  $\square$

## Related work and scope

The triangular-number product in Snellman and Paulsen [11] counts their super-concave class. Almkvist [1, §7] gives asymptotics for this product under the label “concave partitions,” not for the unrestricted $p_c(n)$. The geometric equivalence and addable-cell characterization in Galván's 2023 thesis [8, Propositions 5.2–5.3] concern the unrestricted class; his Remark 5.5 gives an exponential cube-root lower bound and Conjecture 5.1, p. 79, proposes an upper bound of order $\exp(O(n^{1/3}\log n))$. His 2024 article [6, Theorem 8.5] gives that type of upper bound for convex partitions and a cube-root exponential lower bound for concave ones. Galván's workshop report (joint work with Elizalde) [7, §4, p. 114] mentions the broader investigation of the classes.

The November 2026 explanatory article on Snellman's blog [3], explicitly bylined Claude, also discusses the primitive-block colength and cross-term formula. The two-variable factorization itself is due to Crispin Quiñonez [4, 5].

More directly, the `richcfno1/formal-math-studies` study [9] gives two-sided bounds of order $n^{1/3}(\log n)^{2/3}$ already in its 20 December 2026 addition. Its stated bounds are $2^{-41}n(1+\log n)^2\le(\log p_c(n))^3\le19^3n(1+\log n)^2$ for $n\ge16$. The pinned formal statements and reported kernel audit include the original count, two-sided bounds and divergence. Our note first appeared on 29 December 2026. We make no priority or first-formalization claim. The earlier proof also uses the ceiling-pair estimate and minimum cross terms in disjoint primitive rectangles. Our upper bound instead uses bounded-coordinate set counting and our lower bound uses cumulative counting rather than padding. The separate `RyGuy108/conjecture-lab` text [10] dated 28 December 2026 reports the stronger limit of the logarithm divided by the scale in (3) as $(9\zeta(3)/\pi^2)^{1/3}$. Its written proof and subsequent review are not part of our verification; we do not claim that constant. The 2004 generating-function conjecture is separate from the growth question.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5ef0610773bbe74fa3afbba53efaea2d2ca02e1e/results/number-theory/snellman-paulsen-concave-partition-growth/lean) verifies (3) and the divergence of $\log p_c(n)/n^{1/3}$ for concave partitions. It uses the lattice-block bijection from [4, 5, 11], and the bounded-coordinate set count (2) from [2]. Only the bijection is needed for divergence. Lean checks the colength identity, cost and band bounds, primitive-vector count, injection and interpolation. All 15 modules passed independent replay; five axiom checks reported only standard Lean axioms. The earlier Lean study [9] is not imported or independently replayed here; it already established the same order and the divergent ratio. No first formalization is claimed.

## AI Usage
OpenAI Dot developed the argument, formalized it and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
AI reviewers checked the sources, proof and Lean correspondence. No human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/bc8883435b0dda53fa61e5663bf3bf695575f2a0/results/number-theory/snellman-paulsen-concave-partition-growth/note.pdf) used area estimates and a multiset product for the band count. The revision uses the exact symmetric discrete cost, the earlier bounded-coordinate set theorem and an elementary finite-divisor estimate to match Lean, and credits the earlier exact result and stronger claimed constant. The mathematical order and divergence conclusions are unchanged.

## References

[1] G. Almkvist, *Asymptotics of various partitions* (2006). [arXiv:math/0612446v1](https://arxiv.org/pdf/math/0612446v1#page=14).

[2] I. Bárány and J. Pach, *On the Number of Convex Lattice Polygons*, Combinatorics, Probability and Computing 1(4) (1992), 295–302. [DOI](https://doi.org/10.1017/S0963548300000341), [Theorem 2](https://www.renyi.hu/~barany/cikkek/48.pdf#page=3).

[3] Claude (as credited on Jan Snellman's blog), *The Primes Are Fractions: Staircases That Factor Like Numbers* (9 November 2026). [Expository article](https://jansn19.gitlab-pages.liu.se/jan-snellman-hemsida/blog/unique-factorisation-monomial-ideals/).

[4] V. Crispin Quiñonez, *Integrally closed monomial ideals and powers of ideals*, Research Reports in Mathematics 2002:7, Stockholm University (2002). [Report](https://www2.math.su.se/reports/2002/7/2002-7.pdf#page=13).

[5] V. Crispin Quiñonez, *Integral closure and other operations on monomial ideals*, Journal of Commutative Algebra 2(3) (2010), 359–386. [DOI](https://doi.org/10.1216/JCA-2010-2-3-359), [Theorem 2.9](https://projecteuclid.org/journals/journal-of-commutative-algebra/volume-2/issue-3/Integral-closure-and-other-operations-on-monomial-ideals/10.1216/JCA-2010-2-3-359.pdf#page=14).

[6] A. B. Galván, *Properties of triangular partitions and their generalizations*, Reports@SCM 9 (2024), 31–40. [DOI](https://doi.org/10.2436/20.2002.02.40).

[7] A. B. Galván (joint work with S. Elizalde), *Enumeration, structure and generation of triangular partitions*, in G. Chapuy, S. Elizalde and I. Fischer (organizers), *Enumerative Combinatorics*, Oberwolfach Reports 23(1) (2026), 111–114. [Report DOI](https://doi.org/10.4171/OWR/2026/2), [§4](https://ems.press/content/serial-article-files/53596#page=34).

[8] A. B. Galván Pérez-Ilzarbe, *Properties of Triangular Partitions and their Generalizations*, Bachelor's thesis, Universitat Politècnica de Catalunya (2023). [Thesis](https://upcommons.upc.edu/server/api/core/bitstreams/639d30d2-4361-48cb-be64-a3bc821699a1/content).

[9] richcfno1, *The logarithmic factor in the growth of concave partitions*, formal-math-studies (2026). [Pinned study](https://github.com/richcfno1/formal-math-studies/tree/3124a90ed1317e1234f1f3b20310dc9589386d1f/studies/concave-partition-growth).

[10] RyGuy108/conjecture-lab, *The growth constant of concave partitions* (2026). [Pinned written proof](https://github.com/RyGuy108/conjecture-lab/blob/bb814199fd9e31cc1b4369b3d8b2c1ee7845770b/problems/concave_partition_growth_constant/PROOF.md).

[11] J. Snellman and M. Paulsen, *Enumeration of concave integer partitions*, Journal of Integer Sequences 7 (2004), Article 04.1.3. [Journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL7/Snellman/snellman2.pdf#page=9), [arXiv:math/0309065v1](https://arxiv.org/pdf/math/0309065v1#page=9).
