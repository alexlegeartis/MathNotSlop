# Extremal lower-ideal Möbius numbers and the r-cubical cutoff (1992–1995)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

## Abstract

We answer Margaret A. Readdy's 1992 rank-prefix maximization question for Eulerian posets with biregular adjacent ranks, without assuming unimodality. In the $r$-cubical lattice we prove the two lower-ideal assertions posed by Richard Ehrenborg and Readdy (1995): the unique maximizing nonempty rank prefix has cutoff $\lceil (r-1)n/(2r-1)\rceil$, and it maximizes the absolute Möbius number over all nonempty proper lower ideals. The only other maximizing ideal is the bottom-only ideal when $(r,n)=(2,1)$. In contrast, the general Eulerian biregular class may have non-prefix maximizers.

## Rank profiles

Let $P$ be a bounded finite graded poset with bottom $\hat0$, top $\hat1$, ranks $P_i$ for $0\le i\le R$, and $R\ge1$. For a nonempty proper lower ideal $I$, write $\mu(I)$ for the Möbius number after adjoining a new greatest point to the induced poset on $I$. Thus $I$ contains $\hat0$ but not $\hat1$. The rank prefix $I_k=\bigcup_{i=0}^kP_i$ corresponds to the selected ranks $[1,k]$ in the source convention, with endpoints adjoined; $k=0$ denotes the bottom-only ideal, or empty selection of internal ranks. Thus every lower ideal of internal ranks is represented, including the empty and full internal selections; the auxiliary top is not a selectable rank. For Boolean algebras, lower-ideal maximization was already known; see Sagan, Yeh and Ziegler [7, Theorem 1.2 and Section 2], who also cite earlier results of Eckhoff and Scheid. Readdy extended the problem to the octahedron face lattice, and in 1992 asked the following general question.

> For Eulerian posets with biregular adjacent ranks and unimodal rank sizes, does an extremal lower ideal maximizing the absolute Möbius number correspond to a rank-selected lower ideal?
>
> Readdy, [Section 4, p. 121 (1992)](https://fpsac-archive.github.io/FPSAC92/POSTERS/Readdy_proc.pdf#page=13), paraphrased [5].

A rank-profile argument based on the classical normalized matching principle answers the existence question. The weighted domination formulation goes back to Graham and Harper [4, p. 1017]; see also West, Harper and Daykin [8, Section 2, p. 303]. We use explicit edge couplings to reduce the Möbius optimization to one dimension.

**Theorem 1**. *Suppose $\mu_P(\hat0,x)=(-1)^iw(x)$ at rank $i$, where $w(x)\ge0$ and $W_i=\sum_{x\in P_i}w(x)>0$. For every $0\le i<R$, suppose there is a joint probability distribution on $P_i\times P_{i+1}$, supported on cover edges, with marginals $w(x)/W_i$ and $w(y)/W_{i+1}$. Define $S_k=\sum_{i=0}^k(-1)^iW_i$ and $M=\max_{0\le k<R}|S_k|$. Then $\max_I|\mu(I)|=M$, and a prefix attains it. In particular this holds for the Eulerian biregular class of Readdy without unimodality.*

*Proof.* The covering-edge distributions allow an ideal to be described by a decreasing profile. In fact set

$$
\alpha_i=\frac{\sum_{x\in I\cap P_i}w(x)}{W_i}.
$$

For any coupled edge $(x,y)$, membership of $y$ in $I$ implies membership of $x$. Taking probabilities of the two membership events gives $\alpha_i\ge\alpha_{i+1}$. Since the ideal contains the bottom and omits the top, $\alpha_0=1$ and $\alpha_R=0$. Consequently $\gamma_k=\alpha_k-\alpha_{k+1}$ is nonnegative and $\sum_{k=0}^{R-1}\gamma_k=1$.

Every lower interval terminating in an element of $I$ is unchanged by passing to $I$. By induction in the Möbius recursion, its Möbius value from $\hat0$ is therefore unchanged; the value at the new greatest point is minus the sum of those values. Finite summation by parts now yields

$$
\mu(I)=-\sum_{i=0}^{R-1}(-1)^iW_i\alpha_i
       =-\sum_{k=0}^{R-1}\gamma_kS_k.
$$

The last sum is a convex combination up to sign, so $|\mu(I)|\le M$. For $I_k$, the profile is 1 up to $k$ and 0 afterwards; hence $\mu(I_k)=-S_k$, and a prefix maximizing $|S_k|$ gives equality.

For an Eulerian poset take $w=1$. If the cover graph between ranks $i$ and $i+1$ is biregular with degrees $d_i,e_{i+1}>0$ on its two sides, then the total number of edges is both $d_i|P_i|$ and $e_{i+1}|P_{i+1}|$. The uniform probability on these edges has uniform marginal on each side, exactly as required. Thus Readdy's existence question has an affirmative answer, with no restriction on the change of rank sizes.

The proof also determines equality. In the notation above $|\mu(I)|=M$ if and only if all indices $k$ with $\gamma_k>0$ have $S_k=\sigma M$ for one sign $\sigma\in\{1,-1\}$. Indeed, for the sign of the extremizing convex combination the nonnegative sum $\sum_k\gamma_k(M-\sigma S_k)$ is zero, forcing each summand to be zero. The converse follows by summing the weights. If the individual weights are positive and, for each sign, at most one prefix has signed value $\sigma M$, equality forces a single nonzero $\gamma_k=1$. Thus the profile is a step function and, by positive weights, all ranks through $k$ lie wholly in $I$ and all higher ranks are disjoint from it. This observation will prove uniqueness in the $r$-cubical case, even if two opposite-sign prefixes tie. ∎

**Corollary 1**. *Even in the class of Eulerian posets with biregular adjacent ranks and unimodal rank sizes, not every maximizing lower ideal need be a rank prefix.*

*Proof.* Use the poset $P_5$ of Ehrenborg and Readdy [2, Section 4, Figure 1, preprint pp. 4--5]. It is obtained from two rank-five butterfly posets, each with two elements at each rank 1 to 4, by identifying their bottom and top. The poset and its Eulerian property are already established there; we give the explicit maximizing ideal. Apart from comparability with these endpoints, elements in different copies are incomparable, and elements at different ranks within a copy are comparable in rank order. Covers are precisely between consecutive comparable ranks. Each nontrivial proper interval of length $d$ belongs to one copy and contains two elements at each interior rank; its signed rank count is $1+2\sum_{i=1}^{d-1}(-1)^i+(-1)^d=0$. The full interval has rank numbers $1,4,4,4,4,1$, with alternating sum zero. These identities and induction in the interval Möbius recursion prove that the poset is Eulerian. Its rank sizes are unimodal and its adjacent graphs are biregular: the upward degrees at ranks 0 through 4 are $4,2,2,2,1$ and the downward degrees at ranks 1 through 5 are $1,2,2,2,4$. The proper-prefix sums are $1,-3,1,-3,1$. The ideal of the bottom, all four rank-one elements, and the two rank-two and two rank-three elements from just one copy has signed sum $1-4+2-2=-3$, hence $\mu(I)=3$. By Theorem 1, this is a maximum, but the ideal omits the other copy's rank-two elements. It is not a rank prefix. This answers both possible readings of the 1992 question. ∎

## The $r$-cubical lattice

Let $C_n^r$ be the product of $n$ copies of the poset $M_r$, consisting of $r$ incomparable colors below a greatest symbol, with a least point adjoined to the product. Ehrenborg and Readdy [3, Section 6, p. 180] had narrowed an optimal nonempty lower-prefix cutoff to the floor or ceiling of $(r-1)(n+1)/(2r-1)$ in Theorem 6.1. In the remark following Theorem 6.2 they asked for the following refinement.

> Does the unique maximum among nonempty lower prefixes occur at $k=\lceil(r-1)n/(2r-1)\rceil$, and does this configuration maximize the absolute Möbius number among arbitrary lower order ideals of the $r$-cubical lattice?
>
> Ehrenborg and Readdy, [p. 180, remark after Theorem 6.2 (1995)](https://fpsac-archive.github.io/FPSAC95/ARTICLES/17.EHRENBORG.pdf#page=8), paraphrased [3].

For $r=2$ the same remark credits Readdy's earlier result [6, Lemma 2.2.1 and Theorem 2.0.1] (by passage from the octahedron to the cubical lattice); we include this known case for completeness. To see the connection to the cube, complement a proper lower ideal of the octahedron face lattice and reverse the order. The Eulerian signed sum over the full lattice is zero, so the two complementary signed sums have equal absolute value; rank reversal only changes a common sign. The octahedron cutoff $\lfloor2n/3\rfloor$ corresponds to the cubical cutoff $n-\lfloor2n/3\rfloor=\lceil n/3\rceil$. The 1996 journal version [1] instead studies arbitrary rank selections, including their alternating-rank optimum, and does not contain this lower-ideal remark.

**Theorem 2**. *Let $r\ge2$ and $n\ge1$ be integers. For $1\le k\le n$, the unique maximizing lower prefix of $C_n^r$ is

$$
k_*=\left\lceil\frac{(r-1)n}{2r-1}\right\rceil.
$$

The prefix $I_{k_*}$ maximizes $|\mu(I)|$ over all nonempty proper lower ideals, and is the only such maximizer except when $(r,n)=(2,1)$, in which case $I_0$ ties with $I_1$.*

*Proof.* Write a product element as a string of length $n$ over the colors and a star representing the greatest symbol. Its rank is one more than its number of stars, so a string with $j$ stars belongs to rank $j+1$. This is indeed the rank function: above the bottom an adjacent step turns exactly one color into a star, while a cover of the bottom has no stars. Any comparable pair of strings that differs at more than one coordinate has an intermediate string; a string with a star also has a smaller, nonbottom string obtained by replacing that star by a color.

Put $q=r-1$. We first compute the weighted rank numbers needed in Theorem 1. Assign value 1 to the adjoined bottom and assign the candidate value $-\prod_{i=1}^n v(x_i)$ to a string $x$, where $v(c)=1$ for a color and $v(*)=-q$. In the sum of these candidate values over the elements weakly below $x$, the contribution of the strings factorizes. In a coordinate where $x_i$ is a color there is only one possible lower symbol and its value is 1. In a coordinate where $x_i=*$, the coordinate sum is $r-q=1$. Thus the sum over strings weakly below $x$ is $-1$; including the bottom makes the sum zero. By the defining Möbius recursion this is precisely the bottom column, so the value at a string with $j$ stars is $(-1)^{j+1}q^j$.

There are $\binom nj r^{n-j}$ such strings: choose the star positions, then independently color the other coordinates. Therefore the weight at rank $j+1$ is constant and positive, and the total rank weight is

$$
W_0=1,\qquad W_{j+1}=a_j:=\binom nj r^{n-j}q^j \quad (0\le j\le n).
$$

A string with $j$ stars has $n-j$ upward neighbors obtained by turning a color into a star; a string with $j+1$ stars has $r(j+1)$ downward neighbors obtained by coloring one star. At ranks 0 and 1 there are $r^n$ upward neighbors of the bottom, and exactly one downward neighbor of each rank-one string. All adjacent cover graphs are thus biregular. The uniform edge probability gives precisely the normalized weight marginals, since weights are constant on ranks. Theorem 1 applies.

It remains to determine the maximum of the signed prefix sums. Set $b_k=(-1)^kS_k$ for $0\le k\le n$. Then $b_0=1$ and $b_{k+1}+b_k=a_k$. We will use the explicit positive expression

$$
b_{k+1}=q^{k+1}\sum_{j=0}^{n-1}\binom jk r^{j-k}\quad (0\le k<n),                 \tag{1}
$$

where terms with $j<k$ are defined as zero (the exponent can equivalently be truncated at zero). To verify it, let the right side define $b_{k+1}$, including zero for $k\ge n$, and set $b_0=1$. The geometric sum gives $b_1=r^n-1$, so the recurrence for $k=0$ holds. For $k\ge1$ start at $n=k$, when the two terms in $b_{k+1}+b_k$ are 0 and $q^k$, as is required. Increasing $n$ by one adds

$$
q^{k+1}\binom nk r^{n-k}+q^k\binom n{k-1}r^{n-k+1}.
$$

By Pascal's identity and $q=r-1$, this is exactly the change in $\binom nk r^{n-k}q^k$. Hence (1) satisfies the recurrence, so it equals the desired $b_{k+1}$ (up to the last proper prefix). All $b_k$ for $0\le k\le n$ are positive: for $k\ge1$, the term $j=k-1$ in (1) is positive. Consequently $b_k=|S_k|$.

To locate the unique maximum, consider $1\le k<n$. Define $N=n-k$, the reversed weights

$$
u_i=\binom{n-1-i}{k-1}r^{N-i} \quad(0\le i\le N),\qquad W=\sum_{i=0}^{N}u_i,\qquad E=\sum_{i=0}^{N}iu_i.
$$

Here $u_N=1$. Since the binomial coefficient decreases under this reversal, $ru_{i+1}\le u_i$ for $i<N$. Multiplying these inequalities by $i+1$ and summing gives the strict finite estimate

$$
rE\le \sum_{i=0}^{N-1}(i+1)u_i=E+W-(N+1)u_N,
\qquad 0<qE<W.                                                          \tag{2}
$$

The lower bound uses $N>0$, $q>0$ and $u_N=1$. This estimate is the reason to reverse the weights: the correction term in the cutoff calculation is strictly less than a single copy of $W$, so integer threshold arithmetic will determine the sign completely.

Indeed, subtract (1) at consecutive indices, multiply by $kr$, and use $k\tbinom jk=(j-k+1)\tbinom j{k-1}$. Reindexing by $i=n-1-j$ gives

$$
kr(b_{k+1}-b_k)=q^k\bigl([nq-(2r-1)k]W-qE\bigr).                      \tag{3}
$$

The terms with $j<k-1$ are zero; the $j=k-1$ term satisfies the same identity because $\tbinom{k-1}k=0$. All expressions are therefore finite and valid at the edge of the range. If the integer $nq-(2r-1)k$ is positive, it is at least one, and (2) makes (3) strictly positive. Otherwise (2) makes (3) strictly negative. Thus the positive sequence $b_1,\dots,b_n$ strictly increases for $k<k_*$ and strictly decreases for $k\ge k_*$, where $k_*=\lceil nq/(2r-1)\rceil$ lies between 1 and $n$. It has a unique nonempty-prefix maximum at exactly the claimed cutoff.

Finally $b_1=r^n-1>b_0$ unless $r=2,n=1$. Theorem 1 therefore proves the asserted optimum over all ideals. When $b_{k_*}$ is the unique maximal absolute prefix value, the equality characterization forces the ideal to be $I_{k_*}$ because every weight is positive. In the exceptional case $b_0=b_1=1$ but $S_0=1$, $S_1=-1$; equality still forces all weight on one prefix, not a combination of the two. Both $I_0$ and $I_1$ attain equality, and no other ideal can do so. This completes the two 1995 assertions. ∎

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/fb1a3b982811f637e7459464d1e5b779dace817e/results/combinatorics-and-graph-theory/readdy-ehrenborg-extremal-lower-ideal-mobius/lean) verifies the general rank-coupling bound, the exact equality condition, the Eulerian biregular application and the concrete $18$-element counterexample to the universal reading. It constructs the actual product order with its adjoined bottom, all rank counts, cover degrees, signed Möbius column and weighted couplings; it verifies the coefficient recurrence, finite moment estimate, strict cutoff, and equality classification for all integers $r\ge2$, $n\ge1$. No additional theorem-valued premises are required. The finite interval and degree checks in the doubled butterfly use exact kernel evaluation; the general theorems are not finite checks. All twenty-five modules were independently replayed and the fourteen final axiom reports involve only standard Lean axioms.

Mathlib already formalizes the general incidence-algebra Möbius function and its product identity, see [`mu_apply`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L380) and [`mu_prod_mu`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L647). This note uses its own finite-rank recursion and proves the precise bottom column with the adjoined least element; the earlier general identities are not imported as additional premises.

## AI Usage

OpenAI Dot developed the rank-profile maximization, the application to the doubled butterfly and the sharp $r$-cubical cutoff proof, and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source formulations, proof and equality cases, and independently replayed all twenty-five Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/readdy-ehrenborg-extremal-lower-ideal-mobius/note.pdf) used the same cutoff and coupling. This revision simplifies the finite estimates, clarifies equality and records the formal proof and prior credit.

## References

[1] Richard Ehrenborg and Margaret Readdy. The r-cubical lattice and a generalization of the cd-index. *European Journal of Combinatorics*, 17(8):709–725, 1996. [doi:10.1006/eujc.1996.0062](https://doi.org/10.1006/eujc.1996.0062)

[2] Richard Ehrenborg and Margaret Readdy. On the non-existence of an R-labeling. *Order*, 28(3):437–442, 2011. [doi:10.1007/s11083-010-9182-0](https://doi.org/10.1007/s11083-010-9182-0) · [arXiv:1009.4510v1](https://arxiv.org/abs/1009.4510v1)

[3] Richard Ehrenborg and Margaret A. Readdy. [The r-cubical lattice and a generalization of the cd-index](https://fpsac-archive.github.io/FPSAC95/ARTICLES/17.EHRENBORG.pdf). *Proceedings of FPSAC 1995*, 173–184, 1995.

[4] R. L. Graham and L. H. Harper. Some results on matching in bipartite graphs. *SIAM Journal on Applied Mathematics*, 17(6):1017–1022, 1969. [doi:10.1137/0117090](https://doi.org/10.1137/0117090)

[5] Margaret A. Readdy. [Extremal problems for the Möbius function in the lattice of faces of the n-dimensional octahedron](https://fpsac-archive.github.io/FPSAC92/POSTERS/Readdy_proc.pdf). *Proceedings of FPSAC 1992*, 109–122, 1992.

[6] Margaret A. Readdy. Extremal problems for the Möbius function in the face lattice of the n-octahedron. *Discrete Mathematics*, 139(1–3):361–380, 1995. [doi:10.1016/0012-365X(94)00141-5](https://doi.org/10.1016/0012-365X(94)00141-5)

[7] Bruce E. Sagan, Yeong-Nan Yeh, and Günter M. Ziegler. Maximizing Möbius functions on subsets of Boolean algebras. *Discrete Mathematics*, 126(1–3):293–311, 1994. [doi:10.1016/0012-365X(94)90273-9](https://doi.org/10.1016/0012-365X(94)90273-9)

[8] Douglas B. West, Lawrence H. Harper, and David E. Daykin. Some remarks on normalized matching. *Journal of Combinatorial Theory, Series A*, 35(3):301–308, 1983. [doi:10.1016/0097-3165(83)90015-8](https://doi.org/10.1016/0097-3165(83)90015-8)
