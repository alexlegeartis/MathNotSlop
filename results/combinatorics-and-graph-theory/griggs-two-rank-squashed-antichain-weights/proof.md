# Minimum-weight squashed antichains on two arbitrary ranks (2017–2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For all $0\leq l<k\leq n$ and positive rank weights, we characterize the minimum-weight full and maximal squashed antichains supported on ranks $l$ and $k$ of the Boolean lattice. The Kruskal–Katona binomial representation separates the objective into independent one-variable minima; these minima are automatically compatible with the binomial representation and a simple criterion for maximality. We also obtain all minimizers under the requirement that both ranks are nonempty, and the sharp minimum $2/n$ of the Lubell weight over all maximal two-rank squashed antichains for $n\geq2$. This extends the adjacent-rank results of Griggs, Hartmann, Kalinowski, Leck and Roberts and answers their 2017–2021 question.

## 1. The question and notation

Let $n\geq1$, let $[n]=\{1,\ldots,n\}$, and let $\binom{[n]}{j}$ be the family of all $j$-subsets of $[n]$. For two distinct sets of the same size, colexicographic (or squashed) order declares $A<B$ if the largest element of their symmetric difference belongs to $B$. For $0\leq l<k\leq n$, write $\mathcal A_m$ for the first $m$ $k$-sets in this order on $[n]$. Let $S_m=\partial_l\mathcal A_m$ be the family of all $l$-sets contained in a member of $\mathcal A_m$. Define the full squashed antichain


$$
\mathcal F_m=\mathcal A_m\cup\mathcal B_m,
 \qquad
 \mathcal B_m=\binom{[n]}l\setminus S_m,
 \qquad 0\leq m\leq\binom nk.
$$


It is maximal if it is an inclusion-maximal antichain in the whole Boolean lattice, not just among sets of sizes $l,k$.

Given $\alpha,\beta>0$, its weight is


$$
W(m)=\alpha m+\beta|\mathcal B_m|.
$$


For $l=k-1$, the minimum-weight full and maximal squashed antichains were characterized by Griggs, Hartmann, Kalinowski, Leck and Roberts (2021) ([Theorem 3.4 and Corollary 3.5](https://arxiv.org/pdf/1704.00067v4#page=8)). In their 2017 initial version, Problems 3 and 4 asked for the minima of size, volume and BLYM weight on exactly two sizes not necessarily consecutive, together with additional questions ([arXiv:1704.00067v1, §4, p. 12](https://arxiv.org/pdf/1704.00067v1#page=12)). The revised Problem 2 asks for precisely the extension of their weight results:

> **Problem 2.** Extend the results here for full and maximal squashed flat antichains to antichains on two levels $k$ and $l$ that are not necessarily consecutive.
>
> [Griggs–Hartmann–Kalinowski–Leck–Roberts (2021), arXiv:1704.00067v4, p. 13.](https://arxiv.org/pdf/1704.00067v4#page=13)

We solve this extension, including the requirement of two nonempty ranks. The separate question of equivalence with a non-flat antichain is not addressed.

## 2. Colex shadows and maximality

Set $r=k-l$. For $m>0$, write its unique $k$-binomial representation (also called its cascade) as


$$
m=\sum_{i=t}^{k}\binom{a_i}{i},
 \qquad a_k>a_{k-1}>\cdots>a_t\geq t\geq1.
 \tag{1}
$$


Digits with $i<t$ are absent; denote an absent digit by $a_i=0$. All digits are absent for $m=0$. An absent digit contributes zero to every sum, even when its lower binomial index is zero. For present digits use the usual binomial coefficients, including $\binom a0=1$ and $\binom ab=0$ for $b<0$.

By the classical Kruskal–Katona theorem ([Kruskal (1963) and Katona (1968), as cited in the original](https://arxiv.org/pdf/1704.00067v4#page=14)), or the standard formula for shadows of colex initial segments, $S_m$ is colex initial and


$$
|S_m|=\sum_{i=t}^{k}\binom{a_i}{i-r}.
 \tag{2}
$$


This is the iterated version of the adjacent-shadow formula used in ([Theorem 3.4 and Corollary 3.5](https://arxiv.org/pdf/1704.00067v4#page=8)).

**Lemma 1 (maximality).** Suppose $1\leq l<k\leq n$. The family $\mathcal F_0$ is maximal. For $m>0$, $\mathcal F_m$ is maximal if and only if the smallest present index $t$ in (1) satisfies $t>r$.

*Proof.* Let $K=\{x_1<\cdots<x_k\}$ be the last member of $\mathcal A_m$, and put $T=\{x_{r+1},\ldots,x_k\}$. The largest $l$-set in $S_m$ is $T$: taking the $l$ largest elements of a $k$-set is order-preserving in colex (allowing equality), and any other $l$-subset is no larger. Since $S_m$ is initial, its $k$-completion


$$
\mathcal C=\left\{Y\in\binom{[n]}k:
         \binom Yl\subseteq S_m\right\}
$$


is also initial. Indeed the condition is equivalent to requiring that the $l$ largest elements of $Y$ form a member of $S_m$. Its last member is obtained from $T$ by adjoining the $r$ largest integers strictly below $x_{r+1}$. There are at least $r$ such integers since $K$ exists. Thus $\mathcal A_m=\mathcal C$ precisely when $x_1,\ldots,x_{r+1}$ are consecutive. If $\mathcal A_m\ne\mathcal C$, a $k$-set in $\mathcal C\setminus\mathcal A_m$ can be added to the antichain.

Conversely, suppose $\mathcal A_m=\mathcal C$. Every set $Y$ with $l\leq |Y|\leq k$ either contains a member of $\mathcal B_m$ or has its $l$ largest elements $T_Y$ in $S_m$. In the latter case $T_Y$ is contained in some member of $\mathcal A_m$. If at least $r$ integers lie below $\min T_Y$, extend $Y$ to a $k$-set whose $l$ largest elements are $T_Y$; this belongs to $\mathcal C=\mathcal A_m$. If fewer than $r$ such integers exist, the colex-smallest $k$-set containing $T_Y$ is obtained by adjoining the $r$ smallest available elements. It contains every integer below $\min T_Y$, hence contains $Y$. It belongs to $\mathcal A_m$ since some extension of $T_Y$ does and $\mathcal A_m$ is initial. For $|Y|<l$, extend $Y$ to an $l$-set, which either belongs to $\mathcal B_m$ or is contained in a member of $\mathcal A_m$. For $|Y|>k$, either $Y$ contains a member of $\mathcal B_m$, or every $k$-subset of $Y$ is in $\mathcal C=\mathcal A_m$. This proves comparability of all sets with a member of the antichain, and hence maximality in the whole lattice.

Finally, the inclusive colex rank of $K$ is $1+\sum_{j=1}^k\binom{x_j-1}{j}$ (count the earlier sets by their largest differing element). If its first $s$ elements form a maximal consecutive block, the hockey-stick identity gives


$$
1+\sum_{j=1}^{s}\binom{x_j-1}{j}=\binom{x_s}{s}.
$$


The remaining terms, for $j>s$, already have strictly increasing top indices $x_j-1$, starting with $x_{s+1}-1>x_s$ if $s<k$. The unique representation (1) therefore has $t=s$. The consecutive condition above is exactly $t\geq r+1$. The case $m=0$ is the whole $l$-th rank, which is maximal. $\square$

## 3. Exact weight classification

Assume $1\leq l<k<n$, and set $N=n-k-1$. For $i\geq r$ define the cost of a digit by


$$
h_i(0)=0,\qquad
 h_i(a)=\alpha\binom ai-\beta\binom a{i-r}
 \quad(a=i,\ldots,i+N).
 \tag{3}
$$


Let $I_{\mathrm F}=\{r,\ldots,k\}$ and $I_{\mathrm M}=\{r+1,\ldots,k\}$, for the full and maximal classes respectively.

**Theorem 2.** For $T=\mathrm F,\mathrm M$, the minimum weight in class $T$ is


$$
W_T^*=\min\left\{
       \alpha\binom nk,\;
       \beta\binom nl+\sum_{i\in I_T}
          \min_{a\in\{0,i,\ldots,i+N\}} h_i(a)
       \right\}.
 \tag{4}
$$


If the first expression attains the minimum, the entire $k$-th rank is a minimizer. If the second does, all other minimizers are exactly the independent choices of minimizing digits in its sum, with all digits outside $I_T$ absent. Every such choice is a valid binomial representation (including the all-absent digits for $m=0$).

*Proof.* For $m<\binom nk$, the highest present digit is at most $n-1$, so $a_i\leq i+N$ for all present digits. In the full class, if $t<r$, deleting all digits below $r$ does not change the shadow in (2), and strictly reduces the weight since $\alpha>0$. Thus a full minimum has no present digits below $r$; Lemma 1 gives the stronger restriction $t>r$ for maximal families. With these restrictions (1)–(3) give


$$
W(m)=\beta\binom nl+\sum_{i\in I_T}h_i(a_i).
$$


Separate minimization gives a lower bound. We now show that all minimizing digits are compatible, also giving an explicit test to find them.

Write $\lambda=\beta/\alpha$. For $i=r$, the minimum among positive digits occurs at $a=r$; it is selected when $\lambda>1$, zero is selected when $\lambda<1$, and both minimize when $\lambda=1$. For $i\geq r+1$, the first positive digit has cost


$$
h_i(i)/\alpha=1-\lambda\binom ir.
$$


The next-cost difference, divided by $\alpha$, is


$$
\frac{h_i(i+z+1)-h_i(i+z)}{\alpha}
 =\binom{i+z}{i-1}-\lambda\binom{i+z}{i-r-1}.
$$


Its sign for $0\leq z<N$ is the sign of $R_i(z)-\lambda$, where


$$
R_i(z)=
 \frac{(z+2)(z+3)\cdots(z+r+1)}
      {(i-r)(i-r+1)\cdots(i-1)} .
 \tag{5}
$$


This ratio is strictly increasing in $z$ and strictly decreasing in $i$; moreover $R_i(0)\binom ir=(r+1)i/(i-r)>1$. Thus the minimizing digits are characterized as follows.

- If $\lambda\binom ir<1$, select only zero. If equality holds, select zero or $i$.
- If $\lambda\binom ir>1$, let $z$ be the least integer in $[0,N]$ for which $z=N$ or $R_i(z)\geq\lambda$. Select $i+z$, also permitting $i+z+1$ if $z<N$ and $R_i(z)=\lambda$.

For $N=0$ only the choices zero and $i$ exist. This describes all minimizing digits, including ties. Each can be found by a monotone integer search using (5).

Since $\binom ir$ strictly increases for $i\geq r$, the positive minimizing digits form a suffix of the index interval, with a choice of including its first digit possible at an equality threshold. For successive positive digits, write $a_i=i+z_i$. If $z_i>0$, minimality implies $R_i(z_i-1)\leq\lambda$, including when the upper of two tied choices was taken. Since $R_{i+1}(z_i-1)<R_i(z_i-1)$, the next cost strictly decreases at index $z_i-1$; by monotonicity its minimizing offset is at least $z_i$. If $z_i=0$, the same inequality $z_{i+1}\geq z_i$ is automatic, as it is when $i=r$. This handles the common endpoint cap $N$ as well. Hence $a_{i+1}\geq a_i+1$ for every choice. The separate minima are attained by valid cascades, and every minimizing proper cascade must attain each individual minimum. Comparing with the whole top rank proves (4). $\square$

The omitted boundary ranks have elementary formulas. If $k=n$, the two possible choices are the pure $l$-th rank and the singleton $\{[n]\}$, both maximal; the minimum weight in either class is $\min\{\beta\binom nl,\alpha\}$, with either choice allowed when tied. If $l=0$ and $k<n$, $m=0$ gives $\{\varnothing\}$ of weight $\beta$, whereas $m>0$ gives only the $m$ $k$-sets of weight $\alpha m$. The full minimum is $\min\{\alpha,\beta\}$ and the maximal minimum is $\min\{\alpha\binom nk,\beta\}$; the latter occurs only at whole ranks. These cases complete the classification for every pair of ranks.

## 4. Exactly two nonempty ranks

The preceding theorem permits a pure rank. For the stricter formulation in the 2017 problems we require both $\mathcal A_m,\mathcal B_m$ to be nonempty. This is possible exactly when $1\leq l<k<n$. The last $l$-set in colex is $T_0=\{n-l+1,\ldots,n\}$, and its $k$-supersets form the last $\binom{n-l}{r}$ $k$-sets. Because the shadow is initial, $\mathcal B_m\ne\varnothing$ precisely when no such superset is in $\mathcal A_m$. Equivalently,


$$
1\leq m\leq M,
 \qquad M=\binom nk-\binom{n-l}{r}.
 \tag{6}
$$


The cascade of $M$ has $a_i=i+N$ for $i=r+1,\ldots,k$ and no lower digits, by the hockey-stick identity. It is maximal by Lemma 1.

An exact finite recurrence gives all minimizers subject to (6), whether or not (4) has minimizers with both ranks nonempty. Let $d=r$ for the full class, $d=r+1$ for the maximal class. Process the digits $i=k,k-1,\ldots,d$ in descending order, using the costs (3). The permitted choices are:
- at $i=k$, require $a_k\geq k$;
- at each subsequent $i$, choose either $a_i=0$, forcing all lower digits to be zero, or $i\leq a_i\leq\min\{i+N,a_{i+1}-1\}$;
- keep the descending digit vector lexicographically at most the digit vector of $M$.

The ordering in the last condition agrees with ordering of the binomial sums: if the first differing digit is at index $i$, the maximum possible lower-digit sum below a positive $a_i$ is less than $\binom{a_i}{i-1}$, which is the gap $\binom{a_i+1}{i}-\binom{a_i}{i}$. Thus the comparison is exact. The same holds for a zero digit, below which all digits are absent. A full minimizing cascade must again omit all digits below $r$ because this decreases weight without increasing $m$ or making it zero; Lemma 1 already excludes such digits in the maximal case.

To evaluate the recurrence, take the minimum total cost among permitted paths, beginning at $i=k$ with an equality flag for the bound $M$. At each stage the next state records the last digit, whether zero has been chosen, and whether the digits chosen so far equal the prefix of $M$; if they do, the next digit must not exceed the corresponding digit of $M$. Each edge contributes $h_i(a_i)$, with value zero after termination of the positive digits. At $i=d-1$ the remaining cost is zero. Add the constant $\beta\binom nl$ to the minimum; retain all paths attaining the minimum to enumerate every minimizer. There are $O(kn)$ possible states and $O(n)$ choices per state, so this is a recurrence of $O(kn^2)$ arithmetic comparisons, not an enumeration of all antichains.

The particular choices $(\alpha,\beta)=(1,1)$, $(k,l)$, and $(1/\binom nk,1/\binom nl)$ give size, volume and Lubell (BLYM) weight, respectively. If the pair of ranks is not specified, compare these minima over the finitely many admissible rank pairs. Intersections of the minimizing families give the simultaneous weight minimizers within this class, including ties. No equivalence to a non-flat antichain is assumed.

## 5. Asymptotic and sharp Lubell minima

For fixed $1\leq l<k$ and fixed positive weights, the functions $h_i(a)$ tend to $+\infty$ as $a\to\infty$ since $i>i-r$. The proper minimizing digits in (4) are consequently eventually independent of $n$; the whole top has order $n^k$, so it cannot attain the minimum for all sufficiently large $n$. The minimum is of the form $\beta\binom nl+C$, with a constant explicitly determined by (4). Under the additional constraint (6), $m=1$ gives a bounded correction to $\beta\binom nl$; all digit costs are bounded below independently of $n$, so every minimizing digit is again bounded independently of $n$. Since $M\to\infty$, the strict-rank optimum likewise has a constant correction for large $n$.

For fixed $l,k$ and the varying Lubell weights


$$
\alpha=\binom nk^{-1},\qquad \beta=\binom nl^{-1},
$$


all digit contributions in (3) with $i<k$ are $O(n^{-1})$ uniformly in the allowed range of $a_i$. If the highest digit $a_k$ is absent, use $a_k=0$. By (2) and the fixed-rank binomial expansion, the full weight is uniformly


$$
1+(a_k/n)^k-(a_k/n)^l+O(n^{-1}).
$$


The minimum of $1+x^k-x^l$ on $0\leq x\leq1$ occurs at $x=(l/k)^{1/(k-l)}$. Taking the single present digit $a_k=\lfloor nx\rfloor$ gives a maximal family with both ranks nonempty for large $n$, because $k>r$ and $k\leq a_k<n$. Thus the exact limiting minimum, also under the both-nonempty constraint, is


$$
1-\left(1-\frac lk\right)
       \left(\frac lk\right)^{l/(k-l)} .
 \tag{7}
$$


For $l=k-1$, this recovers the adjacent-rank limit in [Corollary 4.3 of the original paper](https://arxiv.org/pdf/1704.00067v4#page=12).

**Theorem 3.** For every $n\geq2$, the least Lubell weight of a maximal two-rank squashed antichain (permitting a single nonempty rank) is exactly $2/n$. For $n\geq3$, this is also the least value when both ranks must be nonempty.

*Proof.* A pure rank that is maximal is a whole rank, of Lubell weight $1$. For two nonempty ranks we have $1\leq l<k<n$. If $\mathcal A_m$ contains a $k$-set with element $n$, it contains every $k$-set avoiding $n$, with total Lubell weight $(n-k)/n$. This is at least $2/n$ unless $k=n-1$; in that case its $k$-level contains at least two sets, of weight $2/n$.

Otherwise $\mathcal A_m$ avoids $n$; every $l$-set containing $n$ then belongs to $\mathcal B_m$, with total Lubell weight $l/n$. This suffices if $l\geq2$ or if $l=1$ and $\mathcal B_m$ contains at least two singletons. In the remaining case $\mathcal B_m=\{\{n\}\}$. Maximality, equivalently $\mathcal A_m=\mathcal C$ from Lemma 1, forces $\mathcal A_m=\binom{[n-1]}k$. Its Lubell weight is $(n-k)/n$, and the singleton contributes $1/n$, proving the lower bound.

Equality for $n\geq3$ is attained at $\mathcal A_m=\{[n-1]\}$, $\mathcal B_m=\{\{n\}\}$, with $k=n-1,l=1$. It is maximal and squashed, and each set has weight $1/n$. For $n=2$, a whole rank attains $2/n=1$. The singleton–complement example is already known; see [Horn–Paprzycki–Walsh (2026), Proposition 3.3, p. 7](https://arxiv.org/pdf/2612.22488v1#page=7). This proves sharpness. $\square$

## Related Work

The adjacent-rank optimization and the use of the binomial representation are due to Griggs, Hartmann, Kalinowski, Leck and Roberts ([Theorem 3.4 and Corollary 3.5](https://arxiv.org/pdf/1704.00067v4#page=8)); (4) and (7) extend their weight results to nonconsecutive ranks. The classical Kruskal–Katona result ([Kruskal (1963) and Katona (1968), as cited in the original](https://arxiv.org/pdf/1704.00067v4#page=14)) accounts for (2). The key point of the extension is that separate minima in the iterated shadow formula still give compatible cascade digits, together with the maximality criterion of Lemma 1.

Griggs, Kalinowski, Leck, Roberts and Schmitz subsequently studied the saturation spectrum of maximal antichains ([2023 paper](https://doi.org/10.1007/s11083-022-09622-6); [arXiv:2106.02226v3, pp. 20–21](https://arxiv.org/pdf/2106.02226v3#page=20)); Lemmas 4.3 and 4.5 in their 2022 revised preprint use adjacent-rank families and the adjacent-rank size formula. Their study of sizes of flat maximal antichains ([journal paper, online 2024, issue 2025](https://doi.org/10.1007/s11083-024-09675-9); [arXiv:2302.07062v1, p. 3](https://arxiv.org/pdf/2302.07062v1#page=3)) likewise concerns spectra with adjacent ranks rather than optimizing weights on two arbitrary ranks.

Horn, Paprzycki and Walsh ([arXiv:2612.22488v1, p. 4](https://arxiv.org/pdf/2612.22488v1#page=4)) explicitly restate the Lubell-weight part of Problem 2 with the additional squashedness condition. Their Proposition 3.3 includes the singleton–complement example and their Theorem 3.4 gives exponentially small weights in an unrestricted two-size construction, not in general a colex initial upper rank. The $2/n$ lower bound above establishes a sharp contrast between the squashed and unrestricted settings. We make no assertion about the optimum for unrestricted two-rank or arbitrary maximal antichains.

## AI Usage

OpenAI Dot developed the arbitrary-rank maximality and weight arguments, the constrained recurrence and the Lubell-weight bounds, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical argument, the exact source questions, and the relevant prior literature on 29 December 2026. The shorter consecutive-block explanation of maximality was developed in the review.
