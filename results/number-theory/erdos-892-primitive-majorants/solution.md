# Primitive majorants of arbitrary integer sequences

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For a strictly increasing sequence of positive integers $b_1,b_2,\ldots$, we give a necessary and sufficient condition for a primitive sequence $a_1<a_2<\cdots$ with $a_i=O(b_i)$. The criterion asks for a uniform bound on numbers computed by linear programs, one family for each finite prefix of $b$. At prefix length $h$, the programs use only integers through $2h$, even if $b_h$ is much larger. We prove that the computed bound approximates the least possible integer dilation of each finite prefix within an absolute factor. A deterministic polynomial-time algorithm produces such a primitive sequence for the finite prefix. The main step rounds fractional chain weights to a single primitive set, simultaneously at every scale, by assigning random thresholds to prime divisors.

## 1. The question and the finite test

A set of positive integers is *primitive* if no two distinct members divide one another. Write $A(x)=|A\cap[1,x]|$. Erdős, Sárközy and Szemerédi [1, p. 37, above (6)] asked which strictly increasing sequences of positive integers $b_1,b_2,\ldots$ admit a primitive sequence $a_1<a_2<\cdots$ such that $a_i<c b_i$ for every $i$. Erdős [2, p. 101] asked this question again. It is the first question in [Erdős problem 892](https://www.erdosproblems.com/892). Replacing $<$ by $\le$ makes no difference after changing the constant.

For the prefix $b_1,\ldots,b_h$, let $D_h$ be the smallest positive integer $L$ for which some primitive tuple $2\le a_1<\cdots<a_h$ satisfies $a_i\le Lb_i$ for every $i\le h$. The lower bound $2$ excludes the one-element set $\{1\}$, irrelevant to infinite primitive sequences. The $h$ integers in $(h,2h]$ form a primitive set, so $D_h\le 2h$.

Fix $N=2h$. For a positive integer $L$, seek real weights $d_2,\ldots,d_N$ satisfying:

1. $0\le d_n\le 1$, and the sum along every strict divisibility chain in $[2,N]$ is at most one.
2. If $2\le m<n\le N$, $m\mid n$, and $n>2^m$, then $d_m d_n=0$.
3. At every cutoff $Lb_i\le N$ with $i\le h$, impose $\sum_{2\le n\le Lb_i}d_n\ge i$.

Let $R_h$ be the least positive integer $L$ that passes this test. There are no constraints at cutoffs exceeding $N$. The support condition in part 2 of the test is imposed only on widely separated pairs. It allows, for example, both $d_3$ and $d_6$ to be positive.

**Theorem 1.** There is an absolute constant $K$ such that, for all prefixes,
$$
 R_h\le D_h\le K R_h.
$$
Both $R_h$ and a primitive tuple with $a_i\le K R_h b_i$ for all $i\le h$ can be obtained deterministically in time polynomial in the binary input length. Consequently an infinite primitive majorant exists if and only if
$$
 \sup_{h\ge1}R_h<\infty .
$$

The last condition is a uniform test over all finite prefixes, not a finite stopping rule on an infinite input. For a fixed finite prefix we approximate the optimal dilation, rather than decide the exact integer feasibility problem at a prescribed $L$.

For example, take $b=(2,3,5,7,11,13,15)$. The first six primes witness $R_7=1$, because $15>2h$ and the last quota is omitted. At dilation one the first six entries are forced: every smaller composite candidate is divisible by an earlier prime. Neither $14$ nor $15$ can be added, but $17$ works at dilation two. Thus $D_7=2$.

### Relation to earlier criteria

An inclusion-exclusion test [3] counts admissible integer choices by summing over subsets of all divisibility conflicts. Its ungrouped expansion at horizon $N$ has $2^{\Theta(N\log N)}$ summands. The present criterion instead uses a polynomial number of linear programs and a bounded-dilation rounding theorem. In a different direction, the prescribed-scales result in Cinna Davis's project [4] characterizes positive density bounded away from zero at a given family of cutoffs. Here the required proportions $i/(Lb_i)$ can tend to zero. The argument must still meet all those smaller quotas simultaneously. Phal and Gemini [5] treat sequences with an additional restriction on greatest common divisors. We adapt their prime tags below to merge finitely many arbitrary primitive sets, including sets with repeated prime factors. No such restriction is placed on $b$. Martin and Pomerance [7] obtain large primitive sets for smoothly growing counting functions. Our criterion permits arbitrary jumps and uses a variant of their construction only to absorb a small error.

### Evaluating the test

The indicator of an optimal tuple, restricted to $[2,N]$, shows $R_h\le D_h$. In particular, $1\le R_h\le 2h$. For each candidate $L$ enumerate the subsets $S$ of $\{2,\ldots,\lfloor\log_2 N\rfloor\}$. Set $d_m=0$ at small indices outside $S$. For $m\in S$ set $d_n=0$ at every multiple $n\le N$ of $m$ with $n>2^m$. Do not require $d_m>0$ for $m\in S$. Allowing a guessed member to vanish only imposes extra exclusions; the actual small support of any feasible vector occurs among the choices. No index beyond $\lfloor\log_2 N\rfloor$ can be the smaller member of a forbidden pair.

For each of the at most $N$ choices of $S$, introduce real variables $t_n$ and impose
$$
 0\le d_n\le t_n\le1,\qquad
 t_n\ge t_m+d_n\quad(2\le m<n\le N,\ m\mid n).
$$
These inequalities imply the chain condition by iteration. Conversely one can take $t_n$ to be the largest sum along a chain ending at $n$. Cumulative sums express all the quotas using only linearly many additional variables and constraints. Each linear program has $O(h)$ variables and $O(h\log(2h))$ rows, since $\sum_{m\le N}\lfloor N/m\rfloor=O(N\log N)$. The coefficients and right sides have $O(\log(2h))$ bits. A large $b_i$ is used only to compare $Lb_i$ with $2h$. Testing $L=1,\ldots,2h$ with rational linear programming [6] gives $R_h$ and a feasible vector of polynomial bit length.

## 2. Rounding on a single block

Call weights satisfying the first two conditions of the test *admissible*. Extend them by zero above $N$ and put $d_1=0$. We will construct primitive sets whose combined counting function dominates a fixed fraction of $\sum_{n\le x}d_n$, up to a small additive error. We then absorb the error and merge the sets. Throughout, $\log$ denotes the natural logarithm and $\log_2$ denotes the binary logarithm.

Let $Y=2^u$ for a sufficiently large integer $u$. Set
$$
 v=2^{\lfloor u^{1/100}\rfloor},\qquad F(Y)=2^v,\qquad \ell=\lceil\log_2 u\rceil.
$$
Consider a block $(Y,Z]$ with $Z$ dyadic and $Y<Z\le F(Y)$. Write
$$
 \mathcal P=\left\{p\text{ prime}:2^{\lceil u^{1/4}\rceil}<p\le 2^{\lfloor u/(100\ell)\rfloor}\right\},\qquad
 \lambda=\sum_{p\in\mathcal P}\frac1p,\qquad
 \omega(n)=\sum_{\substack{p\in\mathcal P\\p\mid n}}1 .
$$
Mertens' reciprocal-prime estimate gives
$$
 \lambda=\tfrac34\log u-\log(100\ell)+o(1),\qquad
 \tfrac23\log u\le\lambda\le\log u
$$
for sufficiently large $u$.

**Lemma 2.** Uniformly for $Y\le x\le Z$, there are $O(xu^{-1/5})$ positive integers $n\le x$ outside the range $\lambda/4\le\omega(n)\le4\lambda$.

*Proof.* Expanding $2^{\omega(n)}$ by subsets of the prime divisors in $\mathcal P$ gives
$$
 \sum_{n\le x}2^{\omega(n)}
 \le x\prod_{p\in\mathcal P}(1+1/p)\le x e^\lambda .
$$
Hence the upper tail has size at most $x\exp(-(4\log 2-1)\lambda)$.

For the lower tail let $r=2\lceil 5\log u\rceil$. The even Bonferroni bound for avoiding $\omega$ independent events of probability $1/2$ gives
$$
 2^{-\omega}\le\sum_{j=0}^r(-1/2)^j\binom{\omega}{j}.
$$
After summing over $n\le x$, each product $D$ of $j$ distinct primes contributes $(-1/2)^j\lfloor x/D\rfloor$. All these products are distinct and at most $Y^{r/(100\ell)}\le Y^{1/5}$ for large $u$. Replacing the floors by $x/D$ thus costs at most $Y^{1/5}$ in total. After division by $x$ the truncated sum exceeds $\prod_{p\in\mathcal P}(1-1/(2p))$ by at most
$$
 \frac{(\lambda/2)^{r+1}}{(r+1)!}\le
 \left(\frac{e\lambda}{2(r+1)}\right)^{r+1}\le u^{-10}
$$
by the two adjacent Bonferroni bounds for independent probabilities $1/(2p)$. Consequently
$$
 \frac1x\sum_{n\le x}2^{-\omega(n)}
 \le e^{-\lambda/2}+u^{-10}+Y^{-4/5}.
$$
Multiplying by $2^{\lambda/4}$ gives the claimed lower-tail bound, since $(1/2-(\log 2)/4)(2/3)>1/5$. $\square$

**Lemma 3.** There is a primitive set $B\subseteq(Y,Z]$ supported on the positive weights such that, simultaneously for all dyadic $x\in[Y,Z]$,
$$
 |B\cap(Y,x]|\ge \frac1{80}\sum_{Y<n\le x}d_n-O(xu^{-1/5}).
$$

*Proof.* For $Y<n\le Z$ let $s(n)$ be the largest sum along a divisibility chain within the block ending at $n$, including $d_n$. We have $0\le d_n\le s(n)\le1$ and
$$
 s(m)\le s(n)-d_n\qquad (Y<m<n\le Z,\ m\mid n).
$$
Give each $p\in\mathcal P$ an independent random variable $U_p$ uniform on $[0,W]$, where $W=\lceil4\lambda\rceil$. Let $T(n)$ be the minimum of $U_p$ over $p\in\mathcal P$ dividing $n$, with empty minimum $+\infty$. Select an integer $n$ of the block precisely when
$$
 \lambda/4\le\omega(n)\le4\lambda,\qquad s(n)-d_n<T(n)\le s(n).
$$
Only positive weights can be selected. If $m\mid n$ with $m<n$ were both selected, then
$$
 T(n)\le T(m)\le s(m)\le s(n)-d_n<T(n),
$$
a contradiction. This is the reason to use the minimum over prime divisors: the threshold is nonincreasing under divisibility.

For an integer meeting the condition on $\omega(n)$, put $k=\omega(n)$. On $[0,1]$ the density of $T(n)$ is
$$
 \frac{k}{W}(1-t/W)^{k-1}
 \ge \frac1{20}(1-1/W)^W\ge\frac1{80},
$$
since $\lambda\ge1$, $k\le W\le5\lambda$ and $(1-1/W)^W\ge1/4$ for $W\ge2$. The selection probability is therefore at least $d_n/80$. For dyadic $x$ in the block put $V_x=|B\cap(Y,x]|$ and $\mu_x=\mathbb E V_x$. Lemma 2 and $d_n\le1$ give
$$
 \mu_x\ge \frac1{80}\sum_{Y<n\le x}d_n-O(xu^{-1/5}).
$$
This uses an unweighted exceptional count; no assumption on where the weights are concentrated has been made.

Two indicators are independent if their sets of prime divisors in $\mathcal P$ are disjoint. Each nonconstant indicator involves at least one such prime. Thus, counting also the diagonal,
$$
 \operatorname{Var} V_x\le
 \sum_{p\in\mathcal P}\lfloor x/p\rfloor^2
 \le \frac{x^2}{2^{\lceil u^{1/4}\rceil}}.
$$
For the last inequality sum $j^{-2}$ over integers $j>2^{\lceil u^{1/4}\rceil}$. Define
$$
 \Phi=\lceil\sqrt u\rceil\sum_{\substack{Y\le x\le Z\\x\ \mathrm{dyadic}}}
 \frac{(V_x-\mu_x)^2}{x^2}.
$$
There are at most $1+v$ terms. Thus
$$
 \mathbb E\Phi\le \frac{\lceil\sqrt u\rceil(1+v)}{2^{\lceil u^{1/4}\rceil}}<1
$$
for large $u$. Some outcome has $\Phi<1$ and hence $|V_x-\mu_x|<xu^{-1/4}$ at every required cutoff. The error here and in the expectation is additive in $x$, not in $x-Y$. This also covers the start of the block. $\square$

## 3. Separation and the exceptional integers

**Lemma 4.** Let $X$ be a large dyadic integer. There exist three primitive sets $A_0,A_1,A_2\subseteq[1,X]$ such that for every sufficiently large dyadic $x\le X$,
$$
 \sum_{i=0}^2 A_i(x)\ge
 \frac1{80}\sum_{n\le x}d_n-
 O\!\left(\frac{x}{(\log\log x)^{20}}\right).
$$
All constants and the threshold for $x$ are absolute.

*Proof.* Fix a sufficiently large dyadic $Y_0$ and iterate $Y_{j+1}=F(Y_j)$. For all dyadic $Y\ge Y_0$ we have
$$
 F(Y)>2Y,\qquad F(F(Y))>2^Y .
$$
Indeed, if $Y=2^u$ and $v=2^{\lfloor u^{1/100}\rfloor}$, then $\log\log F(Y)\le u^{1/100}$, while
$$
 \log\log F(F(Y))=\lfloor v^{1/100}\rfloor\log 2+\log\log2
$$
grows faster than $u$. In particular it eventually exceeds $\log\log(2^Y)=u\log2+\log\log2$.

Use Lemma 3 on each block $(Y_j,\min(Y_{j+1},X)]$ with $Y_j<X$. Unite the selected sets according to $j\bmod 3$. Two selected points $m,n$ in blocks $j$ and $k\ge j+3$ satisfy
$$
 n>Y_k\ge Y_{j+3}=F(F(Y_{j+1}))>2^{Y_{j+1}}\ge 2^m.
$$
Both have positive weight. Thus the distant-pair condition rules out $m\mid n$. Each of the three unions is primitive.

For dyadic $x$ add the estimates of Lemma 3 at the endpoints of the completed blocks below $x$ and at $x$ for the last block, counting a common endpoint only once. An endpoint $z$ from a block beginning at $2^u$ has $\log\log z\le u^{1/100}$. Its error is at most a constant times $z/(\log\log z)^{20}$. The endpoints through $\sqrt x$ have sum $O(\sqrt x)$, since the completed endpoints more than double, with at most one final incomplete block. The remaining endpoints have sum $O(x)$ and satisfy $\log\log z\ge\log\log x-\log 2$. The omitted initial interval contributes $O(Y_0)$. This proves the bound. $\square$

**Lemma 5.** There is a primitive set $H$ with
$$
 H(x)\gg\frac{x}{(\log\log x)^3}
$$
for every sufficiently large real $x$.

*Proof.* We use the labeling by $\Omega$ of Martin and Pomerance [7, Section 2], here excluding all designated primes from the remaining factor. Let $p_i$ denote the $i$th prime. Set $q_j=p_{(j+1)^2}$ for $j\ge0$, and let $R$ consist of the positive integers divisible by none of the $q_j$. Since $\sum_j 1/q_j<\infty$, this set has positive density $\rho=\prod_j(1-1/q_j)$. Finite truncations have the corresponding densities by periodicity; the remaining multiples have upper proportion at most the reciprocal tail.

Here $\Omega$ counts prime factors with multiplicity. We have
$$
 \sum_{r\le y}\Omega(r)=\sum_{p^a\le y,\ a\ge1}\lfloor y/p^a\rfloor
 \le y\sum_{p\le y}\frac1{p-1}=O(y\log\log y).
$$
Hence a fixed large $B$ ensures that at least $\rho y/2$ members $r$ of $R$ through $y$ have $\Omega(r)\le B\log\log y$ for every sufficiently large $y$.

Take $H=\{q_{\Omega(r)}r:r\in R\}$. Divisibility of two images first forces the distinguished primes to agree. The two remaining factors have equal $\Omega$, so divisibility forces equality. This proves injectivity and primitivity. The bound $p_i=O(i\log(2i))$ gives $q_{\Omega(r)}\le C(\log\log y)^3$ on the indicated subset. Taking $y=x/(C(\log\log x)^3)$ gives the result for all large $x$. $\square$

## 4. Combining the primitive sets

**Lemma 6.** For any fixed positive integer $k$, there exists an integer $M\ge2$ such that any $k$ primitive sets $B_1,\ldots,B_k$, possibly repeated, admit an injection
$$
 (i,n)\longmapsto\Psi(i,n)\le2Mn\qquad(n\in B_i)
$$
whose image is primitive.

*Proof.* We adapt the squarefree prime tags of Phal and Gemini [5], retaining all prime powers. Process integers $D\ge1$ in increasing order. If all prime divisors of $D$ are already assigned tags, assign $k$ new distinct prime tags $q(i,D)\in(MD,2MD]$, one for each $i$. Otherwise skip $D$. For $D=1$ the condition is empty.

Let $S(D)$ be the sum of $q^{-1/2}$ over all tags assigned through step $D$. We prove $S(D)\le 2k/\sqrt M$ inductively, starting with $S(0)=0$. The integers at which tags are required through the current step belong to the multiplicative monoid generated by the earlier tags. The sum of their reciprocal square roots is therefore at most
$$
 \prod_{q\ \mathrm{earlier}}(1-q^{-1/2})^{-1}
 \le\exp(2S(D-1))\le2
$$
for sufficiently large $M$. Thus at most $2k\sqrt D$ tags in total are needed through step $D$. The prime number theorem gives more than $2k\sqrt D$ primes in $(MD,2MD]$ simultaneously for all $D\ge1$ once $M$ is large enough: the lower bound is a constant times $MD/\log(MD)$, and $\sqrt D/\log(MD)$ is increasing for $\log M>2$. The new tags can be chosen. Their reciprocal square roots, together with all previous ones, sum to at most $k/\sqrt M$ times the product just displayed. This proves the induction.

Write $n=Dr$ where $D$ is the full part of $n$ supported on tag primes, including their multiplicities. Every tag prime $q\mid D$ was assigned at a step $d<q\le D$, so $q(i,D)$ exists. Put $\Psi(i,n)=q(i,D)r$. The factor $r$ has no tag prime divisor. Divisibility of two outputs forces the same tag, hence the same $i,D$, and then divisibility of the two inputs in $B_i$. Those inputs must agree. This gives the injection, primitivity and the stated size bound. $\square$

### Proof of the finite bound in Theorem 1

Let $L=R_h$, $N=2h$, $X=2^{\lceil\log_2 N\rceil}$, and take any feasible weights, extended by zero. Use 80 copies of each set in Lemma 4 and one copy of $H\cap[1,X]$. By Lemmas 4 and 5, their combined count, with copies counted separately, is at least
$$
 80\sum_{i=0}^2 A_i(x)+H(x)\ge\sum_{n\le x}d_n
$$
at all dyadic $x_0\le x\le X$ for a fixed absolute $x_0$, since the reserve dominates the error. If $X$ is too small for the block construction, use empty $A_i$ and take $x_0$ above that range. Include $g=\lceil x_0\rceil$ copies of the singleton primitive set $\{1\}$. Their images cover the omitted small scales because $\sum_{n\le x}d_n\le x$. Finally include one copy of the primitive set $(h,2h]\cap\mathbb N$.

Apply Lemma 6 with $k=3\cdot80+1+g+1$, obtaining a single primitive set $A$. For $1\le y\le N$ choose the least dyadic integer $x\ge y$, so $x\le X$ and $x\le2y$. Every counted input through $x$ has image at most $2Mx$. Therefore
$$
 A(4My)\ge \sum_{n\le y}d_n.
$$
For each $i$ with $Lb_i\le N$, use $y=Lb_i$ to obtain $A(4MLb_i)\ge i$. For $Lb_i>N$, the $h$ images of the final set in the merger are all at most $2MN<2MLb_i$. Thus the same increasing list of the first $h$ images works at every index. This proves $D_h\le4M R_h$ with an absolute $M$.

### Infinite sequences

If $a_i\le C b_i$ for an infinite primitive sequence, then each $R_h\le\lceil C\rceil$. Conversely a uniform bound $R_h\le L_0$ gives for every $h$ a primitive tuple with $a_i\le4M L_0 b_i$ for all $i\le h$. For each fixed $i$ there are finitely many possible values. Successively pass to subsequences stabilizing the first coordinate, then the second, and so on. Every finite prefix of the resulting infinite sequence is strictly increasing and primitive. All the inequalities hold with the same constant. This proves both directions of the infinite criterion.

## 5. A deterministic algorithm in the binary model

We now show that the finite bound can be realized in polynomial time, without needing numerical values for the large constants in the proof.

### Choosing the prime variables

Use the rational feasible vector supplied by the test. Within a block the maxima $s(n)$ are computed by the recurrence
$$
 s(n)=d_n+\max\big(\{0\}\cup\{s(m):Y<m<n,\ m\mid n\}\big).
$$
Fix the prime variables one at a time, never increasing the conditional expectation of $\Phi$ from Lemma 3. The means $\mu_x$ in $\Phi$ remain their original unconditional values.

To evaluate the conditional expectation, expand $V_x$ and $V_x^2$ into single and paired indicators. For two eligible $m,n$ and $s,t\in[0,1]$, the probability that $T(m)>s$ and $T(n)>t$, conditional on the assigned values, is
$$
 I_{\rm fixed}\prod_{p\ \mathrm{free}}\left(
 1-\frac{\max(s\,\mathbf{1}_{p\mid m},t\,\mathbf{1}_{p\mid n})}{W}\right),
$$
where $I_{\rm fixed}$ checks the two strict inequalities for all assigned primes dividing the respective integers. Four evaluations give the joint selection probability by expanding $\mathbf{1}_{a<T\le b}=\mathbf{1}_{T>a}-\mathbf{1}_{T>b}$. The formula works for $m=n$ and for shared prime divisors.

As a function of the next variable, the conditional expectation is constant on each open subinterval cut out by $0,W$ and all the thresholds $s(n)-d_n,s(n)$. The endpoints have measure zero. At least one interval has a rational midpoint whose value is no greater than the current conditional expectation. Test the midpoints and choose such a value. At the end $\Phi<1$ as required.

All these calculations have polynomial bit complexity. For $X\le4h$ the only integer powers needed for the block endpoints are capped at $X$ by comparing their exponents with $\log_2 X$; the floors and ceilings in the definitions of the scales are integer operations. The sums defining $\lambda$ and $s(n)$ have at most $X$ rational terms of polynomial bit length. The candidate midpoints always come from these original thresholds. The products and sums for the conditional expectation can be recomputed at each step with polynomial bit length, since they have a fixed number of nested levels, each involving only polynomially many factors or summands. In each block there are at most $X$ prime variables, at most $2X+1$ candidate intervals per variable, at most $X^2$ pairs and at most $1+\log_2 X$ dyadic cutoffs.

### Removing unknown constants

Compute $R_h$ and its rational witness. Try all dyadic starting points $2\le Y_0\le N$, all integers $0\le g\le N$, and all integers $2\le M\le N$. Skip choices with an undefined scale, nonincreasing endpoints, $\lambda<1$, failed moment check or insufficient prime tags. For each candidate use $3\cdot80+1+g+1$ sets as above. The reserve through $X$ is obtained by sieving through $X$: a distinguished prime larger than $X$ cannot yield an image through $X$. The table through $D=X$ suffices for all inputs, because later assignments use primes larger than $X$. At each step take the first available primes in the specified interval using a sieve through $2MX$. All these bounds are polynomial in $h$.

Check each resulting sorted tuple for primitivity and evaluate its actual integer dilation $\max_i\lceil a_i/b_i\rceil$. Retain the smallest dilation among verified tuples and the fallback tuple $(h,2h]\cap\mathbb N$. For every sufficiently large $N=2h$ the guesses include a fixed successful triple $Y_0,g,M$, giving dilation at most $4M R_h$. Below that absolute threshold the fallback has dilation at most $2h$, bounded by an absolute constant times $R_h\ge1$. Enlarging $K$ once proves the algorithmic assertion of Theorem 1. The number and size of the computations are polynomial in the binary input length. The constants in this proof are not intended for numerical use.

## AI Usage

OpenAI Dot developed the rounding argument and the finite algorithm, checked the estimates and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Erdős, A. Sárközy and E. Szemerédi, [On divisibility properties of sequences of integers](https://www.renyi.hu/~p_erdos/1970-09.pdf#page=3), Number Theory (Debrecen, 1968), Colloq. Math. Soc. János Bolyai **2** (1970), 35–49.
2. P. Erdős, [A survey of problems in combinatorial number theory](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=13), Ann. Discrete Math. **6** (1980), 89–115.
3. CGandGameEngineLearner, [Answer proposal for L-erdos-p892](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834), 3 December 2026.
4. Cinna Davis's project, proof by OpenAI Codex, [When can a primitive set be dense at prescribed scales?](https://itsdavis.com/solved-conjectures/results/erdos-primitive-sequence/transport/), [project overview](https://itsdavis.com/solved-conjectures/results/erdos-primitive-sequence/), 2026.
5. Shubham Milind Phal and Gemini (Google DeepMind), [Primitive Majorants of Integer Sequences Without Nontrivial Greatest Common Divisors](https://github.com/shubhamphal/erdos-892/blob/main/paper/erdos_892.tex), December 2026, section on one-step squarefree prime-tag synthesis.
6. A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 13.
7. G. Martin and C. Pomerance, [Primitive sets with large counting functions](https://doi.org/10.5486/PMD.2011.5051), Publ. Math. Debrecen **79** (2011), 521–530.
