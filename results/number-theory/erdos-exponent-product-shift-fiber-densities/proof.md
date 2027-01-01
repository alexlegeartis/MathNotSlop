# Full support of the exponent-product shift fiber law (1979)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 27 December 2026; revised 1 January 2027

## Abstract
We answer Erdős’s 1979 question about the multiplicities of the map obtained by adding the product of prime exponents. Every nonnegative multiplicity has a positive natural density, and these densities sum to one. All fixed nonnegative integer moments converge, with limiting mean one. The proof uses periodic approximations, uniform moment bounds and the Chinese remainder theorem.

For a positive integer $n=\prod_p p^{a_p}$, let $d_0(n)=\prod_{a_p>0}a_p$, with $d_0(1)=1$. Erdős [1, Theorem 1, p. 71] proved that this arithmetic function has infinitely many barriers. Separately, in the final paragraph of his paper, he asked about the densities of the fibers of the associated shift.

> Do the sets of positive integers $m$ with exactly $i$ positive integer solutions of $n+d_0(n)=m$ have natural densities $\beta_i$ with $\sum_{i\ge0}\beta_i=1$? Is $\beta_i>0$ for every $i\ge0$?
>
> [Erdős, final paragraph, p. 80 (1979)](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=10) [1] (paraphrased).

We prove all three assertions, including positivity for $i=0$. No assertion about barriers or the analogous shifts with other arithmetic functions is made. Write
$$
R(m)=\#\{n\ge1:n+d_0(n)=m\},\qquad
 \beta_i(X)=\frac1X\#\{1\le m\le X:R(m)=i\}.
$$
All such preimages satisfy $n<m$ since $d_0(n)>0$. The key observation is that even though $d_0(n)$ is unbounded, its moments are uniformly bounded on initial intervals. This allows finite congruence arguments to control the entire fiber, including arbitrarily distant preimages.

**Theorem 1.** For every integer $i\ge0$, the limit $\beta_i=\lim_{X\to\infty}\beta_i(X)$ exists and is strictly positive. Moreover,
$$
\sum_{i\ge0}\beta_i=1,\qquad \sum_{i\ge0}i\beta_i=1,
 \qquad \lim_{X\to\infty}\frac1X\sum_{m\le X}R(m)^s
        =\sum_{i\ge0}i^s\beta_i<\infty\quad(s\ge0),
$$
where $s$ ranges over the nonnegative integers and zeroth powers are interpreted as one. For each fixed $K\ge0$, the vector $(d_0(m-1),\ldots,d_0(m-K))$ for $m>K$ also has a joint limiting distribution on the positive integer vectors.

**Proof.** *Uniform moments.* Write $f(a)=\max(1,a)$ and, for $s\ge0$, put $w_s(0)=1$ and $w_s(a)=f(a)^s-f(a-1)^s$ for $a\ge1$. Thus $w_s(1)=0$, $0\le w_s(a)\le a^s$ for $a\ge2$, and their partial sums telescope to $f(a)^s$. Set
$$
c_s=\sum_{j\ge0}(j+2)^s2^{-j},\qquad
 J_s=1+c_s,\qquad C_s=\exp\left(c_s\sum_{n\ge1}n^{-2}\right).
$$
These constants are finite. For positive $n$, $d_0(n)^s$ is the product over primes of the local sums $\sum_{a\le v_p(n)}w_s(a)$. On $1\le n\le X$ this is a finite product over $p\le X$, with a common sufficiently large exponent cap. Expanding it and counting multiples of the product of the selected prime powers gives
$$
\tag{1}
 \frac1X\sum_{n=1}^Xd_0(n)^s \le
 \prod_{p\le X}\left(\sum_{a\ge0}\frac{w_s(a)}{p^a}\right)
 \le C_s.
$$
Indeed each multiple count is at most $X$ divided by its modulus, and the local factor is at most $1+c_s/p^2\le\exp(c_s/p^2)$. The same product estimate bounds finite-prime, finite-exponent approximations. We will also use
$$
\tag{2}
 d_0(k)^3\le k^2,\qquad d_0(k)<k\quad(k>1).
$$
The first follows prime by prime from $a^3\le 4^a\le p^{2a}$ for $a\ge1$, the first inequality being checked at $a=1,2$ and then by induction using $(a+1)/a\le3/2$.

*Finite patterns and the limiting law.* Let $D_{P,B}(u)$ be the product over $p\le P$ of $f(v_p(u))$ with valuations capped at $B-1$, where $B\ge1$. Define the capped valuation for all integers by the largest $a<B$ such that $p^a$ divides $u$, so the function is periodic with period $\prod_{p\le P}p^B$. For $m>k$, it differs from $d_0(m-k)$ only if some prime $p>P$ satisfies $p^2\mid m-k$, or a prime $p\le P$ satisfies $p^B\mid m-k$. For $k$ fixed and $m\le X$, each such divisibility test on the positive difference affects at most $X$ divided by its modulus. Consequently the exceptional fraction is at most
$$
\tag{3}
 \sum_{n>P}n^{-2}+(P+1)2^{-B}.
$$
For a finite vector of $K$ offsets the bound is multiplied by $K$, and the exceptional $m\le K$ have proportion at most $K/X$. For any subset of the vector's value space, and even with an additional fixed periodic restriction on $m$, the capped event is periodic and has a limiting frequency (count complete periods and discard the last incomplete one). Choose first $P$ and then $B$ so that (3) is arbitrarily small. The actual event frequencies are then Cauchy as $X\to\infty$, hence converge. The individual limiting frequencies of the vector sum to one: boxes with coordinates at most $U$ omit, by (1), at most $K C_s/(U+1)^s+K/X$ of the sample for any $s\ge1$. Passing to the limit over finite boxes gives full mass, including the empty vector when $K=0$.

Every preimage corresponds to an offset $k=m-n$ satisfying $1\le k<m$ and $d_0(m-k)=k$. Let $R_K(m)$ count these matches with $k\le K$. A target $m\le X$ with a match at some $k>K$ is the image of a positive $n\le X$ with $d_0(n)>K$. Since each $n$ has only one shift target, its image has cardinality at most the number of such $n$. Thus
$$
\tag{4}
 \frac1X\#\{m\le X:R(m)\ne R_K(m)\}
          \le \frac{C_s}{(K+1)^s}\qquad(s\ge1).
$$
The frequency of $R_K=i$ has a limit by the finite pattern argument, up to the negligible $m\le K$. Letting $K$ grow in (4) proves that every $\beta_i(X)$ converges. Also $R>K$ requires a match at some offset larger than $K$. Its frequency has the same upper bound, which proves $\sum_{i\ge0}\beta_i=1$ by passing first to the limit over $X$ in the finite sum over $0\le i\le K$, then over $K$.

For $i\ge1$, $i^s\beta_i(X)\le C_{s+2}/i^2$ by the tail bound with cutoff $i-1$. The same holds for $\beta_i$, so summing over $i$ and applying the uniform summable bound (with $i=0$ treated separately) proves convergence of every fixed integer moment. To compute the mean, count all preimages of targets $m\le X$ in the opposite order:
$$
\sum_{m\le X}R(m)=\#\{1\le n\le X:n+d_0(n)\le X\}.
$$
The proportion of excluded $n$ is at most $K/X+C_s/(K+1)^s$, since either $n>X-K$ or $d_0(n)>K$. Consequently the empirical mean tends to one, and so does the first moment of the limiting law.

*Moments under congruence restrictions.* To establish strict positivity, we need estimates uniform even on a very sparse progression. Let $E$ be given by a finite list of residues $m\equiv r_p\pmod{p^{L_p}}$ at distinct primes, with $L_p\ge1$. Its density is $\rho=\prod_{p}p^{-L_p}>0$, by the Chinese remainder theorem (the product here is over the assigned primes). For an unassigned prime use $L_p=0$. Conditional on $E$, the relative limiting frequency of $p^a\mid m-k$ is zero when the residues disagree modulo $p^{\min(a,L_p)}$, and $p^{-\max(a-L_p,0)}$ otherwise. This follows by intersecting the two residue classes; simultaneous intersections at distinct primes factor by the Chinese remainder theorem.

Expand a capped local moment into the weights $w_s(a)$. For an unassigned prime its relative average is at most $1+c_s/p^2$. At any assigned prime the relative average is bounded by
$$
\tag{5}
 \sum_{a\le L_p}w_s(a)+\sum_{j\ge1}w_s(L_p+j)p^{-j}
 \le J_s L_p^s.
$$
Here the first sum is $L_p^s$, and $(L_p+j)^s\le L_p^s(j+2)^s$ since $L_p\ge1$. The bounds hold for any cap, even below $L_p$. If the assigned residue is zero and $v_p(k)<L_p$, only the terms with $a\le v_p(k)$ are compatible, so the bound improves to $f(v_p(k))^s$. For a zero residue with $v_p(k)\ge L_p$, (5) is at most $J_s f(v_p(k))^s$.

Because the cap moment is a finite sum of products of divisibility indicators, its limiting mean relative to $E$ is exactly the product of the corresponding local averages. No assumption of independence of infinitely many conditions is needed. Write $\gamma_k$ for the limiting frequency of $E\cap\{m>k:d_0(m-k)=k\}$, which exists by the finite pattern argument. The average of the indicator of a match is at most $k^{-s}$ times the capped $s$-moment, except on the cap-error set. Bound the mean by the product just described, then send $P,B$ to infinity using (3), with $E$ held fixed. This gives bounds for $\gamma_k$ from the same local moment estimates multiplied by $\rho/k^s$.

*Prescribing a fiber size.* Fix the desired $i$. For $i\ge1$, choose $i-1$ distinct primes in a finite set $H$; for $i=0$, take $H=\{1\}$. Put $b_h=h$ for $h>1$ and $b_1=2$. Define the constant
$$
B_0=C_6 J_6^{|H|}\prod_{h\in H}(b_h+1)^6,
$$
which depends on $H$ but not on the congruence moduli. Choose an integer $R_0\ge2$ with $h\le R_0$ for every $h\in H$, so large that $B_0\sum_{k>R_0}k^{-2}\le1/8$. Next choose $P\ge R_0$ with $(R_0+1)\sum_{n>P}n^{-2}\le1/8$. For each $h\in H$ take a different prime $q_h>P$. Define $E$ by
$$
\begin{split}
 m&\equiv0\pmod{p^A}\qquad(p\le P),\\
 m&\equiv h+q_h^{b_h}\pmod{q_h^{b_h+1}}\qquad(h\in H),
 \end{split}
$$
where the first line ranges over primes and the exponent $A$ will be fixed below. These prescriptions are compatible because their moduli are powers of distinct primes. Only their density $\rho$ and the estimates in (5) matter.

For $m>R_0$ in $E$ and $1\le k\le R_0<2^A$, the valuations at $p\le P$ in $m-k$ are precisely those in $k$. Each $q_h$ has valuation $b_h$ at $k=h$ and zero otherwise, since $q_h>R_0$. If no unassigned prime square divides any of these differences, we obtain
$$
d_0(m-k)=\begin{cases}b_k d_0(k),&k\in H,\\ d_0(k),&k\notin H.\end{cases}
$$
An unassigned prime has exponent at most one, so contributes the factor one. For $h>1$ in $H$ we have $d_0(h)=1$ and $b_h=h$, so that exactly these selected offsets match, as does offset one when $1\notin H$. If $i=0$, offset one is suppressed by $b_1=2$, and no other offset matches because of (2). Thus there are exactly $i$ matches up to $R_0$. The upper limiting fraction in $E$ where an unassigned prime square divides one of these differences is at most $\rho R_0\sum_{p>P}p^{-2}\le\rho/8$. To justify the infinite union, restrict first to finitely many unassigned primes $p\le Q$, each with relative density $p^{-2}$ by the Chinese remainder theorem. The remaining exceptional fraction, without conditioning, is at most $R_0\sum_{n>Q}n^{-2}$ by counting multiples of squares. Let $Q\to\infty$ after fixing $E$.

It remains to exclude every later match. Let $N$ be the number of primes at most $P$. The preceding conditional moment estimates with $s=6$ give
$$
\tag{6}
 \gamma_k\le
 \begin{cases}
 \rho B_0 k^{-2},& k<2^A,\\
 \rho B_0 J_6^N k^{-2},& k\ge2^A.
 \end{cases}
$$
In fact the private prime factors cost at most $J_6^{|H|}\prod_h(b_h+1)^6$ by (5), unassigned ones at most $C_6$, and the zero-residue small prime factors at most $d_0(k)^6$ if $k<2^A$, or $J_6^N d_0(k)^6$ in general. By (2), division by $k^6$ gives (6). The constants do not contain $A$ or the private primes. Choose $M\ge R_0$ with $B_0J_6^N\sum_{k>M}k^{-2}\le1/8$, and now set $A=M+1$. Then $M<2^A$, so for every finite $T\ge M$ the sum of the joint limiting frequencies for $R_0<k\le T$ is at most $\rho/4$, by the two tail choices.

The event $E$ is now fixed and $\rho>0$. Choose $T\ge M$ so large that the unconditional bound in (4) with $K=T$ is at most $\rho/8$. Among $m$ in $E$, except for the negligible $m\le R_0$, discard the initial unassigned-square failures, the matches with $R_0<k\le T$, and all later matches. Their upper limiting fractions are at most $\rho/4$, $\rho/4$ and $\rho/8$, respectively, using the initial bound above with room to spare, the finite sum in (6), and (4). All remaining targets have exactly $i$ preimages. Taking limits gives $\beta_i\ge3\rho/8>0$. This last use of the unconditional tail is important: an infinite sum of separate limiting frequencies alone would not justify discarding all late matches. The theorem follows. ∎

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/186ea5612044a5f86ba676c88e9f595fdd7e77ab/results/number-theory/erdos-exponent-product-shift-fiber-densities/lean) verifies the literal exponent product on positive integers, the exact finite cardinalities of all fibers and their natural densities, total mass one, strict positivity for every multiplicity including zero, and the stated moment and finite-vector laws. Its deterministic proof uses finite periodic averages, the Chinese remainder theorem, finite unions and uniform tails as above, not an auxiliary infinite profinite probability space. No external theorem hypotheses are imposed. Sixteen modules were independently replayed using Lean 4.33.1 with Mathlib.

## AI Usage

OpenAI Dot developed the moment estimates and congruence construction. During formalization the original profinite argument was replaced by the finite periodic averages, with separate cutoffs for the first offset range and the assigned primes. This also removes the need for a prime-counting estimate.

## AI Reviewers

Separate AI review checked the source question, actual fibers, conditional moment bounds, exact order of parameters, finite approximations and tails, and independently replayed all sixteen Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/erdos-exponent-product-shift-fiber-densities/note.pdf) gave a profinite proof of the same original conclusions and companion laws. This revision presents the verified deterministic proof and makes the convergence and tail arguments explicit.

## References
[1] Paul Erdős. Some unconventional problems in number theory. *Acta Mathematica Academiae Scientiarum Hungaricae*, 33(1–2):71–80, 1979. [doi:10.1007/BF01903382](https://doi.org/10.1007/BF01903382).
