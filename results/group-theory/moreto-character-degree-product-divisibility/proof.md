# Character-degree products in symmetric and alternating groups (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original questions

Moretó's [2006 paper](https://www.uv.es/777Bx84IiIlPQ%3D%3D/34.pdf#page=5), author manuscript p. 5 after Lemma 2.5, asks whether there is a fixed number $C$ of irreducible character degrees of an alternating group whose product is a multiple of the group order, particularly whether $C=4$ works. Moretó's [2007 survey](https://ddd.uab.cat/pub/pubmat/pubmat_a2007vEXTRA/pubmat_a2007vextrap181.pdf#page=7), p. 187, Question 3.2, asks whether a constant $c$ suffices for symmetric groups:

> Does there exist a constant $c$ such that for every integer $n$ there exist $\chi_1,\ldots,\chi_c\in\operatorname{Irr}(S_n)$ with $\chi_1(1)\cdots\chi_c(1)/n!$ an integer?

In his [2022 survey](https://arxiv.org/pdf/2209.09221v1#page=14), p. 14, Question 9.3 (published 2023), he asks:

> Let $G$ be a finite group. Do there exist $\chi_1,\chi_2,\chi_3\in\operatorname{Irr}(G)$ such that $|G:F(G)|$ divides $\chi_1(1)\chi_2(1)\chi_3(1)$?

Here $F(G)$ is the Fitting subgroup. These questions require simultaneous divisibility by the full prime valuations, not merely coverage of the prime divisors.

## Theorem

Let $\mu(G)$ be the least number of ordinary complex irreducible character degrees, allowing repeated factors, whose product is divisible by $|G|$, and put $\mu(G)=\infty$ when no such product exists. There are absolute constants $C>0$ and $n_0$ such that for every $n\ge n_0$,

$$
\min\{\mu(S_n),\mu(A_n)\}\ge C\frac{n^{1/4}}{(\log n)^2}.
$$

In particular no fixed number of factors suffices. Since $A_n$ is simple for $n\ge5$, $F(A_n)=1$. The theorem gives a quantitative strengthening of all three negative answers; the qualitative obstruction already follows from the earlier core results, as explained in Section 4. We do not rely on the trivial small exceptions $S_2$ and $S_3$, where divisibility by the full group order is already impossible.

Both minima are finite for $n\ge15$: [Barry–Ward (2005)](https://doi.org/10.1016/j.jalgebra.2005.04.028) constructed an irreducible $S_n$ character restricting irreducibly to $A_n$ whose degree is divisible by every prime at most $n$. Enough repetitions supply all prime valuations. This prime-support theorem is distinct from the present obstruction.

## 1. Beta sets and degree valuations

For a partition $\lambda=(\lambda_1,\lambda_2,\ldots)$ of $n$, with trailing zeroes, write $\lambda'$ for its conjugate and define

$$
B=\{\lambda_i-i:i\ge1\}, \qquad B_0=\{-1,-2,\ldots\},\qquad f(k)=\mathbf1_B(k)-\mathbf1_{B_0}(k).
$$

The discrepancy has finite support in $[-n,n-1]$. It is nonnegative for $k\ge0$ and nonpositive for $k<0$. Comparing the first $T\ge n$ elements of the two decreasing beta sets gives the exact balance and energy

$$
\sum_k f(k)=0,\quad \sum_k kf(k)=\sum_k |k|\,|f(k)|=n,\quad f(k)^2=|f(k)|.
\tag{1}
$$

Conversely a finite balanced modification of $B_0$ is the beta set of a unique partition: its decreasing enumeration $b_i$ has $b_i=-i$ eventually, so $b_i+i$ is weakly decreasing to zero and nonnegative.

The complementary gaps are $\gamma_j=j-1-\lambda_j'$ for $j\ge1$. Indeed the difference $(\lambda_i-i)-\gamma_j=\lambda_i-j+\lambda_j'-i+1$ is positive at a cell of the diagram and negative otherwise. The first $T\ge n$ beta numbers and gaps form disjoint sets that together exhaust $[-T,T-1]$; the tails cover the integers outside it. Thus the hooks correspond to occupied-gap pairs $b>g$, with length $b-g$.

For $m\ge1$ define the residue charges

$$
c_{m,r}=\sum_{k\equiv r\pmod m}f(k),\qquad 0\le r<m,\qquad \sum_r c_{m,r}=0.
$$

On a residue class move a bead at $k$ down to a hole at $k-m$ whenever possible. Each move preserves the charges, decreases the size by $m$ by (1), and decreases by one the number of inversions on that runner. Termination follows from nonnegativity of the size. The final occupied positions are exactly $r+mj$ with $j<c_{m,r}$, so the resulting $m$-core $K_m(\lambda)$ is unique. Its size, denoted $k_m$, is given by the signed arithmetic-progression sum

$$
k_m=\sum_r\left(rc_{m,r}+\frac m2c_{m,r}(c_{m,r}-1)\right)
=\frac m2\sum_r c_{m,r}^2+\sum_r rc_{m,r}.
\tag{2}
$$

This holds also for negative charges. The number $H_m$ of hooks divisible by $m$ is the number of same-runner inversions of the original set, hence

$$
H_m=\frac{n-k_m}{m}.
\tag{3}
$$

In particular $0\le k_m\le n$ and $k_m\equiv n\bmod m$. If $m\mid M$, sliding beads by $M$ preserves the $m$-charges, so $K_m(K_M(\lambda))=K_m(\lambda)$ and $k_m\le k_M$.

By the [hook-length formula](https://doi.org/10.4153/CJM-1954-030-1), the degree is $d_\lambda=n!/\prod_h h$, where the product runs over hooks. Counting powers of a prime $p$ with (3) gives

$$
v_p(d_\lambda)
 =\sum_{j\ge1}\left(\left\lfloor n/p^j\right\rfloor-H_{p^j}\right)
 =\sum_{j\ge1}\frac{k_{p^j}-(n\bmod p^j)}{p^j}.
\tag{4}
$$

All summands are nonnegative, and vanish when $p^j>n$. Using the nesting property for the first $J$ terms and $k_m\le n$ for the tail gives

$$
(p-1)v_p(d_\lambda)\le k_{p^J}+n/p^J \qquad(J\ge1).
\tag{5}
$$

Keeping just the first term and bounding the remaining geometric series instead gives

$$
p v_p(d_\lambda)\le k_p+n/(p-1).
\tag{6}
$$

## 2. A simultaneous bound at growing prime moduli

Put $Q=\lfloor n^{1/4}\rfloor$ and let $\mathcal P$ be the primes $Q/2<p\le Q$. For large $n$ these primes are odd. On the circle $\mathbb R/\mathbb Z$ use

$$
\mathcal A=\{a/p:p\in\mathcal P,\ 1\le a\le p-1\},\qquad T(\alpha)=\sum_k f(k)e^{2\pi i k\alpha}.
$$

The fractions are reduced and distinct; their circular spacing is at least $Q^{-2}$, including across zero. For fixed $p$, the values $T(a/p)$ are the finite Fourier transform of $(c_{p,r})_r$, and $T(0)=0$ by (1). Parseval therefore gives

$$
\sum_{\alpha\in\mathcal A}|T(\alpha)|^2=\sum_{p\in\mathcal P}p\sum_{r=0}^{p-1} c_{p,r}^2.
\tag{7}
$$

Use the classical additive large sieve of [Montgomery–Vaughan (1973), Theorem 1, Eq. (1.4), p. 119](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1). For frequencies separated modulo one by $\delta$, any interval $I$ of $L$ consecutive integers satisfies

$$
\sum_{\alpha\in\mathcal A}\left|\sum_{k\in I}u_ke^{2\pi i k\alpha}\right|^2
\le (L+\delta^{-1})\sum_{k\in I}|u_k|^2.
$$

Here $\delta^{-1}=Q^2$. To use the weighted energy (1), let $L_0=\lceil\sqrt n\rceil$ and split $f$ into its central part on $[-L_0,L_0]$ and its parts on the positive and negative shells $2^jL_0<|k|\le2^{j+1}L_0$ for $j\ge0$, restricted to the support of $f$. There are $O(\log n)$ nonempty interval pieces.

For the center, $Q^2\le L_0$ and $f(k)^2\le1$, so the squared transform norm is at most $(2L_0+1+Q^2)(2L_0+1)=O(n)$. For a shell on either side beginning at $U=2^jL_0$, the interval length is at most $U$ and $Q^2\le U$. Put $E=\sum_{\mathrm{shell}}|k|\,|f(k)|$. Since $\sum_{\mathrm{shell}}f(k)^2\le E/U$, its squared transform norm is at most $2E$. All shell energies sum to at most $n$.

The triangle inequality followed by Cauchy–Schwarz over the $O(\log n)$ pieces now yields the uniform estimate

$$
\sum_{\alpha\in\mathcal A}|T(\alpha)|^2
\le O(\log n)\left(O(n)+2\sum_{\mathrm{shells}}E\right)
=O(n\log n).
\tag{8}
$$

For any modulus define the mean-zero runner statistic

$$
D_m(r)=mc_{m,r}+r-\frac{m-1}{2}.
$$

Formula (2) gives exactly

$$
\frac1m\sum_r D_m(r)^2=2k_m+\frac{m^2-1}{12}.
\tag{9}
$$

Using $(pc+h)^2\le 2p^2c^2+2h^2$, with $h=r-(p-1)/2$, yields

$$
k_p\le p\sum_r c_{p,r}^2+\frac{p^2-1}{24}.
$$

Summing by (7)–(8), and noting $\sum_{p\in\mathcal P}p^2\le Q^3$, gives $\sum_{p\in\mathcal P}k_p=O(n\log n)$. From (6) and $\sum_{p\in\mathcal P}1/(p-1)=O(1)$, every partition satisfies

$$
\sum_{p\in\mathcal P}p\,v_p(d_\lambda)\le C_1n\log n
\tag{10}
$$

for an absolute constant $C_1$.

## 3. Products of degrees

If $c$ degrees of $S_n$ have a product divisible by $n!$, summing (10) gives

$$
cC_1n\log n
\ge\sum_{p\in\mathcal P}p\,v_p(n!)
\ge\sum_{p\in\mathcal P}p\lfloor n/p\rfloor
\ge|\mathcal P|(n-Q).
$$

By the prime number theorem, $|\mathcal P|=\pi(Q)-\pi(Q/2)\asymp Q/\log Q$. Since $Q=o(n)$, this forces $c\gg n^{1/4}/(\log n)^2$.

For each $\psi\in\operatorname{Irr}(A_n)$, ordinary index-two Clifford theory gives $\chi\in\operatorname{Irr}(S_n)$ with $\chi(1)=\psi(1)$ or $2\psi(1)$. If $\psi$ is invariant under $S_n$, it extends because the quotient is cyclic; otherwise its induced character is irreducible. Thus all odd-prime valuations are preserved. Since $|A_n|=n!/2$ and all $p\in\mathcal P$ are odd, the same lower bound applies. This proves the theorem.

## 4. An elementary qualitative argument and earlier core inequalities

For pairwise coprime moduli $m_1,\ldots,m_s\ge2$ set $M=\prod_i m_i$ and take $R$ uniform modulo $M$ in $\{0,\ldots,M-1\}$. If $m\mid M$, conditioning on $R\equiv r\bmod m$ gives

$$
\mathbb E[D_M(R)\mid R\bmod m]=D_m(R\bmod m).
$$

Indeed the $M$-runner charges in this residue sum to $c_{m,r}$, so the mean of $Mc_{M,R}$ is $mc_{m,r}$; the mean representative is $r+(M-m)/2$. The zero-mean functions of the individual residues modulo $m_i$ lie in orthogonal subspaces by the Chinese remainder theorem. Bessel's inequality and (9) give

$$
\sum_i k_{m_i}
\le k_M+\frac{M^2-1-\sum_i(m_i^2-1)}{24}
\le n+\frac{M^2-1}{24}.
\tag{11}
$$

This has a direct antecedent in [Fayers (2014), Theorem 4.2 and Proposition 5.1](https://arxiv.org/pdf/1308.3669v2#page=10), [Olsson (2009), Theorem 1](https://arxiv.org/abs/0801.4884), and [Olsson–Stanton (2007), Theorem 4.1](https://doi.org/10.1007/s00010-006-2867-1). In fact Fayers's $s$-weight inequality gives $k_t-k_s(K_t(\lambda))\le n-k_s$ for coprime $s,t$; Olsson's theorem makes $K_s(K_t(\lambda))$ a simultaneous $(s,t)$-core, whose size is at most $(s^2-1)(t^2-1)/24$ by Olsson–Stanton. Apply these results to $K_{st}(\lambda)$, whose $s$- and $t$-cores are unchanged by nesting. The resulting bound is $k_s+k_t\le k_{st}+(s^2-1)(t^2-1)/24$. Iteration yields (11) by telescoping. The conditional-expectation argument is an alternative proof of the earlier inequality.

For any fixed $c\ge1$, take $c+1$ distinct odd primes $P$ and choose a fixed $J$ with $\sum_{p\in P}p^{-J}<1/(2c)$. Use (11) for $m_p=p^J$ and $M=\prod_{p\in P}p^J$, fixed independently of $n$. By (5), every degree satisfies

$$
\sum_{p\in P}(p-1)v_p(d_\lambda)\le n\left(1+\sum_{p\in P}p^{-J}\right)+\frac{M^2-1}{24}.
$$

Thus $c$ factors supply at most $(c+1/2)n+O(1)$ in this weighted sum, whereas Legendre's formula demands

$$
\sum_{p\in P}(p-1)v_p(n!)=\sum_{p\in P}(n-s_p(n))
=(c+1)n-O_P(\log n),
$$

where $s_p(n)$ is the base-$p$ digit sum. This is impossible for all sufficiently large $n$, and the same index-two argument applies to $A_n$. Thus full qualitative divergence is a direct consequence of the earlier core results and the classical valuation estimates. For instance, one can also use (6) directly with $c+1$ sufficiently large fixed odd primes $P$ satisfying $\sum_{p\in P}1/(p-1)<1/(2c)$ and apply (11) at the prime moduli themselves: $c$ factors supply at most $(c+1/2)n+O_P(1)$ in the sum weighted by $p$, whereas $\sum_{p\in P}p\,v_p(n!)\ge(c+1)n-\sum_{p\in P}p$. We distinguish this prior implication from an explicit earlier publication of the negative answers, which we have not identified. The substantive new estimate is the growing-prime bound (10), which gives the polynomial lower bound of the theorem.

## Related work and scope

The abacus identities, fixed-core inequality and additive large sieve are classical. [Bessenrodt–Malle–Olsson (2006)](https://doi.org/10.1112/S0024610705022556) use several block cores to distinguish character labels. [Fayers (2023)](https://arxiv.org/abs/2011.08643) treats the minimum size of a partition with two prescribed cores. Those questions differ from the uniform sum over growing prime moduli used here. Our proof applies the sieve to the exact weighted-energy discrepancy and derives a simultaneous valuation budget.

The earlier positive results for other finite simple groups and solvable groups are due to [Moretó (2006)](https://doi.org/10.1016/j.jalgebra.2005.10.017) and [Moretó–Wolf (2004)](https://doi.org/10.1016/S0001-8708(03)00093-8). The refinements of [Yang (2018)](https://doi.org/10.1007/s00605-017-1057-7) and [Yang (2022)](https://doi.org/10.5802/crmath.301) concern aggregate numbers of prime factors counted with multiplicity rather than the divisibility of individual products. [McCarthy–Yang (2019)](https://doi.org/10.1080/00927872.2019.1612419) refute Moretó's 2007 Question 3.3, a different problem. The theorem does not assert an optimal growth rate, or refute the numerical inequality $|G:F(G)|\le b(G)^3$ for the largest irreducible degree $b(G)$.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

Two independent OpenAI Dot researchers separately checked the mathematical argument, the exact source questions and the related literature within the stated scope. The second check was performed without access to the first review's verdict. No formalization or human review is claimed.
