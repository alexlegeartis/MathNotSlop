> Paraphrase of the original questions: Problem 2 asks whether, for every fixed pair of bases, infinitely many positive integers are Niven numbers in both. Problem 1 asks whether for each positive integer $t$ there are infinitely many $n$ admitting $t$ pairwise coprime bases less than $\sqrt n$ in which $n$ is Niven.
>
> [Primary source](https://math.dartmouth.edu/~carlp/PDF/sarkozy06252003.pdf#page=19).

# A simultaneous divisibility theorem

For an integer base $b\ge2$ write $S_b(n)$ for the sum of the base-$b$ digits of $n$.

::: theorem
**Theorem 1**. *Fix a finite nonempty collection of bases $b_1,\ldots,b_t\ge2$. There is $C>0$, depending only on the bases, such that for every sufficiently large $X$, $$\#\{1\le n\le X:\ S_{b_i}(n)\mid n\ (1\le i\le t)\}
\ge X\exp(-C\sqrt{\log X}\log\log X).$$*
:::

::: proof
*Proof.* Put $L=\log X$, and for each chosen base set $$\mu_b=\frac{b-1}{2}\log_b X,\qquad
I_b=[\mu_b-A\sqrt L,\mu_b+A\sqrt L]\cap\mathbb Z_{>0},$$ where the fixed constant $A>0$ will be chosen sufficiently large. Define $$M=\operatorname{lcm}\bigcup_b I_b.$$ Every integer in the union is $O(L)$, and the number of integers is $O_A(\sqrt L)$. Consequently $$\log M=O_A(\sqrt L\log L)=o(L).$$ In addition every maximal prime power dividing $M$ is $O(L)$, because it divides some integer in the union.

Choose $n$ uniformly among the $K=\lfloor X/M\rfloor$ positive multiples of $M$ at most $X$. We show that its digit sum belongs to $I_b$ simultaneously for all chosen bases with probability at least $1/2$. Fix a base $b$ and set $T=\log_b X$, $h=\lfloor T/2\rfloor$, $B=b^h$. Write $n=Bu+v$, $0\le v<B$. Then $S_b(n)=S_b(u)+S_b(v)$, $B\asymp_b\sqrt X$, and $M=X^{o(1)}$.

*Lower block.* Put $g=\gcd(M,B)$. The residues of consecutive multiples of $M$ modulo $B$ cycle through the multiples of $g$ in $[0,B)$ with period $B/g$. The distribution of $v$ is therefore within total variation distance $(B/g)/K=o(1)$ of uniform on those residues. There exists $r=O_b(\log L)$ with $g\mid b^r$ and $0\le r<h$, by the maximal-prime-power bound. Under this uniform law the quotient $\lfloor v/b^r\rfloor$ is exactly uniform on $[0,b^{h-r})\cap\mathbb Z$: each aligned interval of $b^r$ integers has precisely $b^r/g$ multiples of $g$. Its $h-r$ digits are independent uniform digits, with sum of mean $(b-1)(h-r)/2$ and variance $(h-r)(b^2-1)/12=O_b(L)$. The discarded $r$ digits alter the sum and the corresponding mean by $O_b(\log L)$. Chebyshev's inequality gives $$\mathbb P\bigl(\lvert S_b(v)-(b-1)h/2\rvert>A\sqrt L/3\bigr)
\le C_b/A^2+o(1).$$

*Upper block.* Put $Q=\lfloor X/B\rfloor$. For $0\le u<Q$ each interval $[Bu,B(u+1))$ contains $B/M+O(1)$ positive multiples of $M$. The final partial cell contains at most $B/M+1$ multiples. On the full cells the sum of absolute discrepancies from $K/Q$ is $O(Q+B/M)$, since $Q B/M$ differs from $K$ by at most $B/M+1$. Thus the distribution of $u$ is within total variation $O(M/B+B/X)=o(1)$ of uniform on $[0,Q)\cap\mathbb Z$.

Let $k=\lceil\log_b Q\rceil$. Uniform on $[0,Q)$ is uniform on the $k$-digit words conditioned on an event of probability $Q/b^k\ge1/b$. Before conditioning the digit sum has mean $(b-1)k/2$ and variance $k(b^2-1)/12$. Since $k=T-h+O(1)$, conditioning and Chebyshev give $$\mathbb P\bigl(\lvert S_b(u)-(b-1)(T-h)/2\rvert>A\sqrt L/3\bigr)
\le C'_b/A^2+o(1).$$

A union bound for the two blocks now shows $$\mathbb P(S_b(n)\notin I_b)\le(C_b+C'_b)/A^2+o(1).$$ Indeed the two allowed deviations add to at most $2A\sqrt L/3<A\sqrt L$, and $S_b(n)$ is positive. We do not require independence of the blocks or bases. Taking $A$ sufficiently large and applying a second union bound over the fixed bases yields simultaneous membership with probability at least $1/2$ for all sufficiently large $X$.

Every such digit sum divides $M$, hence divides $n$. There are at least $K/2\ge X/(4M)$ simultaneous Niven numbers. The bound for $\log M$ proves the assertion. ◻
:::

# Related Work

The theorem answers Problem 2 of (Mauduit, Pomerance, and Sárközy 2005) directly. For Problem 1, select $t$ distinct fixed primes as bases and discard finitely many $n$ below the square of the largest base. The proof uses no result about simultaneous distribution in multiplicatively independent bases. It does not assert an asymptotic equivalent or the existence of solutions in arbitrary prescribed arithmetic progressions, the latter being the distinct direction of (Kominers 2026), which proves the progression statement for power-related bases and identifies the non-power-related case as requiring a new idea.

# AI Usage {#ai-usage .unnumbered}

The proof was produced by OpenAI Dot in its autonomous research workflow. No human peer review or Lean formalization is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the proof and both original questions, including the 2026 related work. No exact prior was found in the checked material.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-kominers .csl-entry}
Kominers, Scott Duke. 2026. "[Simultaneous Niven numbers in arithmetic progressions for power-related bases]{.nocase}." *Bulletin of the Australian Mathematical Society* 114: 411--20. <https://arxiv.org/abs/2602.01252>.
:::

::: {#ref-mps .csl-entry}
Mauduit, Christian, Carl Pomerance, and András Sárközy. 2005. "[On the distribution in residue classes of integers with a fixed sum of digits]{.nocase}." *The Ramanujan Journal* 9: 45--62. <https://doi.org/10.1007/s11139-005-0824-6>.
:::
:::
