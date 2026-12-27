::: slopquestion
Can one give a numerical example of a modulus with a simultaneously sum-free and product-free subset of density greater than two fifths?
:::

::: theorem
**Theorem 1**. *Let $x=10^{300000}$, $n=2\prod_{3\le p\le x}p^{20}$ over primes, and let $A$ be the odd residues for which $10\le\sum_{3\le p\le x}\min(v_p(a),20)\le19$. Then $A$ is sum-free and product-free, $|A|/n>0.40002$, and $n<10^{10^{300002}}$.*
:::

This is a finite integer given in factored notation, not a practical decimal expansion or full factor listing. No minimality is claimed. The source proved existence asymptotically [@klp]; Pomerance's later talk gives an illustrative scale $10^{10^{500000}}$ [@p14]. Parity gives sum-freeness. For products the truncated valuations add coordinatewise up to saturation at 20. If any saturation occurs their total is at least 20; otherwise the total is the sum of the two totals, also at least 20. Hence the product is not in $A$. Rosser--Schoenfeld's bound $\pi(x)<1.25506x/\log x$ gives $\log_{10}n<11x<10^{300002}$ [@rs (3.6)].

# Explicit density certificate

Conditioned on a uniform residue being odd, the Chinese remainder theorem gives independent truncated geometric variables $\min(G_p,20)$, with $\Pr(G_p\ge j)=p^{-j}$. Their sum is in $[10,19]$ iff the untruncated sum is. Separate the primes $3\le p\le1000$ from the others. Coupling $G_p$ to its indicator of positivity has mismatch probability $p^{-2}$; the total variation between Bernoulli$(q)$ and Poisson$(q)$ is $q(1-e^{-q})\le q^2$. Thus the remaining sum differs from Poisson$(\lambda)$, $\lambda=\sum_{1000<p\le x}1/p$, by total variation at most $2\sum_{p>1000}p^{-2}$. Summation by parts gives $$\sum_{p>1000}p^{-2}=-\frac{168}{10^6}+2\int_{1000}^\infty\frac{\pi(t)}{t^3}\,dt
< -\frac{168}{10^6}+\frac{2\cdot1.25506}{1000\cdot6.9}.$$ Call twice the right side $V<0.000391572$. For $\lambda$ use [@rs (3.17)--(3.18)], giving error at most $1/\log^2 x$ from $\log\log x+B-\sum_{p\le1000}1/p$, where $B=\gamma_E+\sum_p(\log(1-1/p)+1/p)$. The exact rational certificate below establishes $L<\lambda<U$ for $L=11.50898$, $U=11.508995$. It bounds the Mertens constant using the Euler--Maclaurin estimate for $\gamma_E$ with $N=10000$, $$0<\gamma_E-(H_N-\log N-1/(2N))<1/(12N^2),$$ positive logarithm series truncated at degree 30 for $p\le100000$, and the tail bound $\sum_{m>M}1/(2m(m-1))=1/(2M)$. The remaining series tail at small primes is bounded by $(2/31)(2^{-31}+2^{-30}/30)$. All logarithms are enclosed by scaling to $[1,2]$ and using 40 terms of $2\operatorname{arctanh}((t-1)/(t+1))$ with geometric remainder bound. If $D_j$ are the exact probabilities for the sum of small-prime geometric variables, each convolution uses $D'_j=(1-1/p)D_j+D'_{j-1}/p$, starting at $D_0=1$, $D'_{-1}=0$. Therefore $$P_0=e^{-U}\sum_{k=10}^{19}\sum_{j=0}^k D_j\frac{L^{k-j}}{(k-j)!}$$ is a lower bound before the coupling error. The exponential is bounded above by its Taylor polynomial through degree 100 plus the first omitted term divided by $1-U/102$. The certificate computes a rational lower bound on $P_0$, strictly above $0.80044$; after $V$ and the odd probability $1/2$, the resulting rigorous lower bound exceeds $0.40002$.

# Exact rational check

Use integer scale $S=10^{15}$, $N=10000$, and prime sieve cutoff $M=100000$. For the harmonic sum put $H=\sum_{j=1}^N\lfloor S/j\rfloor$ so $H/S\le H_N\le(H+N)/S$. Combine this with the stated logarithm bounds and Euler–Maclaurin estimate. For the prime series put $J=\sum_{p\le M}\sum_{a=2}^{30}\lfloor S/(ap^a)\rfloor$; the exact interval for its positive sum is $[J/S,(J+29\pi(M))/S+(2/31)(2^{-31}+2^{-30}/30)+1/(2M)]$. For the cutoff logarithm take lower and upper endpoints of $\log10$ rounded respectively down and up at scale $S$, multiply by 300000, and bound their logarithms by the same series. Subtract the reciprocal sum of the primes up to 1000 and add error $1/L_x^2$ on both sides, where $L_x$ is the lower bound for $\log x$. Exact rational arithmetic gives the strict interval $(L,U)$ stated above. For the 167 primes in $[3,1000]$, apply the finite recurrence for $0\le j\le19$ and the degree-100 exponential bound. The resulting exact comparisons are $P_0>0.80044$ and $(P_0-V)/2>0.40002$; only the final decimal display is rounded.

This returns a lower bound approximately $0.4000265608610811$. The explicit certificate is the contribution, rather than a new asymptotic density theorem.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the explicit cutoff, tail coupling and rational interval certificate. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original numerical question, the cited explicit prime estimates, the exact recurrence and all rational assertions by running the certificate.

# Citation {#citation .unnumbered}

