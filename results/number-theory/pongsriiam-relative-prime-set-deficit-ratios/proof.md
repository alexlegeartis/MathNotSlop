# Pongsriiam 2013 Comment 3.3: quantitative refinements of four deficit quantities
Alexey Kravatskiy

Research led by OpenAI Dot.

Primary Prapanpong Pongsriiam, Relatively Prime Sets, Divisor Sums, and Partial Sums, JIS 16 (2013), Article 13.9.1, p. 9 Comment 3.3, https://cs.uwaterloo.ca/journals/JIS/VOL16/Pongsriiam/pong2.pdf#page=9 (visually verified); arXiv:1306.4891. The source asks about upper/lower limits of (2^n-D(n))/(2^n-Phi(n)) and both partial sums of this ratio and reciprocal. Corollary 9 identifies D(n) as count of nonempty subsets A of [n] with gcd(A)|n. Phi(n) counts nonempty subsets with gcd(A∪{n})=1.

## Theorem
Write A(n)=2^n-D(n), B(n)=2^n-Phi(n); m(n) least positive integer not dividing n, p(n) least prime divisor for n≥2. Uniformly
log_2(A(n)/B(n))=n/m(n)-n/p(n)+O(log n).
In fact A(n)=2^floor(n/m(n))(1+o(1)) as n→∞, uniformly. The previously known liminf is 0 and limsup +∞; the ratio tends exponentially to 0 through evens and to ∞ through odds. Let S1(N)=∑A/B, S2(N)=∑B/A. As N→∞ both logarithms divided by N tend to 1/2. More sharply
log_2 S2(N)=N/2-(1+o(1))N/log N, where log is natural.
No multiplicative equivalent is claimed or explicitly requested.

## Proof
The deficits count the empty subset plus nonempty excluded subsets. All subsets of multiples of m are excluded from D, since m|gcd(A) would contradict gcd(A)|n; the empty subset also belongs to the deficit. Conversely every excluded nonempty subset has gcd d≥m and consists of multiples of d. The union bound gives
2^floor(n/m)≤A(n)≤1+n·2^floor(n/m).
Similarly B(n) is the union, with empty subset, of the families of subsets of multiples of primes dividing n, so 2^(n/p)≤B(n)≤1+n·2^(n/p). These inequalities work even if m>n (then A=1). The logarithmic estimate follows taking logs; n=1 yields A=B=1, handled separately. If n even, p=2,m≥3 ⇒ ratio≤(n+1)2^(-n/6). If n odd≥3, m=2,p≥3 ⇒ ratio≥2^(n/6-1)/(n+1). Both subsequences are infinite.
By definition lcm(1,...,m−1)|n, so ψ(m−1)≤log n. The prime number theorem ψ(x)∼x implies m≤(1+o(1))log n (also if m bounded). More sharply the family of multiples of m accounts for 2^floor(n/m) subsets exactly; outside it every excluded subset is composed of multiples of some d≥m+1. Hence A(n)≤2^floor(n/m)+n2^floor(n/(m+1)); relative error ≤2n·2^{-n/[m(m+1)]}→0 uniformly.
For S1, A(n)≤(n+1)2^{n/2}, B(n)≥1, so S1≤N(N+1)2^{N/2}. At largest prime q≤N, q/N→1 by PNT, B(q)=2 (empty and singleton {q}), m(q)=2 for odd q. Thus S1≥2^{floor(q/2)-1}, proving the claimed limit.
For S2, fix ε∈(0,1). For all sufficiently large n, m≤(1+ε)log n. Consequently B(n)/A(n)≤2(n+1)2^{n/2-n/[(1+ε)log n]}. The exponent function t/2−t/[(1+ε)log t] is increasing for all sufficiently large t, since derivative tends to 1/2. Summing and taking logs yields log₂ S2(N)≤N/2−N/[(1+ε)log N]+O(log N); the finitely many earlier n terms do not affect this. For lower bound put K=floor((1−ε)log N), and L=lcm(1,...,K)=exp(ψ(K))=N^{1−ε+o(1)}=o(N/logN). Let n=L floor(N/L); then n=N−O(L), n even for large N, m(n)≥K+1. Therefore B(n)/A(n)≥2^{n/2−n/(K+1)}/(n+1), giving log₂ S2(N)≥N/2−(1+o(1))N/[(1−ε)logN]. Taking ε→0 proves exact second-order exponent.

## Related work and scope
Pongsriiam's 2016 paper, *Local Behaviors of the Number of Relatively Prime Sets* ([DOI](https://doi.org/10.1142/S1793042116500962), Theorem 9), establishes sign alternation. Liu's December 2, 2026 manuscript, *The sign of D(n) − Φ(n) for relatively prime subsets* ([DOI](https://doi.org/10.5281/zenodo.24734344)), Theorem 3 and the following paragraph (p. 2), explicitly answers all four qualitative quantities of Comment 3.3: the parity limits, the lower and upper limits, and the divergence of both sums. Section 4 (pp. 3–4) also gives exponential parity bounds. The contribution here is the uniform least-nondivisor estimate, precise exponential growth of both sums, and the sharp second-order exponent. The qualitative answer is not claimed as new, and no multiplicative equivalent or result for Comment 3.5 is claimed in this note.

## AI Usage
OpenAI Dot developed the least-nondivisor estimate, subset-family bounds, and the matching primorial-multiple construction.

## AI Reviewers
An independent OpenAI Dot mathematical reviewer verified the source question, the uniform deficit estimate and partial-sum bounds. The priority attribution was corrected on December 29, 2026.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale. [Overview](https://mathnotslop.github.io/overview/).
