# A Perfect-Power Center in Erdős Problem 137 (1980)

**Theorem.** Let \(N>1\) be a perfect power. Then \((N-1)N(N+1)\) has a prime divisor of exponent one.

The proof uses the stated Progressions theorem and the step-one theorem from [OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, December 14, 2026, pinned commit](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026), together with the finite computations below. It does not independently reprove the analytic theorem and is not a Lean formalization.

# The finite envelopes

A positive integer is powerful when no prime has valuation one in it. Put \(P(c)=\prod_{p\parallel c}p\). Suppose \(N(N^2-1)\) is powerful. Since \(\gcd(N,N^2-1)=1\), we have \(P(N)=P(N^2-1)=1\). If \(N\) is even, \(\gcd(N-1,N+1)=1\), so all three consecutive integers are powerful. The step-one theorem [at the pinned source, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L235-L239) excludes this. Hence \(N\) is odd.

Write \(N=b^3r^2\) with squarefree \(b\) and \(r\in\mathbb Z_{>0}\). The weighted height in the OpenAI paper satisfies \(W_*(N)\ge Nb^3\): the prime divisors of \(b\) all have odd valuation at least three, as in the proof of their Theorem 15.4. Apply their [Progressions theorem at \(D=1\)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12094-L12117). At the first interval its left side is \(A_0\log W_*(N)\), with \(A_0=2-19/(6\sqrt3)\); the right side is \(15.625\). Thus
\[
                b^3N\le W_*(N)<2^{132}.
\]
For a square center we use the second interval: put \(v=1+\sqrt{5/8}\) and \(A=2-11/(6v)-4v/9\). The left side is at least \(A\log N\), whereas the right side is \(16.35881\). Thus \(N<2^{131}\) in the square case. Both strict comparisons are verified in rational arithmetic by the replay script using \(\log 2=2\operatorname{arctanh}(1/3)\) and elementary rational enclosures of the radicals. No floating estimate is used to decide whether a center lies in a search range.

If \(N\) is a perfect power, write \(N=x^e\) for a prime \(e\). Since \(N\) is odd, the smallest possible \(x\) is \(3\). Since \(3^{84}>2^{132}\), only \(e\le83\) is possible. The cases \(e=2,3\), and \(5\le e\le83\) follow.

# Square centers: Gaussian lattice enumeration

Let \(N=h^2\) with \(h>1\) odd, and let \(\alpha=1+hi\in\mathbb Z[i]\). Then \(N+1=N_{\mathbb Q(i)/\mathbb Q}(\alpha)\) with \(v_2(N+1)=1\). For each odd prime \(p\mid N+1\), all factors of \((\alpha)\) above \(p\) are in exactly one of the two conjugate prime ideals: no such prime can divide both \(\alpha\) and \(\bar\alpha\) since their sum is \(2\), and an inert prime would be fixed by conjugation. Their exponents are at least two. At the ramified prime \(1+i\), \(\alpha\) has valuation one, so \(2\alpha\) has valuation three. Unique factorization in \(\mathbb Z[i]\) gives
\[
                 t^2s^3=2\alpha,\qquad q(t)^2q(s)^3=4(N+1),
   \qquad q(x+iy)=x^2+y^2.
\]
The unit can be absorbed into \(s^3\) because cubing permutes the Gaussian units. Assign the odd-prime valuations \(a\ge2\) as \(2u+3v\), \(v\in\{0,1\}\). Neither \(t\) nor \(s\) is divisible by any rational integer \(>1\); for odd primes the support never contains both conjugate factors, and \(s\) contains \(1+i\) only once. Also \(q(t)\) is odd and \(q(s)\equiv2\pmod4\).

To enumerate, let \(L=4(2^{131}+1)\). At least one of \(q(t),q(s)\) is at most \(\lfloor L^{1/5}\rfloor\). Enumerate each possible primitive short vector in the corresponding copy of \(\mathbb Z[i]\). With short norm \(m\), the other vector has exponent \(a=2\) or \(3\), bound \(q(w)\le \lfloor(L/m^{5-a})^{1/a}\rfloor\), and trace condition
\[
                F(w)=\operatorname{Tr}_{\mathbb Q(i)/\mathbb Q}(c w^a)=\pm4
\]
where \(c\) is the fixed power of the short vector. The signs allow each vector up to sign, and both signs of \(h\) have the same center. This uses the cone method of OpenAI's §16, with a different norm and a different integral trace test. In the shipped routine the ideal parameters for \(b=1\) necessarily have \(a_{\rm ideal}=1,x_{\rm ideal}=0,c_{\rm ideal}=1\), so both lattice bases are the ordinary Gaussian basis.

In each of the three initial unimodular cones of a half-plane, neighboring rays \(u,v\) have nonnegative inner product. All primitive rays are enumerated by splitting at \(u+v\) unless the norm cutoff fails or an exact trace lower bound rules the whole cone out. The latter bound uses integral coefficients \(f_j\) defined by the mixed products of \(u,v\): \(F(au+bv)=\sum_j\binom{\deg F}{j}a^{\deg F-j}b^j f_j\). When the coefficients have the same sign, the absolute value on the integer open cone is at least \(|\sum_j\binom{\deg F}{j}f_j|\), and pruning is justified only if this exceeds \(4\). The norm at \(u+v\) is minimal in the integer open cone. Every primitive \((a,b)\) in the cone reaches a tested endpoint by the Euclidean subtraction of the smaller coordinate from the larger one; subdivision strictly increases the inserted ray norm. The signs and these two safe exclusions do not discard a target. The input cap is exact (GMP). At \(b=1\), short norm is below \(2^{27}\), partner norm limit below \(2^{67}\); norm additions are below \(2^{69}\), and even the pre-norm-test sum of trace coefficients is below \(2^{72}\), by the complex modulus bound on the trace and \(\|u+v\|\le2\max(\|u\|,\|v\|)\). All such intermediates are safely within signed 128 bits. The larger products for recovering \(N\) are taken in GMP.

The disjoint parallel partitions take the first positive short-cone coordinate \(j\equiv i\bmod64\), \(1\le i\le64\), with residue \(64\) representing zero. They yield 116 hit records, 29 distinct odd square centers. Every record is checked algebraically and, for each center, a certified odd prime \(p\parallel N-1\) rules it out. The verifier independently reconstructs the set of hits with \(N+1=2a^2\) by the negative Pell recurrence \((h,a)\mapsto(3h+4a,2h+3a)\). It starts at \((1,1)\); inverse multiplication gives a smaller positive solution for every positive solution beyond this one (use \(4/3<h/a<3/2\) for \(a\ge3\)). The lists agree. The original run completed all 64 partitions in 96.5 s with seven workers, plus certificate verification.

# Cube centers: a direct congruence and factor check

For \(N=x^3\), write \(x=bq^2\) with squarefree odd \(b\), positive odd \(q\). Then \(Nb^3=(bq)^6\), so \(bq\le2^{22}\). The factorization
\[
 x^6-1=(x-1)(x+1)(x^2+x+1)(x^2-x+1)
\]
has pairwise coprime factors away from \(2,3\). For odd \(x\), \(2\) occurs at least three times; if \(3\) occurs, then \(x^2\equiv1\pmod3\) and \(x^6-1=(x^2-1)(x^4+x^2+1)\) has valuation at least two at \(3\). Thus it is exact to test the four factors for powerfulness after removing \(2,3\). A preliminary CRT screen rejects whenever \(x^6-1\not\equiv0\pmod{p^2}\) but \(x^6-1\equiv0\pmod p\) for \(p\in\{5,7,13,19\}\).

The cofactor test (as in [Jain](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-366/paper/main.tex)) strips fully tested prime powers and rejects immediately at any simple prime. If all remaining primes are at least \(P\) and the remaining cofactor \(M<P^5\), then it is powerful exactly when it is a square or a cube, including \(1\). Indeed, a powerful \(M\) neither square nor cube has either an exponent at least five or distinct primes with exponents at least three and two. The cutoff \(P=2^{18}\) suffices: \(x<2^{44}\) and \(x^2+x+1<2^{89}<P^5\). Rounded root guesses are adjusted by exact power comparisons.

The scan covers 14,846,662 odd \(x>1\), encoded uniquely by \((b,q)\). Only seven survive the CRT and both linear-factor tests. For each of the seven an explicit certified prime divides \(x^2+x+1\) exactly once. Thus a negative result is not inferred from a heuristic probable-prime test.

# Other prime exponents: the same CRT idea with two linear tests

For prime \(e\ge5\) and \(x=bq^2\), enumerate the squarefree odd \(b\) and odd \(q\) satisfying
\[
           b^{e+3}q^{2e}=N b^3\le2^{132}.
\]
Here \(x^{2e}-1=(x-1)(x+1)\Phi_e(x)\Phi_{2e}(x)\). Any prime shared by two factors is \(2\) or \(e\), as seen by reduction at \(x=\pm1\) and \(\gcd(x^e-1,x^e+1)\mid2\). The prime \(2\) cannot be simple for odd \(x\). The prime \(e\) occurs only if \(x\equiv\pm1\pmod e\), by Fermat's theorem; then it divides both the corresponding linear and cyclotomic factors. Thus the only possibility that survives is one for which the odd parts of \(x-1,x+1\) after removing \(e\) are both powerful. Their exact cofactor check only needs primes below \(64\), since \(x<2^{132/5}<2^{27}<64^5\).

There are 102,122 \((e,x)\) cases over the listed exponents (inclusive finite bounds), of which 69 satisfy both linear tests. Each has an explicit certified prime \(p\) satisfying \(x^{2e}\equiv1\bmod p\) but \(x^{2e}\not\equiv1\bmod p^2\). This completes the finite verification and proves the theorem.

# Replay and evidence

The companion archive, available with this note in the MathNotSlop repository, is self-contained. Extract it and run:

```sh
sha256sum -c SHA256SUMS
python3 replay.py
python3 replay.py --replay --jobs 7
# Optional independent compiler / UBSan replay if installed:
CXX='clang++ -fsanitize=undefined -fno-sanitize-recover=all'
python3 replay.py --replay --jobs 7 --compiler "$CXX"
```

The first Python command verifies the exact analytic comparisons; all hex digests; the partitions in the recorded search; matching candidate lists; independent cube and higher-exponent coverage counts by enumerating the \(q\)-coordinate first; the negative Pell check; and each Lucas/Pratt or trial primality witness. The fresh computation requires GNU C++17 with 128-bit integers and the GMP development library, and compares all three enumerations with the recorded counts and lists, ignoring only recorded wall times. No probable-prime test is trusted. Prime witnesses were *found* with trial division or GNU factor and then *proved* by the standalone verifier. Verifying recorded candidate witnesses alone does not prove enumerative completeness; the replay and lattice proof give that check.

# Prior scope and attribution

- The conjecture about the full product, credited to Erdős and Selfridge, appears on p. 73 of [Erdős–Graham, 1980](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=69). [Erdős Problem #137](https://www.erdosproblems.com/137) asks for arbitrary length at least three. In contrast [Erdős–Selfridge's 1975 theorem](https://www.renyi.hu/~p_erdos/1975-46.pdf) excludes perfect *powers of the product*, not a powerful product at a perfect-power *center*. [Tao, §1.2](https://arxiv.org/html/2603.27990v3#S1.SS2) proves an asymptotic for the set of integers in very bad intervals, not this exclusion.
- [OpenAI's computational supplement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/README.md) restricts the step-one scan to \(4\mid N\), and its odd-center scan is for step two, not here. Their analytic inequality and the search method are credited; their stored pair lists are not used to certify odd centers here.
- [Chan, *A note on three consecutive powerful numbers* (2025)](https://math.colgate.edu/~integers/z7/z7.pdf) treats three individually powerful terms under further restrictions on the neighbors of a cube. [Jain, 13 December 2026](https://aixiv.online/abs/2612.04352) excludes length-three products with at least one 3-full member up to \(10^{31}\); that restriction encompasses cubes in that finite range but not the global perfect-power-center statement. The cofactor criterion is already in his paper. These results do not imply the perfect-power-center statement above.

