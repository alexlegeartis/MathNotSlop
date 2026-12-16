# A Perfect Power in Erdős Problem 137 (1980)

**16 December 2026.** The [complete length-three proof](length-three.pdf) shows that every product of three consecutive positive integers has a prime divisor of exponent one. It has [readable proof text](length-three.md) and [exact replay files](replay/). It does not settle longer products. The earlier proof below applies when one of the factors is a perfect power.

**Theorem.** If at least one of three consecutive positive integers is a perfect power, their product has a prime divisor of exponent one.

# Reduction to a finite range

Write \(P(m)=\prod_{p\parallel m}p\). In a putative counterexample, \(P(N)=P(N^2-1)=1\) by \(\gcd(N,N^2-1)=1\). If \(N\) is even all three terms are pairwise coprime, so all three are powerful. This is excluded by the step-one case of OpenAI's [Erdős–Mollin–Walsh theorem, Dec 14, 2026 pinned raw source lines 238–242](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L238-L242). Thus \(N\) is odd. The same paper's [Progressions theorem, raw lines 13015–13033](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13015-L13033) with \(D=1\) and \(b=\sqrt3\) gives
\[
 (2-19/(6\sqrt3))\log W_*(N)<15.625.
\]
By the [definition of \(W_*\) and \(A_0\)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12985-L13007), \(W_*(N)\ge N b_N^3\) for \(N=b_N^3r^2\), \(b_N\) squarefree: every prime of \(b_N\) occurs at least three times in \(N\) and has bonus exponent at least \(3.09\). The exact rational comparisons \(\sqrt3>433/250\), \(\log2>2(1/3+1/81+1/1215)>693/1000\), and
\[
 132(2-19/(6(433/250)))\,693/1000>125/8
\]
prove \(N b_N^3<2^{132}\). The log lower bound is the first three terms of \(2\operatorname{arctanh}(1/3)\).


# A perfect power at the center

For a square center use the second interval of the Progressions theorem: with \(v=1+\sqrt{5/8}\) and \(A=2-11/(6v)-4v/9\), the bound is \(A\log N\le16.35881\), so \(N<2^{131}\). The exact comparison is in the center verifier. For any prime exponent \(e\) of an odd center \(N=x^e\), we have \(x\ge3\), so \(e\le83\) from \(3^{84}>2^{132}\).

## Square centers: Gaussian lattice enumeration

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

## Cube centers: a direct congruence and factor check

For \(N=x^3\), write \(x=bq^2\) with squarefree odd \(b\), positive odd \(q\). Then \(Nb^3=(bq)^6\), so \(bq\le2^{22}\). The factorization
\[
 x^6-1=(x-1)(x+1)(x^2+x+1)(x^2-x+1)
\]
has pairwise coprime factors away from \(2,3\). For odd \(x\), \(2\) occurs at least three times; if \(3\) occurs, then \(x^2\equiv1\pmod3\) and \(x^6-1=(x^2-1)(x^4+x^2+1)\) has valuation at least two at \(3\). Thus it is exact to test the four factors for powerfulness after removing \(2,3\). A preliminary CRT screen rejects whenever \(x^6-1\not\equiv0\pmod{p^2}\) but \(x^6-1\equiv0\pmod p\) for \(p\in\{5,7,13,19\}\).

The cofactor test (as in [Jain](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-366/paper/main.tex)) strips fully tested prime powers and rejects immediately at any simple prime. If all remaining primes are at least \(P\) and the remaining cofactor \(M<P^5\), then it is powerful exactly when it is a square or a cube, including \(1\). Indeed, a powerful \(M\) neither square nor cube has either an exponent at least five or distinct primes with exponents at least three and two. The cutoff \(P=2^{18}\) suffices: \(x<2^{44}\) and \(x^2+x+1<2^{89}<P^5\). Rounded root guesses are adjusted by exact power comparisons.

The scan covers 14,846,662 odd \(x>1\), encoded uniquely by \((b,q)\). Only seven survive the CRT and both linear-factor tests. For each of the seven an explicit certified prime divides \(x^2+x+1\) exactly once. Thus a negative result is not inferred from a heuristic probable-prime test.

## Other prime exponents: the same CRT idea with two linear tests

For prime \(e\ge5\) and \(x=bq^2\), enumerate the squarefree odd \(b\) and odd \(q\) satisfying
\[
           b^{e+3}q^{2e}=N b^3\le2^{132}.
\]
Here \(x^{2e}-1=(x-1)(x+1)\Phi_e(x)\Phi_{2e}(x)\). Any prime shared by two factors is \(2\) or \(e\), as seen by reduction at \(x=\pm1\) and \(\gcd(x^e-1,x^e+1)\mid2\). The prime \(2\) cannot be simple for odd \(x\). The prime \(e\) occurs only if \(x\equiv\pm1\pmod e\), by Fermat's theorem; then it divides both the corresponding linear and cyclotomic factors. Thus the only possibility that survives is one for which the odd parts of \(x-1,x+1\) after removing \(e\) are both powerful. Their exact cofactor check only needs primes below \(64\), since \(x<2^{132/5}<2^{27}<64^5\).

There are 102,122 \((e,x)\) cases over the listed exponents (inclusive finite bounds), of which 69 satisfy both linear tests. Each has an explicit certified prime \(p\) satisfying \(x^{2e}\equiv1\bmod p\) but \(x^{2e}\not\equiv1\bmod p^2\). This completes the finite verification and proves the theorem.


# A square as the smaller endpoint

Write \(N=h^2+1\), with positive even \(h\). In norm-Euclidean \(\mathbb Z[i]\), set \(\alpha=1+hi\). A common prime of \(\alpha,\overline\alpha\) would divide 2, whereas \(\mathrm N(\alpha)=N\) is odd. Each rational prime dividing \(N\) is therefore split, with all its exponent lying over exactly one of its two prime ideals in \((\alpha)\). These exponents are at least two. For each such exponent \(m\) write \(m=2u+3v\), \(u\ge0,\ v\in\{0,1\}\), and factor \(\alpha=t^2s^3\). An initial unit is absorbed, since multiplying \(t,s\) by \(w^{-1},w\) multiplies the product by \(w\). Both coefficient vectors are primitive, as a rational divisor would require conjugate, inert or ramified prime divisors already excluded. Their Gaussian norms \(q(t),q(s)\) are odd, with \(q(t)^2q(s)^3=N<2^{132}\).

At least one norm is at most \(M=\lfloor 2^{132/5}\rfloor\). Enumerate both choices of this short factor, up to sign. If the long exponent is \(a\in\{2,3\}\) and the short norm is \(m\), require long norm \(\le\lfloor(2^{132}/m^{5-a})^{1/a}\rfloor\) and \(|\mathrm{Tr}(c w^a)|=2\), with \(c\) the fixed power of the short vector. The signs permit both signs of a factor (the absolute output is unaffected) and the center is recovered from the norm. The exact Gaussian cones are the three adjacent pairs of \(u,u+v,v,-u\), with \(u=(1,0),v=(0,1)\) or its reflected orientation. Every short primitive vector appears as \(ju+kv\), \(j>0,k\ge0,\gcd(j,k)=1\), in some sector or on its boundary, modulo sign. The program starts each sector at its first ray and checks the last omitted ray through its negative first ray. The intended lattice denominators are one because both build calls have a=1 and full Gaussian bases; the q-values are precisely the sum of two squares. The short-coordinate partition is \(j\bmod64\), with 64 representing the residue zero. The inner enumeration stops only after its monotone norm limit.

The four retained centers are \(465125\), \(1610006506595061125\), \(2130548494946799848717665989137\), and \(5572961543154964861345352253125\). Each has \(3\parallel N+1\) (modulo nine residues \(6,6,3,6\)). The same \(3\) divides neither of the other factors.

# A square as the larger endpoint

Write \(N=h^2-1\), with even \(h\), and handle \(h=2\) directly by \(3\parallel N\). Thus \(h\ge4\). Since \((h-1)^2<N<h^2\), \(N\) is nonsquare, its squarefree \(b_N\) is odd and at least three, and \(N\le H=\lfloor(2^{132}-1)/27\rfloor\). Put \(L=4(H-1)\).

Use \(\mathbb Z[\sqrt2]\), the full ring of integers, with \(\alpha=2(h+\sqrt2)\). It is norm-Euclidean by nearest-integer rounding in the two basis coefficients, leaving absolute norm at most \(1/2\). Any common prime above an odd rational prime would divide \(\alpha-\alpha'=4\sqrt2\), impossible, so the odd prime support is again split and one-sided. An odd \(p\mid N-1\) cannot divide either other term and hence has exponent \(\ge2\); that is also its one-sided exponent in \(\alpha\). At \(\sqrt2\) the valuation of \(h+\sqrt2\) is one (as \(h\) is even), and multiplication by 2 gives valuation three. Assigning prime exponents and the unit as in the Gaussian case gives
\[
 \alpha=t^2s^3,\qquad |\mathrm{N}(t)|^2\mathrm{N}(s)^3=4(h^2-2)\le L.
\]
Both pairs are primitive; \(t_x\) is odd, \(s_x\) even and \(s_y\) odd, the last two following from valuation of \(s\) exactly one at \(\sqrt2\). Both embeddings of \(\alpha\) are positive, hence both embeddings of \(s\) are positive and \(\mathrm N(s)>0\).

Write \(\epsilon=1+\sqrt2,\ R(z)=|z/z'|,\ Q(x+y\sqrt2)=x^2+2y^2\). Then \(Q(z)/|\mathrm N(z)|=(R(z)+R(z)^{-1})/2\). The shift \((t,s)\mapsto(\epsilon^{3k}t,\epsilon^{-2k}s)\) scales the two ratios by \(\epsilon^{6k},\epsilon^{-4k}\) and preserves the product, absolute norms, ramified-prime valuations and primitivity. We have \(R(t)^2R(s)^3=\rho=(h+\sqrt2)/(h-\sqrt2)\), with \(1\le\rho<19/9\) by \(\sqrt2<10/7\) and \(h\ge4\). If the short factor is \(t\), choose \(R(t)\in[\epsilon^{-3},\epsilon^3]\), giving \(Q(t)\le 5\sqrt2|\mathrm N(t)|<8|\mathrm N(t)|\). The partner's ratio and inverse are \(\le\rho^{1/3}\epsilon^2<(13/10)(41/7)=533/70<23/3\), giving \(Q(s)<4\mathrm N(s)\). If the short factor is \(s\), choose \(R(s)\in[\epsilon^{-2},\epsilon^2]\), giving \(Q(s)\le 3\mathrm N(s)\). The partner's ratio and inverse are \(\le\sqrt\rho\,\epsilon^3<(3/2)(99/7)=297/14<43/2\), giving \(Q(t)<11|\mathrm N(t)|\). The half sums of \(23/3\) and \(43/2\) with their respective reciprocals are less than four and eleven. All cone pruning uses the positive form \(Q\), not the indefinite norm.

At least one absolute norm is \(\le M=\lfloor L^{1/5}\rfloor\). After normalizing that factor, sign choices and simultaneous conjugation allow it in the nonnegative quadrant and the long vector with \(x\ge0\), either sign of \(y\); these change at most signs in the reconstructed two coefficients and preserve both parities and norms. The program enumerates short primitive pairs with \(Q\le KM\) for \(K=8\) (\(t\)) or 3 (\(s\)), retains the sharper \(Q\le K|\mathrm N|\) and the exact parity/norm tests, and partitions short \(x\) by residue modulo 64 (including zero in shard 64). With short norm \(m\) and long exponent \(a\), the long absolute norm is at most \(\lfloor(L/m^{5-a})^{1/a}\rfloor\); multiply that cap by 11 or 4 to bound long \(Q\). The two initial cones use \((1,0),(0,1)\) and \((1,0),(0,-1)\), with determinant \(\pm1\) and dot product zero. The long equation requires the \(\sqrt2\)-coefficient of \(c w^a\) to have magnitude two. On a hit the program checks actual norm and parity again and recovers \(h\) from the absolute real coefficient divided by two. In those parities the real coefficient is divisible by four: \(t^2\) has even second coordinate, and \(s^3\) has first coordinate divisible by four and even second coordinate. All 31 resulting \(h\) have a simple prime of center \(N\) among \(3,5,11,19,43\).

# Exact cone enumeration and independent replays

An acute unimodular cone \(u,v\) has \(B_Q(u,v)=Q(u+v)-Q(u)-Q(v)\ge0\). Every internal primitive vector is uniquely \(ju+kv\) with positive coprime \(j,k\); its positive norm is at least \(Q(u+v)\). Expand
\[
 F(ju+kv)=\sum_{i=0}^a\binom ai j^{a-i}k^i f_i
\]
using ring mixed products followed by the required linear functional. If the \(f_i\) are all nonnegative or all nonpositive, the magnitude throughout the internal integral cone is at least \(|F(u+v)|\). These are the only cone-pruning rules. Otherwise test \(u+v\) and split into the acute unimodular cones \((u,u+v),(u+v,v)\). Mixed coefficients transform by the two binomial substitutions; the code accumulates the relevant Pascal triangles and asserts the shared mediant value. Repeated descent corresponds to subtracting the smaller of \(j,k\) from the larger, preserving coprimality; \(j=k=1\) is the unique equal state. Therefore no vector obeying the norm and polynomial constraints can be skipped. Initial boundary rays are checked; repetitions from different sectors or modes only duplicate hits. The mediant norm always increases, and the fixed positive norm cap makes the recursion finite, and tail-recursion on the child with smaller retained endpoint controls stack use.

The widest right long positive norm cutoff is \(11\sqrt L<2^{69}\). For mixed products, each embedding of a factor is at most \(\sqrt{2Q}\) in absolute value, and the relevant weighted product of positive norms is at most \(11^5L\). Thus its degree-five coefficient magnitudes are below \(2^{78}\), plus bounded binomial factors; all signed 128-bit intermediates are below \(2^{84}\). For Gaussian mixed products the analogous absolute product is at most \(2^{66}\), with trace and syntactic additions below \(2^{72}\). Large cap calculations and reconstruction use GMP. No floating arithmetic enters a cone bound.

For the smaller square endpoint, all 64 ordinary and undefined-behavior-checked logs agree. Totals: 112,746,340 short primitive vectors, 38,278,123,674 cone calls, 24 raw hits, 20 recorded, four distinct. Independently enumerated 3,357,625 odd integer \(a^2b^3\) with squarefree \(b\) in the 44-bit box; precisely \(N=465125\) has \(N-1\) a positive square, agreeing with fresh cone scan.

For the larger square endpoint, all 64 ordinary and undefined-behavior-checked logs agree. Long exponent 2 counts 3,816,590 short vectors, 1,236,356,180 cone visits, 55 recorded hits; exponent 3 counts 23,978,140 / 3,646,013,220 / 22. Total 77 hits, 31 distinct; every prime witness verified by exact trial primality and exponent. Independently checked the 44-bit box by enumerating 455,679 odd integer \(a^2b^3=(h^2-2)/2\) with squarefree \(b\), yielding precisely \(h=10,58,156,338,1970,11482,66922,104164,390050\), agreeing with fresh cone scan. The 48-bit direct box adds only \(2273378\). The negative Pell recurrence independently reproduces 24 full hits with square \((h^2-2)/2\): for \(h=2k\), start \((a,k)=(1,1)\) in \(a^2-2k^2=-1\), iterate \((3a+4k,2a+3k)\). For \(k>1\) one has \(k\ge3,\ 4/3<a/k<3/2\); the inverse preserves positivity and lowers \(k\). The archive lists the seven cases not obtained from this Pell recurrence.

# An odd prime power as either endpoint

After the prior square-center theorem, a putative counterexample has nonsquare odd \(N\), so \(N\le H=\lfloor(2^{132}-1)/27\rfloor\). Every perfect power other than one has a representation \(h^e\) with \(e\) prime; \(e=2\) was addressed above. Since endpoint parity is even, \(h\) is even, \(h\ge2\). For \(e\) odd write \(N=h^e+s\), \(s\in\{-1,1\}\); the opposite endpoint is \(h^e+2s\). Since \(h^e\le H+1<2^{128}\), only \(3\le e\le127\) are needed. Set \(\ell=h+s\), \(x=-s h\). Then \(N=\ell\,\Phi_e(x)\). Since \(x\equiv1\pmod\ell\), we have \(\Phi_e(x)\equiv e\pmod\ell\), so \(\gcd(\ell,\Phi_e(x))\mid e\). Therefore every prime other than \(e\) dividing \(\ell\) has exponent at least two. Write uniquely
\[
 \ell=e^j b^3r^2,\qquad j\ge0,\ b,r\text{ odd},\ b\text{ squarefree},\ (br,e)=1.
\]
Then \(2\le h\le\lfloor(H-s)^{1/e}\rfloor\), and this determines exact bounds on \(j,b,r\). The C++ program covers each \(\ell\), with the first odd \(r\) in shard \(i\) equal to \(2i-1\) and step 128.

For each enumerated row, a simple odd prime \(p\le113\) in \(N\) or the opposite endpoint suffices to reject: every odd prime divides at most one member of a length-three block. Next set \(q=\Phi_e(x)/e^{v_e(\Phi_e(x))}\). A prime dividing \(q\) has \(x\) of order exactly \(e\) mod \(p\), so \(p\equiv1\bmod e\). Trial division through \(2^{18}\) can therefore use only those primes; each tested simple prime of \(q\) is simple in \(N\). For the remaining cofactor \(q_0\), if \(q_0<(2^{18}+1)^5\), it is powerful exactly when a square or cube (including 1). Indeed, for a powerful number not a square, some prime has odd exponent at least three. If that exponent is at least five, the bound fails. If it is three, some other exponent must not be divisible by three to make the number not a cube; that gives total degree at least \(3+2\). This proves the exact combined test. Test larger residuals only to certify square/cube, and retain all other cases without assuming anything about their factors. In the scan counters the rows marked 3 are exactly those unresolved residual cases.

All 64 partitions were run with and without undefined-behavior checks. The logs agree byte for byte. They have 3,840 records, one for each sign and each of the 30 prime exponents in each shard. Exact independent coverage count: for every fixed \(j,b\), let \(R=\lfloor((\lfloor(H-s)^{1/e}\rfloor+s)/(e^jb^3))^{1/2}\rfloor\); count terms \(r=2i-1+128k\le R\) by an integer floor, then subtract exactly the \(k\) in the unique residue class modulo \(e\) giving \(e\mid r\). Subtract the single \(h=0\) for sign \(+1\) in shard 1. This separately implemented squarefree sieve and CRT count matches every recorded shard/sign/exponent. Totals: 5,141,635 rows, with 1,627,442 rejected in \(N\) at small prime, 2,647,383 in opposite endpoint at small prime, 521,124 at a cyclotomic simple prime, 345,088 by the exact residual cofactor criterion, and 598 retained. The largest branch \(e=3\) has 5,126,261 rows and zero retained. The survivor counts are \(e=5:532\), \(e=7:58\), \(e=11:4\), \(e=13:3\), \(e=37:1\). No other class survives. Independent direct smaller range enumerating *h* sequentially, checking the odd linear cofactor by primality trial, reproduces the 44-bit totals 226/66/127/18/15/0 and 52-bit totals 541/161/294/46/40/0.

Trial division gave a simple odd prime for each of 410 rows with \(p\le2\cdot10^6\) and for 181 additional rows from the far endpoint. On the seven remaining rows the witnesses are prime divisors of the center, certified by Lucas' test. The archive gives these seven primes with their certificates. The certificate is a fully factored \(p-1\), a base of multiplicative order \(p-1\) modulo \(p\), and recursive certificates for each factor prime (trial division for small leaves), plus exact divisibility of \(N\) by \(p\) but not \(p^2\). This is a proof, not a probable-prime test. The independent verifier checks each of the 598 rows, exact valuation one, and all 1,095 prime certificates.


# Reproducing the searches

The companion archives contain the exact source, per-shard logs and supporting certificates. The center archive contains its own `replay.py`. For the endpoints, extract the archive and use `python3 verify.py` to check the logs and prime certificates; use `sh replay.sh` for fresh enumeration. The enumeration uses C++17 with 128-bit integers and the GMP development library. The mathematical reduction to the stated caps and the fresh enumeration are needed for completeness; verifying only the finite list of prime witnesses would not show that no candidate was missed.

# Related work

The unrestricted question appears on p. 73 of [Erdős and Graham (1980)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=69) and is credited there to Erdős and Selfridge. It is [Problem 137](https://www.erdosproblems.com/137). The [Erdős--Selfridge theorem (1975)](https://www.renyi.hu/~p_erdos/1975-46.pdf) rules out the entire product being a perfect power, rather than ruling out a powerful product when one factor is a perfect power. [Chan (2025)](https://math.colgate.edu/~integers/z7/z7.pdf) treats cube centers under further assumptions on the individual neighbors. [Jain's search](https://aixiv.online/abs/2612.04352) rules out triples with a cube-full term through \(10^{31}\). We use the height bound and the method of enumerating primitive lattice directions from OpenAI's Erdős--Mollin--Walsh paper, but all searches for odd centers here use the separate equations stated above.
