# Mean number of independent divisibility pairs (2013)

Source: Rosemary Sullivan and Neil Watling, *Independent divisibility pairs on the set of integers from 1 to N*, INTEGERS 13 (2013), A65, published 26 Sep 2013, DOI 10.5281/zenodo.10244648 (repository copy). Original PDF https://math.colgate.edu/~integers/n65/n65.pdf#page=12 (C6.8), #page=13 (C6.10); both pages visually verified. Let v(n) count pairs 1<d<q<n for which the divisibility events are independent under uniform choice from [1,n]. Write r(n)=v(n)/n, a(N)=sum_{n≤N}v(n)/N, and ρ(N)=sum_{n≤N}r(n)/N. C6.8 asks for a(N) approximately 0.072N, equivalently summatory v(n) approximately 0.072N² (the paper uses the approximate symbol, not equivalence); C6.10 explicitly predicts a limiting value of ρ(N) between 0.14387 and 0.14389. We prove the existence of the exact limit, refute the narrow C6.10 interval, and give the exact leading coefficient for C6.8 (0.072 rounded to three decimal places, not exactly 0.072).

## Theorem
Put
 S_d = sum_{t≥1} 1/[t(dt+1)],   c_d = φ(d) S_d / d²,   C = sum_{d≥2} c_d/d.
For every n≥1, with τ the ordinary divisor-count function,
 r(n)=sum_{d|n,d≥2} c_d + O(τ(n)^2 / sqrt(n)).
For any ε>0,
 ρ(N)= C+O_ε(N^{-1/2+ε}),   sum_{n≤N}v(n) = (C/2)N²+O_ε(N^{3/2+ε}).
Moreover
 0.143863124520109 < C < 0.143864155919033.
In particular C6.10 is false and the exact coefficient C/2 in C6.8 lies between 0.0719315622600545 and 0.0719320779595165. An equivalent exact series is
 C= sum_{j≥1} (-1)^{j-1}ζ(j+1)(ζ(j+2)/ζ(j+3)-1).
This form is absolutely convergent and gives rapid approximation.

## Uniform pointwise estimate
Use Sullivan–Watling Theorem2.1, pp2–3, and bounds (5)–(7), p5: a valid pair has d|n, gcd(d,q)=1, and for some t≥1, n=d(tq+r) with 0≤dr<q. With m=n/d, this is equivalent to q>d, gcd(d,q)=1 and
 m/(t+1/d) < q ≤ m/t.
The intervals indexed by t are disjoint, since t+1/d<t+1 for d≥2; each lies in (m/(t+1),m/t] so the unique t equals floor(m/q). Also q≤m≤n/2<n. Let V_d(n) be the number of such q for the fixed divisor d, so v(n)=sum_{d|n,d≥2}V_d(n). The interval length is m/[t(dt+1)].

> **Paraphrase.** Does the mean ratio $\rho(N)$ converge to a limit between $0.14387$ and $0.14389$? [Sullivan and Watling, Conjecture 6.10 (2013), p. 13](https://math.colgate.edu/~integers/n65/n65.pdf#page=13).

First omit q>d. For all real 0≤A<B, inclusion–exclusion gives the count of integers q in (A,B] with gcd(q,d)=1 as
 (B-A)φ(d)/d+O(τ(d)),
with absolute implied constant, since the elementary divisor formula sum_{e|d} μ(e)(floor(B/e)-floor(A/e)) differs from (B-A)sum_{e|d}μ(e)/e by at most τ(d). For each t≤T=floor(sqrt(m)), apply this to the interval. The total error is O(Tτ(d)); the omitted actual q for t>T all satisfy q≤m/(T+1), so contribute at most m/(T+1) irrespective of interval or residue structure. The sum of omitted main terms is at most m sum_{t>T}1/t² ≤m/T (the factors φ(d)/d and 1/d are at most 1). Thus the count with q>d temporarily omitted equals mφ(d)S_d/d+O(τ(d)sqrt(m)), since m≥1 and T≥sqrt(m)/2. Reintroducing q>d removes at most min(d,m)≤sqrt(n) integers, because the intervals are disjoint and q≤m. Therefore
 V_d(n)=n φ(d)S_d/d²+O(τ(d)sqrt(n/d)+sqrt(n)).
This also covers d=n or d>sqrt(n), for which the actual count is zero. Summing over the τ(n) possible divisors and using τ(d)≤τ(n) gives v(n)=n sum_{d|n,d≥2}c_d+O(sqrt(n)τ(n)^2), and proves the pointwise theorem.

## Mean and summatory asymptotics
S_d≤ζ(2)/d and φ(d)≤d yield c_d≤ζ(2)/d², a summable positive sequence. Hence
 sum_{n≤N} sum_{d|n,d≥2}c_d = sum_{2≤d≤N} c_d floor(N/d)
 = NC+O(1).
Indeed the rounding error is bounded by sum c_d and the missing tail is O(N sum_{d>N}d^-3)=O(1/N). The classical elementary bound τ(n)=O_ε(n^ε), for each ε>0, gives sum_{n≤N}τ(n)^2/sqrt(n)=O_ε(N^{1/2+ε}) after renaming ε. (For completeness, for each δ>0 there is C_δ such that e+1≤p^{δe} at every p≥2^{1/δ}; for the finitely many smaller primes the ratios are bounded uniformly in e, giving τ(n)≤C_δ n^δ.) It follows that R(N):=sum_{n≤N}r(n)=CN+O_ε(N^{1/2+ε}). By discrete partial summation,
 sum_{n≤N}v(n)=sum_{n≤N} n r(n) = N R(N)-sum_{j=1}^{N-1}R(j)
 = C N(N+1)/2+O_ε(N^{3/2+ε}),
which gives both desired asymptotics.

For the exact alternative constant, expand 1/[t(dt+1)] as the absolutely convergent geometric series in 1/(dt), with d≥2:
 S_d = sum_{j≥1} (-1)^{j-1}ζ(j+1)/d^j.
Absolute convergence of the double d,j sum follows from the uniform geometric decay. The classical Euler product for the totient Dirichlet series, sum_{d≥1}φ(d)/d^s=ζ(s-1)/ζ(s) for s>2, gives the stated expression.

## Fully rigorous numerical certificate
We give finite integer inequalities rather than rely on floating-point computation. Since terms ζ(j+1)/d^j decrease strictly to zero, the truncation at j=24 is a lower bound for S_d and the truncation at j=25 is an upper bound. Let Q=10^15, D=1000, T=2000. For j=1,...,25 define
 B_j = sum_{t=1}^T floor(Q/t^{j+1}),
 L_j = B_j + floor(Q/[j(T+1)^j]),
 U_j = B_j + T + ceil(Q/[j T^j]).
Then L_j ≤ Qζ(j+1) ≤ U_j. To see it, the finite sum is bounded by B_j and B_j+T after scaling; for the remaining decreasing series integral comparison gives 1/[j(T+1)^j] ≤ sum_{t>T}t^(-j-1) ≤1/[j T^j]. Define integer bounds
 a_{d,j}=floor(φ(d)L_j/d^{j+3}),   b_{d,j}=ceil(φ(d)U_j/d^{j+3}).
The lower integer bound for Q times the restricted d≤D sum is
 L= sum_{d=2}^D [sum_{1≤j≤24, j odd}a_{d,j} -sum_{1≤j≤24, j even}b_{d,j}].
The upper bound is
 U= sum_{d=2}^D [sum_{1≤j≤25, j odd}b_{d,j} -sum_{1≤j≤25, j even}a_{d,j}] + Q/D².
The omitted d-tail satisfies sum_{d>D}φ(d) S_d/d³ ≤ζ(2)sum_{d>D}d^-3 <1/D² since ζ(2)<2. Both endpoints are strictly separated from C, due to strict alternating bounds and positive tail. All inputs are small explicit integers and the totient is exact. The finite arithmetic gives
 L=143863124520109, U=143864155919033.
Thus C lies strictly between L/Q and U/Q, proving C6.10 false. For reproducibility the exact calculation evaluates φ(d) via φ(d)=d prod_{p|d}(1-1/p); the above formulas use only floor and ceiling of positive rational numbers. The exact finite arithmetic was independently replayed and gives precisely these integers. No human or Lean certification claimed.

## Related Work and scope
Gerald Chen, *More Than Half of N Can Be Valid Pairs: A Disproof of Conjectures 6.5 and 6.6 of Sullivan and Watling's Independent Divisibility Pairs*, primary Zenodo https://zenodo.org/records/25218626 (published 15 Dec 2026; PDF dated 11 Dec), DOI10.5281/zenodo.25218626. Its direct full PDF was retrieved via https://zenodo.org/api/records/25218626/files/upload-4b1b787932e8b4ac.pdf/content. Section4 gives explicitly as a heuristic the approximate pointwise sum sum_{d|n,d≥2}c_d; it does not prove that formula or analyze its mean C. Our proof gives a uniform vanishing error, exact mean and rational refutation of C6.10. Fully credit Chen's earlier heuristic; no new Conj6.5/6.6 count. C6.3 and 6.12 not pursued or claimed here.
Chen's Lemmas 5–6 and Corollary 7 give the exact earlier interval count, which is already implicit in the original bounds (5)–(7); both are credited. Independent mathematical, source and scoped-priority review PASS. One linked result: exact C6.10 and C6.8 rounded coefficient as companion. No C6.5/6.6 count.

## AI Usage
OpenAI Dot developed the uniform estimate, mean-value argument and rational certificate.

## AI Reviewers
Independent OpenAI Dot Tau referee verified the proof, source, exact rational bounds and scoped priority.

