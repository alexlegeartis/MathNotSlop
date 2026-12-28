# Proof

The conjecture is posed following Theorem 2 of [Pollack (2011), manuscript p. 3](https://www.pollack-math.net/phi3squares.pdf#page=3). Pollack's Lemma 1, Eq. (10), is used below with explicit uniformity; his earlier proof strategy was suggested by Florian Luca and Carl Pomerance. Related large-prime and smooth-gcd analysis appears in [Pollack (2023)](https://www.pollack-math.net/lambdadist3.pdf), on odd moduli and Benford's law.

## Theorem
Write L=log log x and let
F(t)=Σ_{k∈Z} [exp(−e^t/4^k)−exp(−2e^t/4^k)].
Then
x^{-1} #{n≤x: λ(n) is a sum of three squares} = 1−F(log L)/4+o(1).
The series is continuous, periodic with period log 4, and nonconstant, so Pollack's conjecture holds. The full profile is a companion to one original historical question, not a second count.
 
## Proof
Let U(N)=N/2^{v2(N)}. The classical three-square theorem says precisely that the complement of the set in question is characterized by v2(λ(n)) even and U(λ(n))≡7 mod 8. We first prove the following equidistribution, uniformly for an arbitrary set B of nonnegative integers (which may depend on x), and each odd e modulo 8:
 
#{n≤x: v2(λ(n))∈B, U(λ(n))≡e mod 8}
= (1/4) #{n≤x: v2(λ(n))∈B}+o(x).
 
Throughout, x tends to infinity, and all unqualified implied constants are fixed. Fix δ∈(0,1/4). We may discard O(δ x)+o(x) integers with largest prime factor p≤x^δ. Indeed, n≤x^{1/2} are negligible, and for others with that property, log n≥(1/2)log x equals Σ_{r≤x^δ,r prime,a≥1:r^a|n} log r. Averaging this sum over all integers ≤x gives an upper bound xΣ_{r≤x^δ}log r/(r−1)=x(δ log x+O(1)) by the classical Mertens estimate. Markov gives ≤(2δ+o(1))x. We may also discard those divisible by p² for some p>x^δ, at most xΣ_{j>x^δ}j^{-2}=o(x). Every remaining n has unique n=mp, p=P(n)>max(x^δ,P(m)), p≤x/m, and p∤m. Thus λ(n)=lcm(λ(m),p−1). In particular
v2(λ(n))=max(v2(λ(m)),j),  U(λ(n))=U(λ(m)) ((p−1)/2^j)/D,
where j=v2(p−1), D=gcd(U(λ(m)), U(p−1)), an odd integer.
 
### 1. Truncation estimates
For integer h≥2 define T(h)=Σ_{x^δ<p≤x,p≡1 mod h} 1/p, where p is prime. For h≤x^{δ/2}, Brun–Titchmarsh and partial summation give T(h)≪_δ 1/φ(h). Indeed for every z≥x^δ, π(z;h,1)≪z/(φ(h)log z) since log(z/h)≥(1/2)log z. Partial summation bounds T by O((1+log(log x/log(x^δ)))/φ(h)). For h>x^{δ/2}, the trivial progression bound T(h)≪(1+log x)/h follows by summing 1/(1+kh), k≥1. Similarly, Pollack 2011 Lemma 1 (10) gives H(h):=Σ_{r≤x,r≡1 mod h}1/r = L/φ(h)+O(log h/φ(h)), uniformly for h≥2; also H(h)≪(1+log x)/h by the same trivial bound.
 
Put Y=L. The number of integers under consideration with some odd prime q>Y dividing D is o_δ(x). If q|λ(m), either q²|m or some prime r|m satisfies r≡1 mod q (by prime-power formula for λ, no odd q arises from a power of 2). The first alternative costs at most xΣ_{q>Y}q^{-2}=o(x). The second has r≠p; its count is bounded above by xΣ_{q>Y}T(q)H(q), since the number of multiples of distinct p,r is ≤x/(pr). For Y<q≤x^{δ/2} the sum is ≪_δ Σ_{q>Y}(L+log q)/(q−1)^2 ≪ L/(Y log Y)+1/Y = o(1), from the prime number theorem (partial summation). For q>x^{δ/2}, both trivial bounds give ≪(1+log x)^2 Σ_{j>x^{δ/2}}j^{-2}=o(1).
 
Let D_0 be the odd gcd restricted to q≤Y: D_0=∏_{3≤q≤Y}q^{min(v_q(λ(m)),v_q(p−1))}. Its average logarithm on these n, divided by x, is at most Σ_{3≤q≤Y} log q Σ_{a≥1,q^a≤x}T(q^a). For q^a≤x^{δ/2}, this is ≪_δ Σ_{q≤Y}log q Σ_{a≥1}1/φ(q^a) ≪_δ log Y; φ(q^a)=q^{a−1}(q−1). For q^a>x^{δ/2} the trivial bound and geometric series give ≪ Y log Y (1+log x)x^{−δ/2}=o(1). Consequently D_0>log x is exceptional for o_δ(x) by Markov, since log Y/L→0. Likewise j>floor(log_2 log x) requires 2^{j0+1}|p−1 with j0=floor(log_2 log x); T(2^{j0+1})≪_δ(1/log x) and hence costs o_δ(x). These bounds show that up to o_δ(x) exceptions we have D=D_0≤log x and 1≤j≤j0.
 
### 2. CRT disintegration
Now count primes in the interval max(x^δ,P(m))<p≤x/m, m≤x^{1−δ}. For each integer d≤log x which is an odd Y-smooth divisor of U(λ(m)), and each 1≤j≤j0, impose D_0=d and v2(p−1)=j. The first is a collection of congruence classes modulo
M_d=d∏_{3≤q≤Y, v_q(d)<v_q(λ(m))} q.
Indeed, for each q with positive v_q(λ(m)), impose q^{v_q(d)}|p−1 and, if v_q(d)<v_q(λ(m)), forbid q^{v_q(d)+1}|p−1. For zero exponent in d this merely forbids q|p−1; q not dividing λ(m) requires nothing. Nonreduced residue classes never occur for primes p>x^δ once x large, since M_d≤log x exp(Σ_{q≤Y}log q)=(log x)^{2+o(1)}.
 
The second condition decomposes into four coprime residue classes p≡1+2^j a mod 2^{j+3}, a∈{1,3,5,7}. Each represents exactly one possible U(p−1) mod 8. CRT shows that each of these four values corresponds to exactly the same number of reduced classes modulo 2^{j+3} M_d, which is ≤(log x)^{3+o(1)}. For x sufficiently large the modulus is ≤(log x)^4. By Siegel–Walfisz in each class, uniformly for interval endpoints z≥x^δ and modulus ≤(log z)^5 (since δ fixed and x large), prime counts equal the common main term (Li(x/m)−Li(max(x^δ,P(m))))/φ(2^{j+3} M_d), with an error O_δ((x/m) exp(−c_δ√log x)) per class (equivalently, arbitrarily high inverse log powers suffice). There are at most (log x)^4 classes, ≤log x choices d and O(L) choices j for each m. Summing errors over m≤x^{1−δ} is o_δ(x) by Σ1/m≤1+log x. Empty intervals contribute zero.
 
For fixed m,j,d, the condition on v2(λ(n)) is determined by m,j, while U(λ(m)) a/d mod 8 ranges bijectively through the four odd classes as a varies; division is valid since d odd. Therefore counts are equal up to o_δ(x) after selecting any B, with one quarter of total for each U residue. Our CRT model uses D_0 instead of D, thus may include cases with q>Y dividing D; discrepancy is o_δ(x) by step 1. The discarded smooth n cost O(δ x)+o(x), and large repeated prime and all other exceptions cost o_δ(x). Taking x→∞ first and δ↓0 proves asserted equidistribution (uniform in B). No uniform distribution of λ(n) itself modulo 8 is asserted.
 
### 3. Exact distribution of the maximum dyadic valuation
Write V=v2(λ(n)). For integer r≥1 with |r−log_2 L| bounded, by the prime-power formula, V≤r iff no odd prime divisor p of n satisfies p≡1 mod 2^{r+1}, apart from exceptions where 2^{r+3}|n (the p=2 contribution v2(λ(2^a))=a−2 for a≥3); these have probability O(2^{−r})=o(1). Let h=2^{r+1}, y=x^{1/L}. The contribution from p>y, p≡1 mod h, is negligible by union bound and Pollack's Eq (10):
Σ_{y<p≤x,p≡1 mod h}1/p = (log log x−log log y)/φ(h)+O(log h/φ(h)) = O(log L/L)=o(1).
For p≤y in the same class, the sum of reciprocals is μ=L/2^r+o(1) from Eq (10), and Σ1/p²=O(1/h)=o(1) trivially since p≥h+1. For each fixed k≥1, the sum of probabilities of simultaneous divisibility by k distinct such primes equals μ^k/k!+o(1). Indeed reciprocal products of distinct primes have this sum by removing tuples with repetitions using Σ1/p²=o(1) and bounded μ; and all floor errors together are O(y^k/x)=o(1). Hence finite Bonferroni inequalities for probability of none, letting even/odd truncation level grow after x→∞, give exp(−μ)+o(1), uniformly when μ in a fixed compact subset of (0,∞). We obtain
P_x(V≤r)=exp(−L/2^r)+o(1)
uniformly over bounded distance of r from log_2 L. Here P_x denotes uniform empirical probability on positive integers ≤x, with replacing x by floor x contributing O(1/x).
 
The dyadic variable V is tight after centering log_2 L: for large H fixed, P(V>floor(log_2 L)+H)≪2^{−H}+o(1) by union bound, Eq (10), and the power of 2 exception; P(V<floor(log_2 L)−H)≪exp(−2^H)+o(1) by the just established lower-threshold formula. Thus summing even differences P(V≤r)−P(V≤r−1), first in this bounded window and then letting H grow, yields
P_x(V even)=Σ_{k∈Z}(exp(−L/4^k)−exp(−2L/4^k))+o(1).
Negative indices cause no problem: exponential tail at r<0 as L→∞. The same two tails of the exact series are controlled by geometric/telescoping bounds (or by the distribution function exp(−L/2^r) on all integer r). The result is F(log L)+o(1).
 
### 4. Nonconstant profile
Let g(u)=exp(−u)−exp(−2u). F(t) is a periodization Σ_{k∈Z}g(e^{t−k log4}). Both tails converge uniformly on compact t-intervals; one is O(e^{-k log4}) as k→∞ and the other superexponentially small as k→−∞. Thus F continuous and log4-periodic. Its Fourier coefficient at frequency ω=2π/log4 is
1/log4 ∫_{−∞}^{∞} g(e^t)e^{-iωt} dt
=1/log4 ∫_0^∞ (e^{-u}−e^{-2u})u^{-1-iω}du
= Γ(−iω)(1−2^{iω})/log4 = 2Γ(−iω)/log4 ≠0.
The integral is absolutely convergent at 0 and ∞. The gamma identity follows by integrating by parts, using Γ(1−iω)=−iω Γ(−iω), and Γ has no zeros. Therefore F is genuinely nonconstant. Since log log log x grows continuously to infinity, and restriction to integer x changes its value by o(1), for each fixed phase t mod log4 there is a sequence x tending to infinity along that phase. Equidistribution in step 2 applied to even B and residue 7 now proves the theorem and strict inequality between liminf and limsup of the representation proportion. QED.
