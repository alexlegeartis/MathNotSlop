# Proof

Question source: MathOverflow 342473, user514014, September 25, 2019, https://mathoverflow.net/questions/342473/what-is-known-about-the-mode-of-the-number-of-divisors-le-x . The first paragraph asks for an asymptotic for the most frequent value of the divisor function on 1,...,x, or failing that divergence. The edit notes that divergence follows from Landau and leaves the asymptotic question unresolved.

## Theorem
Write d(n)=tau(n), lambda=log log x and let M_x be ANY most frequent value of tau(n) for integers 1<=n<=x. Define
F(z) = Gamma(z)^{-1} product over primes p of (1-1/p)^z sum_{j>=0} z^j p^{-(2^j-1)}.
This product is holomorphic on compact z-disks, by cancellation of the first-order p^{-1} term. Let C=F(1), c=F'(1)/F(1). Then there is a constant K such that for every sufficiently large x:
1. Every M_x=2^k, where k is a nonnegative integer.
2. lambda+c-1-K/lambda <= k <= lambda+c+K/lambda.
3. In particular k=floor(lambda+c) whenever the latter argument is more than K/lambda from every integer, and there are at most two consecutive possible modal exponents in all cases. Ties are allowed. Equivalently k=floor(lambda+c+O(1/lambda)), with the O-term interpreted existentially for each choice of a mode.
4. The modal frequency is asymptotic to C x / sqrt(2 pi lambda).
5. log M_x=(log 2) log log x+O(1), and the ratio M_x/(log x)^{log 2} has no limit. In fact along subsequences with fixed fractional part alpha in (0,1) of lambda+c it tends to 2^{c-alpha}; integer x may be chosen by rounding exp(exp(m+alpha-c)). This shows why an ordinary constant-multiple asymptotic is false.

Numerically C ~ 0.6878272 and c ~ 0.1400919 (prime truncation at 10^6; illustrative, not used). Explicitly
c = EulerGamma + sum_p [log(1-1/p) + (sum_{j>=0} j p^{-(2^j-1)})/(sum_{j>=0} p^{-(2^j-1)})].
The sum is absolutely convergent.

## Proof
For a complex parameter z, consider two multiplicative functions:
a_z(n)=z^{v_2(tau(n))},
f_z(n)=1_{tau(n) is a power of 2} z^{v_2(tau(n))}.
Use z^0=1 even at z=0. Their Dirichlet series, for Re s>1, are
sum a_z(n)n^{-s}=zeta(s)^z G_A(s,z), sum f_z(n)n^{-s}=zeta(s)^z G_F(s,z),
where the local factors of G_A are
(1-p^{-s})^z sum_{e>=0} z^{v_2(e+1)}p^{-es},
and those of G_F are
(1-p^{-s})^z sum_{j>=0} z^j p^{-(2^j-1)s}.
Indeed tau(p^e)=e+1, and tau(n) is a power of two exactly when each e+1 is a power of two. At primes, both series have 1+z p^{-s}+O_R(p^{-2 Re s}) locally for |z|<=R. The powers |z|^{v_2(e+1)} are <=(e+1)^{max(log_2 R,0)}, so the tail estimate is uniform for Re s>=3/4. Expanding (1-p^{-s})^z also gives an absolute coefficient estimate; the product of the absolute coefficient sums of local G-factors at Re s=3/4 is at most product_p (1+O_R(p^{-3/2})), finite. Thus their Dirichlet series G=sum b_z(n)n^{-s} satisfy sum_n |b_z(n)|n^{-3/4}<=C_R. This verifies Selberg's uniform theorem for |z|<=R since sum |b_z(n)|n^{-1}(log(2n))^{R+3} is uniformly bounded.

Define A(z)=G_A(1,z)/Gamma(z), F(z)=G_F(1,z)/Gamma(z), A_x(z)=sum_{n<=x}a_z(n), F_x(z)=sum_{n<=x}f_z(n). Selberg–Delange (Selberg's theorem B as stated explicitly in Harris–Subbarao 1985, p.401) yields, uniformly on every compact |z|<=R,
A_x(z)=x e^{(z-1)lambda} A(z)+O_R(x e^{(Re z-2)lambda}),
F_x(z)=x e^{(z-1)lambda} F(z)+O_R(x e^{(Re z-2)lambda}).
Both limiting factors are holomorphic in z. We have A(1)=1 and C=F(1)>=prod_p(1-1/p^2)=1/zeta(2)>1/2 by retaining j=0,1 in each positive local sum. (In fact C>1/zeta(2).) Let B(z)=A(z)-F(z) and B_x=A_x-F_x. B_x has nonnegative coefficients.

### Uniform exclusion of all odd parts larger than one
If h>1 is odd and k>=0, then freq(h 2^k) <= [z^k]B_x(z). By Cauchy's formula on |z|=1,
[z^k]B_x <= x/(2 pi) integral_{-pi}^{pi} e^{lambda(cos t-1)}|B(e^{it})|dt + O(x e^{-lambda}/sqrt(lambda)).
Laplace's method (continuity of B and cos t-1=-t²/2+O(t⁴), dominated convergence under t=u/sqrt(lambda)) gives (B(1)+o(1))x/sqrt(2 pi lambda)=(1-C+o(1))x/sqrt(2 pi lambda). This is uniform in every integer k and in every odd h, without any restriction on their size. Since C>1/2, such classes cannot be modes once a central power-of-two class of frequency (C+o(1))x/sqrt(2 pi lambda) is exhibited below.

### Uniform central coefficient expansion
Let N_k=[z^k]F_x(z)=freq(2^k), and let k/lambda=r in any fixed compact positive interval (in particular [1/2,3/2]). On the Cauchy circle |z|=r, the Selberg error contributes at most O(x e^{-2lambda} r^{-k} e^k/sqrt(k)), uniformly in r, by the Gaussian bound for integral exp(k cos t). Since Stirling gives lambda^k/k! asymptotic to r^{-k}e^k/sqrt(2 pi k), the relative size compared with x e^{-lambda} lambda^k/k! is O(e^{-lambda}).

For the main term, Taylor expand F at r to degree 3; on the circle, the remainder is O_R(|z-r|^4), uniformly in r, by holomorphy on a larger disk and Taylor's integral remainder. Multiplying by e^{lambda z}, the integrated remainder after dividing by lambda^k/k! is O(lambda^{-2}), since |z-r|<=R|t| and integral exp(k(cos t-1)) t^4 dt = O(k^{-5/2}). The normalized coefficients for the powers (z-r)^j, j=0,1,2,3, respectively equal 1,0,-r/lambda,2r/lambda², obtained directly from [z^k]z^j e^{lambda z}=(k)_j lambda^{k-j}/k!, where (k)_j falling factorial. Therefore
N_k = x e^{-lambda} lambda^k/k! [ F(r) - r F''(r)/(2lambda) + O(lambda^{-2}) ].
The j=3 term is absorbed in the error. All constants are uniform on the compact r interval. In particular k=round(lambda) gives N_k=(C+o(1)) x/sqrt(2 pi lambda), proving the exclusion in previous paragraph.

### Localization and ratio
Every modal k satisfies k/lambda -> 1. For fixed epsilon in (0,1), take radius s>1 sufficiently close to 1 such that s-1-(1+epsilon)log s<0. Positivity and the SD formula at s give N_k <= s^{-k}F_x(s)=O(x exp(-delta lambda)) for k>=(1+epsilon)lambda. Similarly choose s<1 near 1 with s-1-(1-epsilon)log s<0 for k<=(1-epsilon)lambda, using s^{-k}<=s^{-(1-epsilon)lambda}. These bounds are smaller than the central lower bound. Thus eventually r lies in [1/2,3/2] and even arbitrarily close to 1.

Since F(r)>0 for positive r, expansion of the adjacent ratio, uniformly in that central range, yields
N_k/N_{k-1}=(lambda/k) [1+F'(r)/(lambda F(r))+O(lambda^{-2})].
In deriving this, the same smooth term -rF''(r)/(2lambda) at r and r-1/lambda differs by O(lambda^{-2}), so cancels to first order. Write c(r)=F'(r)/F(r), which is Lipschitz near 1. If k is a mode, N_k>=N_{k-1} and N_{k+1}<=N_k imply
k<=lambda+c(r)+O(1/lambda), and
k+1>=lambda+c((k+1)/lambda)+O(1/lambda).
Since c(r) is bounded near 1, first obtain k=lambda+O(1), then c(r)=c+O(1/lambda) and c((k+1)/lambda)=c+O(1/lambda). This gives both claimed bounds on k. They imply the indicated floor rule away from near-integers and at most two consecutive possibilities for large x. Stirling in the coefficient formula with k=lambda+O(1) proves the modal frequency. For nonconvergence of M_x/(log x)^{log 2}, choose fixed fractional parts alpha=1/4 and 3/4 along sequences of rounded integer x as above. QED.


