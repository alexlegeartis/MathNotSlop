# Poisson laws for large repeated prime divisors of Euler's totient (2005)

## Original question

Banks and Luca, [Roughly squarefree values of the Euler and Carmichael functions (2005), §4, pp. 229–230](https://www.impan.pl/shop/en/publication/transaction/download/product/82016#page=20), ask for a threshold or limiting distribution of rough squarefreeness of φ(n), particularly a natural choice of y(n) giving density 1/2 or any constant in (0,1).

## Theorem
For any fixed integer k≥2 and real t>0, write L=log log x and
Y=Y_k(x,t)=t L^{k/(k−1)}/(log L)^{1/(k−1)}.
For n uniform on {1,...,floor x}, the random variable
Z_k(n,Y)=# { prime q>Y : q^k divides φ(n) }
converges in distribution to Poisson with mean λ(t)=1/(k·k!·t^{k−1}).
In particular, for k=2, the requested limit is exp(−1/(4t)) and y(n)= (log log n)^2/[4(log 2) log log log n] (arbitrary positive definition for small n) gives natural density 1/2. More generally, density c is attained with t=−1/(4 log c). Largest q with q^k|φ(n) (convention 1 if none) has rescaled distribution function exp(−λ(t)). This yields the original whole question and strengthens it to all fixed k with no extra question count.

## Proof
### 1. Uniform harmonic sums of shifted primes
Define H_d(u)=Σ_{p≤u, p≡1 mod d}1/p for integer d≥2. For all u≤x,
H_d(u) ≪ (L+log(2d))/φ(d).
To prove, split at p=d². Below d² use p=1+jd and bound by d^−1 Σ_{j≤d}j^−1. Above d² use Brun–Titchmarsh π(v;d,1) ≪ v/[φ(d) log(v/d)] and partial summation; integral of 1/[v log(v/d)] from d² to x is O(L+1), since d≥2. If d>x, H_d=0. All constants absolute.
Let z=x^{1/√L}. For fixed C>0, uniformly in 2≤d≤L^C,
H_d(z)=(1+o(1))L/φ(d).
Indeed take P_0=exp(L²), apply preceding bound at P_0 (loglog P_0=2 log L), so H_d(P_0)=O_C(log L/φ(d)). For p≥P_0, Siegel–Walfisz in moduli d≤(log p)^B for a fixed sufficiently large B gives π(v;d,1)=Li(v)/φ(d)+O_{A,B}(v/(log v)^A), uniformly. Partial summation over [P_0,z] gives (loglog z−loglog P_0)/φ(d)+O((log P_0)^{1−A}); choose A>C+2. The relative error is o(1), since φ(d)≤L^C and loglog z=L−(1/2)log L. The same argument or Brun–Titchmarsh gives H_d(x)−H_d(z)=O_C(log L/φ(d)). These are classical unconditional inputs.

### 2. Removal of rare exceptional prime powers and remote tail
For any q>Y, the probability of q²|n is ≤q^−2. The probability of some p|n with p≡1 mod q² is ≤H_{q²}(x). Summing over prime q>Y and using preceding bound,
Σ_{q>Y} (q^−2+H_{q²}(x)) ≪ (L+1) Σ_{q>Y}q^−2 + Σ_{q>Y}(log q)/q² ≪ L/(Y log Y)+1/Y=o(1).
Here and below ordinary PNT yields Σ_{q>u}q^{-j}∼1/[(j−1)u^{j−1}log u] for fixed j>1 and log-weighted versions by partial summation. Consequently outside a set of probability o(1), for all q>Y simultaneously, v_q(φ(n)) equals the number N_q(n) of distinct prime divisors p of n congruent to 1 mod q. This follows immediately from φ(n)=∏_{p^a||n}p^{a−1}(p−1).
For any fixed A>1, primes q>AY with N_q≥k have probability at most
Σ_{q>AY} E binom(N_q,k) ≤ 1/k! Σ_{q>AY}H_q(x)^k
≪_k L^k Σ_{q>AY}q^−k + Σ_{q>AY}(log q)^k/q^k
≪_{k,t} A^{−(k−1)} + o(1).
The first inequality uses P(all distinct selected primes divide n)≤their reciprocal product; second uses φ(q)=q−1. This bound is valid for each fixed A followed by x→∞, with a constant independent of A≥1.
For q in Q=(Y,AY] prime, discard p>z. The probability that some successful k-subset uses any p>z is bounded by
Σ_{q∈Q} [H_q(x)−H_q(z)] H_q(x)^{k−1} /(k−1)!
≪_{k,A,t} L^{k−1}log L Σ_{q∈Q}q^−k=o(1).
Uniform AP estimates apply since q≤AY≤L^C fixed C. Also probability that any q∈Q has at least k+1 such prime factors is at most Σ H_q(x)^{k+1}/(k+1)! = O((L/Y) L^k/(Y^{k−1}log Y))=o(1). Thus on Q it suffices to count all unordered distinct k-subsets of primes p≤z, p≡1 mod q, dividing n, with multiplicity; they count each qualifying q once with probability 1−o(1).

### 3. Factorial moments and incidence overlap
Let W=Σ_{q∈Q}Σ_{P∈C_q} 1_{∏_{p∈P}p|n}, where C_q consists of all unordered k-element subsets of primes p≤z in 1 mod q. For each fixed r≥1, E(W)_r is a sum over ordered r distinct occurrences (q_i,P_i), where falling factorial prohibits exact identical (q,P). For any configuration let d=# distinct q labels, v=# distinct p vertices, I=# distinct incidences (q,p) occurring within a selected subset. Regard it as a bipartite graph. Each q label touches at least k distinct p, so I≥kd; each p touches a label, so I≥v. Equality in both, I=kd=v, holds only for disjoint k-stars with r=d, v=kr: if one q has exactly k neighbors, then all its chosen subsets are the same, and distinct-occurrence requirement allows it only once. Therefore these equalities characterize the main configurations.
Probability all distinct primes p divide n is ∏ 1/p +O(1/x). The total number of configurations is O_{k,r}((AY)^r z^{kr}); divided by x this tends zero, because z=x^{1/√L}. Thus replace each probability by reciprocal product with aggregate o(1).
There are finitely many combinatorial incidence patterns for fixed k,r. For a given pattern and fixed distinct q labels, each p vertex must lie in AP 1 mod D_p=∏_{q touching p}q. Since D_p≤(AY)^r≤L^C for a fixed C, the total reciprocal mass for that vertex is H_{D_p}(z) ≪ L/φ(D_p) ≪_{r} L/Y^{deg(p)}. Ignoring distinctness of the p vertices only enlarges the sum. There are O_A(Y/log Y) choices of q labels, by PNT. Hence total pattern weight
≪_{k,r,A,t} L^v Y^{d−I}/(log Y)^d.
At Y=t L^{k/(k−1)} (log L)^{−1/(k−1)}, the L power here is
v + [k/(k−1)](d−I)
= (v−I)+(kd−I)/(k−1).
This is strictly negative (at most −1/(k−1)) except disjoint k-stars, since both terms nonpositive integers or integer multiples of 1/(k−1). All remaining log L powers are fixed, so every non-main incidence pattern contributes o(1).

### 4. Main moments and Poisson parameter
For disjoint k-stars, sum over ordered distinct q_i and disjoint, unordered k-element P_i. Temporarily relax p distinctness and use independent product weights, dividing by (k!)^r to restore unordered k-subsets. Repetitions within a single P_i contribute negligibly, since Σ_{p≡1 mod q} p^−2≪q^−2 by ignoring primality and H_q(z)∼L/(q−1); a fixed collision pair therefore costs relative O(L^−2), and there are O_{k,r}(1) pairs. For repeated p across different P_i while within each set p remains distinct, independent product weights 1/p^{mult} are ≤1/p; the non-main incidence bound of §3 applies because q_i distinct, I=kr, v<kr. Hence main mass is
Σ_{ordered distinct q_i∈Q}∏_{i=1}^r H_{q_i}(z)^k/k! + o(1).
It is permissible to include repeated q_i now: the maximum single weight H_q(z)^k/k! ≪ (L/Y)^k=o(1), while total weight tends a finite positive constant below, so all repeated-label terms have total o(1).
By PNT and uniform asymptotic harmonic sums,
Σ_{q∈Q} H_q(z)^k/k! ∼ (L^k/k!) Σ_{Y<q≤AY}q^−k
∼ [L^k/(k! (k−1)Y^{k−1}log Y)] (1−A^{−(k−1)})
→ λ_A(t)=(1−A^{−(k−1)})/[k·k!·t^{k−1}],
since log Y∼k/(k−1) log L and Y^{k−1}=t^{k−1} L^k/log L.
Thus E(W)_r→λ_A^r for every fixed r. Standard factorial-moment method implies W converges in law to Poisson(λ_A); alternatively ordinary moments are finite linear combinations of falling moments and the Poisson law is moment-determinate (finite exponential moment), with tightness and convergence from the bounded higher moments. In particular P(W=m)→e^{−λ_A}λ_A^m/m! for each m≥0 (use distribution CDF at m±1/2).
Combining §2 with this, P(Z_k(n,Y) differs from W)≤O_{k,t}(A^{−(k−1)})+o(1). First x→∞ for fixed A, then A→∞: λ_A→λ(t), so every point probability converges to the stated Poisson law, giving distribution convergence. 
Finally, for n≥√x the ratio Y_k(n,t)/Y_k(x,t)→1 uniformly; other n form o(x) integers. Sandwich the event at variable n-threshold between fixed x-thresholds with parameter t±ε, then let ε→0 using continuity of exp(−λ(t)). This proves existence of the stated natural densities (not just subsequence).


## Companion for Carmichael's function

With Y′=t(L/log L)^(1/(k−1)), the number of primes q>Y′ with q^k|λ(n) tends to Poisson(t^(−(k−1))). Except for probability o(1) from q²|n, this is equivalent to at least one prime p|n with p≡1 mod q^k, by the prime-power definition of λ and q eventually odd. Count incidences (q,p), q∈(Y′,AY′], p≤z. Truncation costs O(log L/L); duplicate qualifying p for a q has probability ≤Σ H_{q^k}(x)²=o(1); remote tail O(A^(−(k−1)))+o(1). The same moment graph, now with each occurrence an edge, has weight O(L^v(Y′)^(d−kI)/(log Y′)^d). Its L exponent is (v−I)+(d−I)/(k−1)≤0, equality only at disjoint edges because occurrences are distinct. All non-main patterns vanish. The main mean L Σ_{Y′<q≤AY′}q^−k→(1−A^(−(k−1)))t^(−(k−1)); then A→∞. This is a companion result, not a second original source question.

## Related work and review

Banks–Luca 2005 treat rough squarefree values and explicitly leave the critical totient distribution open in §4. Pollack–Pomerance's [Phi, primorials, and Poisson (2020)](https://doi.org/10.1215/00192082-8591576) concerns smallest missing prime divisors and primorial/factorial divisibility, not the large repeated prime statistic here. The proof uses unconditional classical PNT, Brun–Titchmarsh and Siegel–Walfisz (see Montgomery–Vaughan, Multiplicative Number Theory I). A search of later literature and public proof catalogues did not locate an earlier exact answer. Independent AI mathematical review passed the source and main argument, including all overlap and tail bounds. No human peer review, Lean certification or prize is claimed.

