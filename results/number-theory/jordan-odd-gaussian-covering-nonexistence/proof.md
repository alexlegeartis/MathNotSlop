# The nonexistence of odd distinct covering systems in the Gaussian integers (1967)

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.

[Original question: Jordan (1967), p.517, Q2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3FC168C7FB2CDC11FFE4877EDFBE445/S0008414X00054511a.pdf/div-class-title-covering-classes-of-residues-div.pdf#page=4). The theorem below resolves the entire odd Gaussian covering question negatively. The historic prize is not assumed to be available.

**Theorem.** No covering system of Z[i] with distinct principal ideal moduli and all moduli coprime to (1+i) exists. This resolves exact Q2 negatively. Proof uses standard distortion method of Balister–Bollobás–Morris–Sahasrabudhe–Tiba, and Li–Wang–Yi number-field formulation, strengthened by a direct conditional convex stop-loss compression. The numerical part is a small exact upward-rounded integer recurrence, no floating point assumptions.

## 1. Distortion setup and conditional marginals

Suppose such a finite system exists and let L be the lcm ideal of moduli. By Gaussian unique factorization and CRT, G/L is the finite product of prime-power quotient rings indexed by prime ideals p_i, sorted by norms q_i. All q_i≥5. We may insert every missing odd prime ideal with norm at most the largest actual norm as additional CRT coordinates (exponent one, no covering classes involving them). This leaves coverage unchanged. Gaussian odd prime ideal norm multiset consists of two copies of every rational prime p≡1 (mod4) and one p² for each p≡3 (mod4). All subsequent sums use this entire ordered norm multiset, with arbitrary order among equal norms.

Let B_j be union of congruences whose largest indexed prime factor is p_j. B_j depends only on first j coordinates. Start uniform product distribution. Distort sequentially with fixed δ=1/4: conditional on previous coordinates, let α_j be the uniform proportion of choices for coordinate j covered by B_j. If α_j<δ, assign zero mass to covered choices and renormalize uniformly on the complement. If α_j≥δ, multiply uncovered uniform masses by 1/(1−δ)=4/3 and covered masses by (1−δ/α_j)/(1−δ). This makes a probability law on fresh coordinate and preserves previous marginal; each point's conditional density is ≤4/3 times uniform. In every fiber, new conditional B_j probability is (α_j−δ)_+/(1−δ). Let E denote expectation for distorted previous coordinates. Later distortions preserve B_j's mass. Therefore total union probability ≤ sum_j (4/3) E[(α_j−1/4)_+]. A strict bound <1 disproves coverage. This is the standard distortion method, cf. Li–Wang–Yi arXiv:2302.05946 Theorem 2.2, proof equations (1),(2).

For any previous coordinate i, conditional on coordinates 1,…,i−1, the probability of a fixed residue modulo p_i^a, a≥1, is at most 4/(3 q_i^a). For a=0 it is 1. This follows directly by the pointwise density cap and uniform fiber proportion. The conditional statement remains true at any later stage by preservation of all earlier marginal laws.

## 2. Conditional stop-loss compression

For a finite collection of indicators I_s with E I_s≤p_s, weights w_s≥0 and real t, 
E[(Σ w_s I_s−t)_+] = sup_B E[(Σ w_s I_s−t) 1_B] ≤ sup_{0≤u≤1}(Σ w_s min(p_s,u)−tu).
The last expression is exactly E[(Σ w_s 1_{U≤p_s}−t)_+] with U uniform on [0,1]: all indicators are nested, the sum is decreasing in U, and a maximizing B can be an initial interval. Thus common comonotone indicators maximize every stop-loss bound. The same inequality holds under any conditioning for which marginal bounds hold, with weights deterministic under conditioning.

A modulus in B_j has form product_{i<j} p_i^{e_i} times p_j^r, with r≥1. Distinct ideals imply at most one congruence for each exponent tuple. A union bound for α_j over these classes gives sum of terms q_j^{-r} times a product of earlier coordinate indicators of fixed residue cosets modulo p_i^{e_i}. For e_i=0 the indicator is identically 1. We can safely add nonnegative terms for missing exponent tuples (with arbitrary residue centers); alternatively drop tuple restrictions only after compression.

Condition on coordinates before j−1 and apply the lemma to coordinate j−1: each indicator with exponent e has conditional probability ≤p_e, where p_0=1 and p_e=4/(3q_{j−1}^e) for e≥1. Replace all those events by 1_{K_{j−1}≥e} with a common independent random K having these tail probabilities. The lemma applies to the positive part of any nonnegative weighted sum, and all coefficients are deterministic given the earlier coordinates. Then condition also on this independent K and compress coordinate j−2, and so forth backward. Each new common K_i is independent of prior ones and of remaining earlier original variables. After compression every tuple term becomes q_j^{-r} product_{i<j}1_{K_i≥e_i}. Thus, allowing all exponents and using nonnegative weights,
E[(α_j−1/4)_+] ≤ E[(W_j/(q_j−1)−1/4)_+],
where W_j=product_{i<j}(1+K_i), with independent K_i and P(K_i≥a)=4/(3q_i^a), a≥1. Finite actual prime powers never cause trouble: replacing sums_{e=0}^{ν_i} by 1+K_i and sum_r by 1/(q_j−1) only increases the hinge.

The entire coverage bound is therefore at most
S=Σ_j (4/3) E[(W_j/(q_j−1)−1/4)_+].
For any x≥0, (x−1/4)_+≤x², hence term_j≤(4/3)P_j/(q_j−1)^2 where P_j=E W_j². Exact first/second moments:
M_j=E W_j=product_{i<j}(1+4/(3(q_i−1))),
P_j=E W_j²=product_{i<j}(1+4(3q_i−1)/(3(q_i−1)^2)).
Indeed E(1+K)=1+Σ_{a≥1}P(K≥a); E(1+K)^2=1+Σ(2a+1)P(K≥a). The geometric tail gives both formulas.

For initial small indices the sharper exact hinge expression is
(4/3)E[(W/(q−1)−1/4)_+] = [4M−(q−1)+Σ_{4w<q−1}(q−1−4w) Pr(W=w)]/[3(q−1)].
The distribution transition W→W(1+K) has P(K=0)=1−4/(3q), and P(K=a)=4(q−1)/(3 q^{a+1}) for a≥1. Since 1+K≥1, truncating distribution to w≤200 never affects probabilities at those w in later steps. The first 100 norms end at q_100=557, so threshold w<(q−1)/4≤139 ensures all necessary probabilities stored.

## 3. Exact certificate up to N=10^6

Integer upper bounds scaled by C=10^18. Every multiplication/division of a nonnegative quantity is rounded upward, and all sums of upper bounds are exact. The only subtraction in the initial hinge formula is the known exact (q−1)C. Thus output certifies S_{q≤N}<0.78 and entire product P(N)<6100. Python standard-library equivalent below; independently executed in JavaScript BigInt with same recurrence, outputs:
number of norms = 78437; q100=557;
first100 scaled S = 604244942614519193;
all q≤N scaled S = 770885299423855478;
scaled P(N) = 6038001134855871506764 (divide by 10^18).

Python:

```python
N = 10**6
C = 10**18
composite = bytearray(N+1)
for p in range(2, 1001):
    if not composite[p]:
        composite[p*p:N+1:p] = bytes([1])*((N-p*p)//p+1)
norms = []
for p in range(3,N+1):
    if not composite[p]:
        if p%4 == 1: norms.extend([p,p])
        elif p*p <= N: norms.append(p*p)
norms.sort()
assert len(norms)==78437 and norms[99]==557
def ceildiv(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b
M=P=C
S=0
dist=[0]*201
dist[1]=C
for i,q in enumerate(norms):
    r=q-1
    if i<100:
        assert r<800
        v=4*M-C*r
        for w in range(1,201):
            if 4*w<r: v+=(r-4*w)*dist[w]
        S+=ceildiv(v,3*r)
        nd=[0]*201
        for w in range(1,201):
            if dist[w]:
                nd[w]+=ceildiv(dist[w]*(3*q-4),3*q)
                pp=q*q
                for a in range(1,200//w):
                    nd[w*(a+1)]+=ceildiv(dist[w]*4*r,3*pp)
                    pp*=q
        dist=nd
        if i==99: assert S==604244942614519193
    else:
        S+=ceildiv(4*P,3*r*r)
    M=ceildiv(M*(3*r+4),3*r)
    P=ceildiv(P*(3*r*r+4*(3*q-1)),3*r*r)
assert S==770885299423855478
assert P==6038001134855871506764
assert S<78*C//100 and P<6100*C
```

This computation uses only integers. Note P is updated after each contribution, so displayed P(N) is full product over q≤N, not the pre-step product.

## 4. Analytic tail

Let A(t) count Gaussian odd prime ideal norm occurrences ≤t. For t≥N, A(t)≤2π(t)+√t≤2.6 t/log t. Use Rosser–Schoenfeld 1962, Approximate formulas for some functions of prime numbers, Illinois J Math 6, 64–94, Eq(3.6), π(t)<1.25506 t/log t, and log t/√t decreasing for t>e², at N <14/1000. All constants have slack. Put L=log N, so 13<L<14.

For q>N, log(1+4(3q−1)/(3(q−1)^2))≤4.01/q. Partial summation yields
Σ_{N<r≤q}1/r = A(q)/q−A(N)/N+∫_N^q A(t)/t² dt ≤ 2.6/log q+2.6 log(log q/L).
As 4.01*2.6<11 and exp(11/L)<e<3, the pre-q product is bounded by the product including all prime norms through q:
P_j≤3 P(N)(log q/L)^11.
Also (q−1)^{-2}≤(101/100)q^{-2}. Set f(t)=(log t/L)^11/t², decreasing on [N,∞). Partial summation, discarding the negative boundary term, gives
Σ_{q>N}f(q) ≤∫_N∞ (−f'(t)) A(t)dt
≤5.2 ∫_N∞ (log t/L)^11/(t² log t)dt
=5.2/(NL) ∫_0∞ e^{−u}(1+u/L)^10 du
≤5.2/[N(L−10)] <5.2/(3N).
Consequently tail ≤(4/3)(101/100)·3·6100·5.2/(3*10^6)<0.043. Combined S<0.78+0.043<1, contradiction. No unproved hypothesis, no huge enumeration.


## References and scope
Jordan, Canadian Journal of Mathematics 19 (1967), 514–519, DOI 10.4153/CJM-1967-043-0. Balister et al., Inventiones Mathematicae 228 (2022), 377–414, DOI 10.1007/s00222-021-01087-5. Li–Wang–Yi, arXiv:2302.05946 (2023), general number-field minimum modulus theorem and distortion framework. Rosser–Schoenfeld, Illinois Journal of Mathematics 6 (1962), 64–94, Eq. (3.6). No claim for the integer odd-covering problem.

**AI Usage:** Research led by OpenAI Dot. **AI Reviewers:** A separate OpenAI Dot mathematical reviewer independently checked the original question, mathematical proof and replayed exact integer certificate. No human or Lean verification is claimed.

