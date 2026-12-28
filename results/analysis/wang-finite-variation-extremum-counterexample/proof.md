# Failure of prefix-constant extremizers for generalized variation (2015)

## Exact primary source and statement
Heping Wang, “Embedding of classes of functions with Λφ-bounded variation into generalized Lipschitz classes,” Mathematical Inequalities & Applications 18(4) (2015), 1463–1471, DOI 10.7153/mia-18-113, received 29 October 2014. [Remark 3, p.1466](https://files.ele-math.com/articles/mia-18-113.pdf#page=4) follows Lemma 2 and conjectures the equality
\[
 I_{n,q}(f)=\max_{1\le k\le n} k^{1/q}\psi\left(\left(\sum_{i=1}^{k}1/\lambda_i\right)^{-1} V_{\Lambda\varphi}(f)\right).
\]
It continues that the author cannot prove this and credits [3, Corollary 2.4] for ψ(t)=t^{1/p}, 1<p<∞. Source [3] is Mahdi Hormozi, “Inclusion of ΛBV^{(p)} spaces in the classes H_q^ω,” J. Math. Anal. Appl. 404 (2013), 195–200, DOI10.1016/j.jmaa.2013.02.012. Wang's lemma 1 proves q=1; Lemma2 proves upper bound with constant16 for all 1<q<∞. Our answer is precisely to the stronger asserted equality, not the actual modulus estimate or embedding theorem.

Definitions p1463: φ:[0,∞)→[0,∞) strictly increasing convex continuous with φ(0)=0, Λ={λ_i} increasing positive and Σ1/λ_i=∞; f 1-periodic with
\[
V_{\Lambda\varphi}(f)=\sup_{(I_i)}\sum_i\frac{\varphi(|f(b_i)-f(a_i)|)}{\lambda_i}<\infty
\]
over non-overlapping intervals I_i=[a_i,b_i] in [0,1]. p1465: ψ=φ^{-1}, and
\[
I_{n,q}(f)^q=\sup\left\{\sum_{i=1}^n\psi(y_i)^q: y_1\ge\cdots\ge y_n\ge0,\ \sum_{i=1}^n y_i/\lambda_i\le V_{\Lambda\varphi}(f)\right\}.
\]
In particular I is an abstract finite optimization depending on the variation value; feasible y need not correspond to increments of the chosen f. The exact conjecture equates this supremum to best constant-prefix vector, irrespective of φ and f.

## Theorem
For every integer n≥2 and every real 1<q<∞ there are an admissible strictly increasing sequence Λ with divergent reciprocal sum, inverse pair of admissible functions φ,ψ, and continuous periodic f of finite positive Λφ-variation for which the displayed conjectural equality is strict in the direction
\[
I_{n,q}(f)>\max_{1\le k\le n} k^{1/q}\psi(V_{\Lambda\varphi}(f)/W_k),\qquad W_k=\sum_{j=1}^k1/\lambda_j.
\]
There is an entirely rational q=n=2 example. The variation and optimizer are treated separately to avoid mistaking the finite supremum for a particular f's actual modulus.

### Realizing the exact budget $V$ by a periodic tent
Let w_j=1/λ_j, W_k=Σ_{j≤k}w_j. Let V>0, A=ψ(V/(w_1+w_2)). The tent on [0,1] with values f(0)=0, f(1/2)=A, f(1)=0, affine on each half and periodically extended, has range [0,A] and ordinary total variation 2A. For any labeled disjoint intervals write d_i=|f(b_i)−f(a_i)|; then 0≤d_i≤A and Σd_i≤2A. Convexity yields φ(d_i)≤(d_i/A)φ(A). Hence
\[
\sum_iw_i\varphi(d_i)\le\frac{\varphi(A)}A
\bigl(w_1d_1+w_2\sum_{i\ge2}d_i\bigr)
\le(w_1+w_2)\varphi(A)=V.
\]
The final bound uses Σd_i≤2A, d_1≤A, w_1≥w_2. It also holds for countably many intervals, by partial sums (or nonnegative monotone summation). Conversely the two half-intervals give value (w_1+w_2)φ(A); if non-overlapping forbids a shared endpoint, choose [0,1/2−h] and [1/2+h,1] and let h↓0, using continuity of f and φ. Thus variation is exactly V under either endpoint convention. The periodic tent is admissible and not merely an abstract parameter.

### Explicit counterexample with $n=q=2$
Take ψ(t)=t for 0≤t≤1 and ψ(t)=(t+3)/4 for t≥1; it is continuous, strictly increasing, concave, unbounded and ψ(0)=0. Its inverse is φ(s)=s for s≤1 and φ(s)=4s−3 for s≥1, strictly increasing convex continuous. The source requires strict increase, not strict concavity. Choose λ_1=1, λ_2=10/9, λ_j=j for j≥3, so strict increase and harmonic divergence hold. Then w_2=9/10, W_2=19/10. Choose V=4, f tent height A=ψ(40/19)=97/76. Its exact Λφ variation is 4. Squared conjectural candidates are
\[
P_1=\psi(4)^2=(7/4)^2=49/16,\qquad P_2=2\psi(40/19)^2=9409/2888.
\]
The second is larger: 9409·16−49·2888=9032>0. The ordered feasible vector y=(3,10/9) has budget 3+(9/10)(10/9)=4 and produces
\[
\psi(3)^2+\psi(10/9)^2
=9/4+(37/36)^2=4285/1296.
\]
This exceeds both: 4285·16−49·1296=5056>0; 4285·2888−9409·1296=181016>0. Thus I_{2,2}(f)^2≥4285/1296>max(P_1,P_2). No optimization assumption is necessary.

### Failure for every $n\ge2$ and $q>1$
Fix n≥2 and q>1. Define ψ_ε(t)=t on [0,1] and 1+ε(t−1) on [1,∞) with 0<ε<1. First examine the finite budget algebra at equal weights w_i=1 for i≤n, V=2n (equal weights are only a limiting device, not the final Λ). The kth prefix candidate to power q is
\[
P_k(\varepsilon)=k(1+\varepsilon(2n/k-1))^q.
\]
As ε↓0 this converges to k. Hence for sufficiently small ε>0, P_n>P_k for every k<n. For that fixed ε, the ordered vector y=(3,2,...,2,1) of n entries, with n−2 copies of 2 and sum 2n, is feasible. On [1,3], g=ψ_ε^q is strictly convex, since g''(t)=q(q−1)ε^2(1+ε(t−1))^{q−2}>0 on the interior with continuous endpoints. Therefore
\[
g(3)+(n-2)g(2)+g(1)>ng(2)=P_n.
\]
Now choose actual weights w_i=1−(i−1)δ for 1≤i≤n, for sufficiently small δ>0, e.g. require δ<1/(2n). They decrease strictly, are positive, and the same vector y remains feasible because each w_i≤1 and y_i≥0, so its cost is at most 2n. The finitely many prefix objectives kψ_ε(2n/W_k(δ))^q are continuous in δ at 0. The strict positive gap against their maximum thus persists for a sufficiently small positive δ. Extend λ_i=1/w_i for i≤n by λ_{n+j}=λ_n+j for j≥1; the infinite positive sequence increases strictly and the sum of reciprocals diverges by the harmonic comparison. Let φ=ψ_ε^{-1}, admissible as above, and choose f as the tent realizing V=2n. The strict inequality then holds for admissible data, as required. The construction proves failure for each separately fixed n,q, not just for some n and q.

### Why the known power-law case works
The finite budget polytope is a simplex: put d_i=y_i−y_{i+1}≥0 with y_{n+1}=0, so budget Σ W_i d_i≤V. Its vertices are the zero vector and k-prefix vectors y_1=...=y_k=V/W_k, y_{k+1}=...=0. If g=ψ^q is convex, the maximum of Σg(y_i) occurs at some vertex by convexity. If g is concave, monotone weights and y give Σw_i y_i≥(W_n/n)Σy_i by the elementary covariance identity Σ_{i,j}(w_i−w_j)(y_i−y_j)≥0. Jensen and monotonicity bound Σg(y_i)≤ng(V/W_n), attained at all-equal y_i. Thus both globally convex and globally concave g ensure the equality, covering ψ(t)=t^{1/p} (q/p≤1 or ≥1), in accordance with Wang's cited 2013 result. Our ψ_ε^q is strictly convex on either of two intervals but its slope jumps downward at1; global convexity/concavity is lost. No claim is made that these sufficient conditions characterize all gauges, and no new constant16 optimization is claimed.


## Related Work and scope

Wang’s q=1 and general factor-16 bound and Hormozi’s power-law case are established prior results. [Goodarzi, Hormozi and Memić (2017)](https://arxiv.org/pdf/1701.03843#page=8) use the factor-16 estimate in generalized Schramm settings. The present note refutes only the conjectured finite extremum, not the actual integral modulus or embedding theorem.

## AI Usage
OpenAI Dot constructed the counterexamples and drafted this note.

## AI Reviewers
A different OpenAI Dot agent independently checked the source, complete proof and scoped priority.
