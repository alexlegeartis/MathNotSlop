# Full proof

## Primary question, scope and prior

> **Paraphrase.** Does the joint inversion and path-length limit, including local moment generating functions, extend to infinite-split recursive and preferential trees? [Cai et al. (2017), Remark 6](https://arxiv.org/pdf/1709.00216v1#page=6).

Xing Shi Cai, Cecilia Holmgren, Svante Janson, Tony Johansson and Fiona Skerman, "Inversions in split trees and conditional Galton–Watson trees", arXiv:1709.00216v1 (submitted 2017-09-01), p6 Remark 6 and Eq. 1.10, Theorem 4 Eq. 1.11, https://arxiv.org/pdf/1709.00216v1#page=6 . v2 (2018-09-03) repeats as Remark 1.14 p7, https://arxiv.org/pdf/1709.00216v2#page=7 ; Theorem 1.12. Journal Combinatorics, Probability and Computing 28(3) (2019), 335–364, DOI10.1017/S0963548318000512. The authors cite Janson's infinite splitting law for random recursive trees and linear preferential attachment trees, then conjecture that contraction yields an analogue of their joint finite-branching Theorem 4. We prove exactly that analogue with all nondegenerate parameters of Janson's model, including unbounded branching, finite second-moment metric, joint local MGF convergence, and the precise countable smoothing equations. For the one-ball-per-node model the variables on balls and nodes coincide, as the source says immediately before Theorem 4. Random labels mean *fresh uniform independent relabeling of a tree*, not the insertion-order labels. Degenerate deterministic path excluded by the source's positive probability of a nontrivial split; we make no such claim there.

Janson, "Random recursive trees and preferential attachment trees are random split trees", arXiv:1706.05487v1 (2017), https://arxiv.org/pdf/1706.05487v1#page=3 Theorem 1.5 (also Corollaries 1.6–1.7), Section 2 GEM, and Lemma 4.1/Example 4.2 pp7–8, DOI journal Combinatorics, Probability and Computing 28 (2019), 81–99. He identifies the one-ball-at-each-node model and size-biased beta law. His Theorem 5.1/Corollary 5.2 are prior common-ancestor-square-mass results, not the joint inversion/total path length limit under consideration. Source's finite-branching root recursion, contraction method and random label independence are classical and expressly credited. Scalar path length limits known, e.g. Mahmoud (1991 recursive trees), Dobrow–Fill 1999, Panholzer–Prodinger 2007, Sulzbach 2017; do not claim new marginal path length. Lundblad–Wagner AofA 2026 DOI10.4230/LIPIcs.AofA.2026.2 relates the external and total path lengths in all linear PA models and cites prior scalar limits; no inversion in that paper. Albert–Holmgren–Johansson–Skerman 2020 DOI10.1007/s00453-019-00667-5 counts general permutations in split trees but explicitly assumes finite b in its split vector definition, and no full infinite-split joint limit is stated there. 2018 AofA conference version treats finite-dimensional split trees. Rösler's smoothing method and Broutin–Holmgren finite split tree path length are prior. The new proof addresses the exact infinite-dimensional entropy and local MGF controls rather than claiming the basic recursion, split representation, or scalar path length are new.

## Model and statement

Take ρ>0, χ+ρ>0, and let T_n be the rooted linear preferential attachment tree with n vertices: a new vertex attaches to v with probability proportional to χ d_v+ρ, where d_v counts children. If χ<0, assume ρ/|χ| is an integer at least 2, as in Janson; χ≥0 unrestricted (random recursive tree χ=0; standard PA χ=ρ). Put

  a=χ/(χ+ρ)<1,   γ=ρ/(χ+ρ)=1−a>0.

Multiplying all weights by the same constant normalizes to weights a d_v+γ, total current weight n−a. Independently of T_n use a uniformly random bijection of vertices with {1,...,n}, and count I_n = number of strict ancestor-descendant pairs with ancestor label larger. Write L_n=Σ_v depth(v), ℓ_n=E L_n. Let

 X_n=(I_n−E I_n)/n, Y_n=(I_n−L_n/2)/n, W_n=(L_n−ℓ_n)/n.

Set all three variables zero for n=0 for convenience. For n≥1, E I_n=ℓ_n/2, by the pair symmetry in the uniform labeling. Thus all three coordinates centered, X_n=Y_n+W_n/2.

Let V=(V_i)_{i≥1} have GEM(a,1−a) distribution (finite support if χ<0). Let U∼Uniform[0,1] be independent. Define entropy H(V)=−Σ_i V_i log V_i with 0 log0=0, μ=E H(V)=1/γ, D(V)=−γ H(V). The exact countable version of the source's (1.11), with s0=1, is

 X =_d Σ_i V_i X^(i) + U + D(V)/2,
 Y =_d Σ_i V_i Y^(i) + U−1/2,
 W =_d Σ_i V_i W^(i) + 1+D(V),

where all equations are joint; (X^(i),Y^(i),W^(i)) iid copies, independent of V,U. **Theorem:** there exists exactly one solution law in the centered finite-second-moment class on R³, and (X_n,Y_n,W_n) converges to it in Mallows d2 (=quadratic Wasserstein distance), and its joint moment generating functions converge on a neighborhood of the origin. All sums are well-defined in L². This covers the full two named classes at all admissible nondegenerate parameters and includes the actual stronger original local MGF assertion, not only weak convergence.

## Proof

### 1. Child splitting and exact mean depth

By Janson Theorem 1.5, ignore ordering and insertion labels. The distribution is that of a split tree, one ball/node: at a filled node each subsequent ball routes independently according to that node's independently sampled V. Thus conditional on root split vector V, the counts N_i of root-subtree sizes have the multinomial law of n−1 independent categorical samples with probabilities V_i. Only finitely many N_i>0. Given these counts (and V), the subtrees are independent copies of T_{N_i}, since conditional on root routing their own independent split vectors and internal routing generate independent trees of those sizes. We may couple all n by the same V and an infinite iid categorical stream. The sizes are N_i<n, Σ_i N_i=n−1.

We will need a precise asymptotic for ℓ_n. In the normalized growth model, Σ_v (a d_v+γ)=n−a. Each nonroot node contributes its parent's depth to Σ_v d_v depth(v), hence this sum is L_n−(n−1). Consequently the conditional mean of the next vertex's depth is

  1 + [Σ_v (a d_v+γ)depth(v)]/(n−a)
 =1+[L_n−a(n−1)]/(n−a)
 =(L_n+γ n)/(n−a).

Taking expectation and adding the old path length gives
  ℓ_{n+1}=(1+1/(n−a))ℓ_n+γ n/(n−a),  ℓ_1=0.
Equivalently
  ℓ_{n+1}/(n+1−a) = ℓ_n/(n−a) + γ n/[(n−a)(n+1−a)].
Use the exact identity
  n/[(n−a)(n+1−a)] = a/(n−a)+(1−a)/(n+1−a).
For fixed a<1, both harmonic sums differ from log n by a constant and O(1/n), by subtracting 1/j and summing the absolutely convergent O(j^{-2}) differences. Therefore
  ℓ_n/n = γ log n + c_a + r_n,   r_n=O_a(log(n+1)/n)→0.
The exact constant need not be computed; sup_{n≥1}|r_n|<∞.

### 2. Exact root recursions with independent centered toll

Denote by R_n the number of inversions between root and descendants. It is the root rank minus one, uniform on {0,...,n−1}. Given subtree sizes and shapes, the relative permutations inside each distinct subtree, the subsets of labels allocated to them, and the root label can be generated by first choosing the root label and disjoint subsets, then filling each subset in independent uniform order. Hence R_n is independent of all relative permutations and of the tree and splitting sizes. Jointly the subtree vectors in the recurrence use independent uniform permutations inside independent T_{N_i}, conditional on V,N. There is no cross-subtree inversion, because vertices in different root branches cannot be ancestors of each other.

Set Z_n=(Y_n,W_n), A_{ni}=N_i/n,
  B_n = ((R_n−(n−1)/2)/n, B^W_n),
  B^W_n=(n−1+Σ_i ℓ_{N_i}−ℓ_n)/n.
The exact vector distributional recurrence is
  Z_n =_d Σ_i A_{ni} Z^{(i)}_{N_i}+B_n.
This follows from I_n=R_n+Σ I_{N_i}^{(i)}, L_n=n−1+Σ L_{N_i}^{(i)}, jointly. Given V,N,R_n, the subtrees' Z variables are independent with the respective size laws. The toll is centered: first component by uniform root rank, second by the exact expected path length recursion across root subtrees. For a common coupling take independent U and R_n=floor(nU) (discard the probability-zero U=1 endpoint).

### 3. Countably many categories: entropy convergence and uniform local exponential integrability

Janson Lemma 4.1 says V_J has Beta(γ,1) law when conditional J is sampled with probabilities V_i. Thus for t<γ,
  E Σ_i V_i^{1−t} = E V_J^{−t} = γ/(γ−t).
Also E H(V)=E[−log V_J]=1/γ, H(V)<∞ almost surely, and s2=E Σ_i V_i²=γ/(γ+1)<1 (Example 4.2). All these identities are classical and the key beta law credited to Janson.

Let p_{ni}=N_i/(n−1) for n≥2, and c_n=(n−1)/n. Conditional on V, p_n is the empirical distribution of n−1 iid categorical observations J_ℓ. Simultaneous coordinate strong laws hold. Entropy lower semicontinuity from nonnegative series gives H(V)≤liminf H(p_n) (Fatou). For each n, nonnegativity of discrete relative entropy gives
  H(p_n) ≤ −Σ_i p_{ni} log V_i = (1/(n−1)) Σ_{ℓ=1}^{n−1} (−log V_{J_ℓ}).
The right side converges a.s. to H(V) by the conditional iid strong law, since that entropy is finite almost surely. This proves H(p_n)→H(V) a.s. even with infinite branching. Moreover Jensen on the exponential of the empirical average gives, for 0<t<γ,
 E exp[t H(p_n)] ≤ E[(1/(n−1))Σ_{ℓ=1}^{n−1} V_{J_ℓ}^{−t}]
 = γ/(γ−t).
It applies with no truncation of the infinitely many categories because the sample is finite and only positive probability categories can be sampled. It yields uniform moments of every finite power (and exponential bound) for H(p_n), hence L² convergence by UI. Entropy H(V) obeys the same exponential moment bound by Fatou.

The total path toll now has an elementary decomposition, using ℓ_k/k=γ log k+c_a+r_k and ℓ_0=0:
  B^W_n = 1−1/n − c_a/n − γ log n/n
          + γ Σ_i A_{ni} log A_{ni}
          + Σ_{N_i>0} A_{ni} r_{N_i} − r_n.
Since A_ni=c_n p_ni,
  Σ A_ni log A_ni=c_n log c_n−c_n H(p_n)
 → −H(V) a.s. and in L².
For the remainder, fix K so |r_k|≤ε for k>K. For any finite J0, every one of V_1,...,V_{J0} that is positive has N_i→∞ almost surely; those with V_i=0 contribute zero. Therefore
 limsup_n Σ_i A_ni 1_{0<N_i≤K} ≤ 1−Σ_{i≤J0}V_i, almost surely.
Let J0→∞ and then ε→0. This proves that Σ A_ni r_{N_i}→0 a.s.; it is bounded by sup|r_k| deterministically, hence also in L². Thus
  B^W_n → 1−γ H(V) = 1+D(V)
 in L². Its absolute value is bounded by C_a+γ H(p_n), for n≥2, by the exact decomposition and bounded r_k. At n=1 it vanishes. The first coordinate of B_n is bounded by 1/2 and converges uniformly under the chosen U coupling to U−1/2. Altogether B_n→B=(U−1/2,1+D(V)) in L², E B=0, and there exist δ>0 and M<∞ (fixed a) with
  sup_n E exp[δ ||B_n||] ≤ M.
For example choose δ<1 because exp[δ γ H(p_n)] is uniformly bounded for δγ<γ.

The weight coefficients converge in ℓ² almost surely: simultaneous coordinate convergence A_ni→V_i and Σ A_ni→1=Σ V_i imply ℓ¹ convergence by splitting into a fixed finite prefix and the residual tail. In particular EΣ_i(A_ni−V_i)²→0 by bounded convergence, since the norm is bounded by 4. These facts are exactly the missing uniform infinite-branch controls.

### 4. Full Mallows convergence in centered law space

Let F map a centered finite-second-moment distribution on R² to the law of Σ_i V_i Z_i+B, with the Z_i iid of that law, independent of V,U. Conditional on V, the terms are centered and independent, so partial sums Cauchy in L², and the limit exists in unconditional L² because EΣ_i V_i²=s2<1. The output is centered. Coupling iid coordinate pairs (Z_i,Z_i') having optimal (or arbitrarily near-optimal) quadratic transport cost, the cross terms vanish conditionally on V, and
  d2(F(ν),F(ν'))² ≤ s2 d2(ν,ν')².
Centered laws with finite second moment form a complete space in quadratic Wasserstein distance (mean-preserving property closed there). Banach's theorem gives the unique fixed point law Z=(Y,W). The full triple then is X=Y+W/2; its equations follow by adding the two equations with the same weights and toll. Conversely, for any centered finite-second-moment solution to the triple, the difference X−Y−W/2 satisfies the homogeneous smoothing equation. Taking second moments gives variance s2 times itself, forcing identically zero. Hence the triple law uniquely determined.

To prove convergence of finite-n laws rather than merely existence, let d_n=d2(law Z_n,law Z). For each possible finite N_i, couple Z_{N_i} with an independent copy of Z by an optimal transport, independently over i conditional on the counts. Such couplings exist for quadratic cost; indices are countable, so selecting one coupling per size introduces no measurability ambiguity. The copies of Z have their common law independent of the counts and V,U. Define Z_0=0. When passing from finite recurrence to the fixed point, the difference decomposes into
 Σ_i A_{ni}(Z_{N_i}^{(i)}−Z^{(i)})
 + Σ_i (A_{ni}−V_i) Z^{(i)}
 + (B_n−B).
Use Minkowski and conditional centering to get
  d_n ≤ [EΣ_i A_{ni}² d_{N_i}²]^{1/2}+e_n,
  e_n ≤ ||Z||_{L²}[EΣ_i(A_{ni}−V_i)²]^{1/2}+||B_n−B||_{L²}→0.
All coefficients nonnegative and n_i<n. By exact multinomial second moments conditional V,
 EΣ_i A_{ni}²=((n−1)+(n−1)(n−2)s2)/n² ≤ (1+s2)/2 =:κ²<1, for n≥2.
Indeed it is bounded above by replacing n−1 with n in the expression to obtain s2+(1−s2)/n. The recurrence implies d_n uniformly bounded: let E0=sup_n e_n<∞, and induct with D≥max(d_0,d_1,E0/(1−κ)). For fixed K,
 Σ_{N_i≤K} A_{ni}² ≤ (K/n)Σ_i A_{ni}≤K/n
 deterministically. Let D∞=limsup_n d_n. Split the expectation of the square at N_i≤K, where the bounded d_n contribution vanishes with n; at larger sizes its contribution is ≤κ² (sup_{j>K} d_j)². Hence limsup_n d_n≤κ sup_{j>K}d_j, and letting K→∞ yields D∞≤κ D∞, so D∞=0. Linear continuous maps preserve W2 convergence, so the exact triple (X_n,Y_n,W_n) converges in d2.

### 5. Joint moment generating convergence: a uniform small-argument bound

The source theorem also requires local MGF convergence, which does not automatically follow from W2. Let M_n(t)=E exp[t·Z_n] for t∈R². We prove constants K>0,t0>0 (dependent only on a) with
  M_n(t)≤exp(K||t||²)  for all n and ||t||≤t0.

Write S_n=Σ_i A_{ni}²≤1. For n≥2, E(1−S_n)≥c=1−κ²>0 from Section 4. By Section 3, for some δ>0, sup_n E exp(δ||B_n||)<∞. In particular
  C= (1/2) sup_n E[(||B_n||+1)² exp((δ/2)(||B_n||+1))]<∞.
Choose K>(C+1)/c and t0≤min(δ/2,1/K) strictly positive. For n≥2 put D_n(t)=t·B_n−K||t||²(1−S_n). Then E D_n(t)=−K||t||² E(1−S_n)≤−Kc||t||²; also |D_n(t)|≤||t||(||B_n||+1), because K||t||≤1. For real x, e^x≤1+x+(x²/2)e^{|x|}. Taking expectation gives
  E e^{D_n(t)} ≤ 1−Kc||t||²+C||t||²≤1.
This handles correlation of toll with the split sizes without any unjustified independence.

Now induct on n. At n=0,1 all Z_n coordinates vanish. For n≥2, conditional on V,N,R_n the subtree variables are independent; since A_{ni}≤1 and N_i<n, the induction hypothesis yields
 M_n(t)=E[e^{t·B_n}∏_i M_{N_i}(A_{ni}t)]
 ≤E exp[t·B_n+K||t||² S_n]
 =exp(K||t||²) E exp[D_n(t)]
 ≤exp(K||t||²).
The product includes only finitely many nonempty children, so no issue with infinite products. The asserted bound holds for every n.

For ||t||≤t0/2, E exp[2t·Z_n] is uniformly bounded, and therefore e^{t·Z_n} is uniformly integrable. Weak convergence from Section 4 and UI imply M_n(t)→E exp[t·Z]. The limit has same local finite exponential moments. For the full triple, t·(X_n,Y_n,W_n)=(t_X+t_Y)Y_n+(t_X/2+t_W)W_n; these arguments lie in the stated neighborhood when the original t is sufficiently small. Thus the original exact joint MGF convergence clause holds. This completes the countably infinite split extension.

### Optional simple consequences and scope

Cov(Y_n,W_n)=0 for every n because E[Y_n |T_n]=0; the limiting covariance vanishes by W2 convergence. Alternatively, in the smoothing equations U is independent of V and the toll cross term has zero covariance. Taking the Y-variance recurrence gives Var(Y)=1/[12(1−s2)]=(1+γ)/12=(2−a)/12. The second-moment relations are consequences of the source's already-known inversion variance identity and Janson's common-ancestor result as well; we do not claim them independently new. For W, Var(W)=γ² Var(H(V))/(1−s2) from the same recurrence. No claim the joint law is Gaussian or independent, no exact density claimed. Recursive trees correspond to a=0, standard PA to a=1/2. The finite-arity case χ<0 is already covered by the original finite-dimensional theorem after Janson's representation; included only to unify, not separate count. Degenerate path χ+ρ=0 excluded.


## Review and scope

Holmgren's 2021 related survey, DOI 10.1007/978-3-030-76657-3_2, discusses split-tree characteristics; its complete text was unavailable for our examination. The proof is of the joint infinite-split limit in the stated preferential attachment family, not a result for arbitrary infinite split laws or global MGF convergence.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot. No human or proof-assistant verification claimed.

