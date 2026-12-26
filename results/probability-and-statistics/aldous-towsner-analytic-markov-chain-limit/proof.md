# Corrected analytic compactification of bounded reversible Markov chains

Status: complete independent proof and literal-normality counterexample; independently reviewed by root OpenAI Dot on 26 December 2026. One historical method question, not a separate count for a correction. The related original Aldous topology question (slide 5) has separate internal and Zhang 2026 coverage.

## Exact source and scope

David Aldous, *Limits for processes over general networks*, 2018 slides, slide 4, https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=4. After describing sampled density arrays and Towsner's logical proof, asks for a “standard” proof. Slide 1 specifies symmetric network chains with uniform stationary law; slides 2–3 describe positive-time symmetric stochastic kernels on [0,1] and sampled transition densities. His preceding broader dichotomy language is not used as a substitute for Towsner's exact boundedness condition.

Henry Towsner, *Limits of sequences of Markov chains*, Electron. J. Probab. 20 (2015), paper 77, 1–23, DOI 10.1214/EJP.v20-4188; arXiv:1404.3815 (15 April 2014), https://arxiv.org/pdf/1404.3815#page=10. Definition 2.5: irreducible reversible finite continuous-time chains, normalized by G_n(1)=2 and sup_n G_n(t)<infty for every t>0, where G_n(t)=tr P_n(t). Definition 2.6 requires stochasticity, symmetry, Chapman–Kolmogorov including diagonal, finite integrated diagonal, exact normality G(1)=2, L2 continuity. Theorem 3.4: if the sampled density arrays of a bounded sequence converge in distribution, there exists a pseudofinite chain realizing the limit. The final published PDF is independently indexed at https://citeseerx.ist.psu.edu/document?doi=a00ba9aeb7a93296cbeb66bb6bc874cefba850ab&repid=rep1&type=pdf#page=4 (Definition 2.6), #page=10 (Theorem 3.4), #page=13 (claims limiting eigenfunctions have L2 norm one and are orthogonal). Direct publisher PDF redirects/blocked, but exact journal pages and journal metadata are visible in index. The arXiv primary matches exactly.

Jianrui Zhang, *Topological Realization, Ray–Knight Compactification, and Branch-Point Obstructions for Pseudofinite Reversible Markov Chains*, arXiv:2612.34790v1 (submitted 21 Dec 2026; PDF dated 22 Dec), §8.2 Question 2 p32, https://arxiv.org/pdf/2612.34790#page=32, explicitly asks for analytic proof directly on ([0,1],B,Leb) by spectral extraction etc. The source §1 pp2–3 adopts original G(1)=2. Its main theorem is about topological realization of already-defined pseudofinite chains; not our target. It explicitly declares the analytic task open. Existing MathNotSlop card \`aldous-towsner-feller\` (slide 5), actual main blob 786eceba8177f83644aec821340befe6da81a698, has a Polish row-factor realization given a pseudofinite chain, not subsequence extraction. Its equal-block three-state witness retains normalization and is different from the vanishing-block example below.

The original normalized assertion is false: trace may escape through a vanishing-mass set. The repaired exact analytic theorem retains every property of Definition 2.6 except the unjustified equality at time one, and provides a necessary and sufficient condition for that equality. This answers the standard-proof request in the natural precise sense, with a counterexample to the literal normalized theorem. No claim about all no-cutoff sequences, topology/Feller realization, GHP convergence, or inverse approximation Theorem 3.5.

## 1. Counterexample even on uniformly weighted growing symmetric networks

For n≥4, partition n states into blocks of sizes 1,1,n−2. Let R be the orthogonal projection averaging over all n states, S the projection averaging within each block; use uniform stationary law. Then RS=SR=R. Let
\[
 a_n=e^{-\lambda_n}=\frac1{2+(n-3)e^{-n}},\qquad
 Q_n=\lambda_n(R-I)+n(S-I).
\]
Q_n has nonnegative off-diagonal entries and zero row sums; it is symmetric and irreducible since λ_n>0 and global-reset transitions are positive. Exact transition matrix:
\[
 P_{n,t}=R+a_n^t(S-R)+a_n^t e^{-nt}(I-S).
\]
Thus
\[
 G_n(t)=1+2a_n^t+(n-3)a_n^t e^{-nt},\quad G_n(1)=2,\quad
 \sup_n G_n(t)\le 3+\sup_n n e^{-nt}<\infty.
\]
For x,y in the big block, the density relative to the stationary law is
\[
 nP_{n,t}(x,y)=1+a_n^t\left(\frac n{n-2}-1\right)
 +a_n^te^{-nt}\left(n{\bf1}_{x=y}-\frac n{n-2}\right).
\]
The right hand side tends to 1 uniformly for all x,y in the large block and t≥a for any a>0, including x=y. Any fixed finite list of independent uniform sampled vertices belongs to that block simultaneously with probability tending to one. Hence all sampled density arrays converge to constant 1, even in compact-open positive-time topology. Any realization has sampled diagonal p_1(X,X)=1 a.s., impossible if its integral is 2. This directly disproves Theorem 3.4 as printed, including the original symmetric-network regime. A three-state fixed-size alternative uses π_n=(1−2/n,1/n,1/n) and reset semigroup P_t=2^{-t}I+(1−2^{-t})R; the growing uniform example is stronger.

The exact issue in source §5 is preservation of L2 inner products by an ultraproduct standard-part limit, despite mere L2 boundedness (published p13 immediately before Lemma 5.4). Square mass can escape; the diagonal normalization in Lemma 5.6 therefore fails. This does not invalidate the natural unnormalized limit statement, established next.

## 2. Repaired theorem

For any finite irreducible reversible continuous-time Markov chains with stationary laws π_n and sup_n G_n(t)<infty for each t>0, the sampled density arrays admit a subsequence converging in finite-dimensional law (indeed for every finite set of sampled indices, jointly as continuous functions on (0,infty) with compact-open topology). Every convergent subsequence has a representation by a positive-time symmetric stochastic kernel on a standard Borel probability space, with Chapman–Kolmogorov including the diagonal, L2 continuity for t>0 and finite integrated diagonal. The representation can be pulled back to ([0,1], B, Leb). On its canonical coordinate factor it is a strongly continuous Markov semigroup with identity at t=0. If the finite chains are normalized G_n(1)=2, the limit trace satisfies 1≤G(1)≤2, and equality holds exactly when the diagonal random variables p_{n,1}(X_n,X_n) along that convergent sequence are uniformly integrable. In fact equality to the limiting finite trace at any positive time implies equality and uniform integrability at every positive time along any fixed extracted spectral subsequence; a deficit comprises whole limiting spectral multiplicities.

### 2.1 Coordinate compactness and array convergence

Write the reversible finite spectral expansion
\[
 p_{n,t}(x,y)=\sum_{i\ge0}e^{-\alpha_{ni}t}\phi_{ni}(x)\phi_{ni}(y),
 \quad 0=\alpha_{n0}\le\alpha_{n1}\le\cdots,\quad \phi_{n0}=1,
\]
orthonormal in L2(π_n); pad missing eigenvalues by +infty and missing functions by zero. Extract α_ni→α_i in [0,infty] simultaneously by diagonal selection. For t>0,
\[
 \sum_{i\ge m}e^{-\alpha_{ni}t}
 \le e^{-\alpha_{nm}t/2}\sum_{i\ge m}e^{-\alpha_{ni}t/2}
 \le B_{t/2}^2/(m+1),
 \quad B_s=\sup_n G_n(s).
\]
The last bound uses (m+1)e^{-α_nm t/2}≤G_n(t/2). Thus every retained finite α has finite multiplicity, ∑ e^{-α_i t}<infty, and finite trace G_n(t)→∑_{i∈I}e^{-α_i t} along this subsequence, I={i:α_i<infty}. For each i∈I, by eventual existence Eφ_ni(X_n)^2=1; initially padded zeros cause no issue. 

The law μ_n of V_n=(φ_ni(X_n))_{i∈I}, X_n~π_n, is tight in the countable product R^I. Indeed choose coordinate bounds M_i with Σ M_i^{-2}<ε and use the union/Markov bound; product boxes are compact. By Prokhorov extract μ_n⇒μ. Write v_i for coordinate functions in L2(μ); v_0=1, E v_i=0 for i>0 by uniform integrability in L1. For finite c, Portmanteau gives
\[
 \|\sum_i c_i v_i\|_{L^2(\mu)}^2\le\sum_i|c_i|^2.
\]
Hence A:ℓ²(I)→L²(μ), Ae_i=v_i, is a contraction. Let C=A*A, 0≤C≤I and D_t=diag(e^{-α_i t}).

Define
\[
 k_t(v,w)=\sum_{i∈I}e^{-\alpha_i t}v_iw_i.
\]
On a common full μ set each ∑ e^{-α_i a}v_i² is finite for every rational a>0 by its expected bound B_a. There the expansion is absolutely and locally uniformly convergent in t, by Cauchy–Schwarz. This includes the same-state diagonal.

For any finite number of independent sampled states and any interval [a,b]⊂(0,infty), the expected absolute supremum of each tail past m is at most \(\sum_{i\ge m}e^{-α_{ni} a}\), by Cauchy–Schwarz for all sampled pairs incl same index. The same holds for the limiting series. Each finite retained-coordinate sum converges in law in C([a,b]) by joint weak convergence of iid samples and α_ni→α_i. Terms among finitely many i with α_i=+infty converge to zero in expected supremum. Uniform tail bound proves joint convergence of all finite sampled arrays in C_loc((0,infty)) to k. If originally an array converges, its limit is this same law. In particular k_t≥0 for μ⊗μ almost all pairs for rational t, and hence all t by path continuity. Diagonal always nonnegative. Replace negative values on the fixed pair-null set by zero (or use max(k,0)), preserving the array and all a.e. kernel identities, including diagonal because the diagonal was already nonnegative. Use a fixed full-measure set on which rows of this exceptional pair set are μ-null; outside the initial good-coordinate set define density 1 if necessary, with no change in equivalence classes.

The integral operator on L²(μ) is T_t=A D_t A*. This follows by norm convergence of finite operators, since ||A||≤1 and D_t Hilbert–Schmidt. Kernel is in L²(μ⊗μ); one may factor the HS estimate ||A D_t A*||_HS≤||D_t||_HS, identify it with pointwise convergent finite sums via L² norm. As A*1=e_0 and v_0=1, T_t1=1. It is positive as an operator on nonnegative functions by kernel nonnegativity; a symmetric stochastic contraction on L². L² continuity at positive times follows dominated convergence in ∑(e^{-α_i t}−e^{-α_i s})².

### 2.2 Semigroup without lost-mass assumptions

Fix a bounded continuous cylinder function f on R^I and let f_n=f(V_n). For i∈I,
\[
 a_{ni}(f)=E[f(V_n)\phi_{ni}(X_n)]\to E_\mu[f(v)v_i]=a_i(f)
\]
by weak convergence and bounded L² coordinate norms (the integrands have uniformly integrable absolute value). The finite-chain output
\[
 P_{n,t}f_n(X_n)=\sum_i e^{-\alpha_{ni}t}a_{ni}(f)\phi_{ni}(X_n)
\]
converges jointly in law with V_n and with any finite collection of such outputs to T_t f(V), V~μ. Indeed truncate finitely; the tail squared L² norm is bounded by \(\|f\|_\infty^2 e^{-2\alpha_{nm} t}\) by finite orthonormality; limiting tail similarly by the contraction A and bound ||A*f||₂≤||f||₂; discarded α_i=infty terms vanish in L². The finite outputs are bounded by ||f||∞ and so are their limits. For bounded cylinder f,g the finite reversible semigroup identity yields, on taking bounded expectations,
\[
 \langle g,T_{s+t}f\rangle=\langle T_sg,T_tf\rangle.
\]
The cylinder space is dense in L²(μ) by generation of the Borel sigma-field and standard approximation of finite-coordinate bounded measurable functions. All operators are bounded; therefore T_{s+t}=T_s T_t for all s,t>0.

### 2.3 Diagonal Chapman–Kolmogorov despite lost squared mass

For each t>0 the identity T_{2t}=T_t² implies
\[
 A D_t(I-C)D_t A^*=0,\qquad
 (I-C)^{1/2}D_t A^*=0 .
\]
Let H_1=ker(I−C), a closed subspace of ℓ²(I). For a.e. v, u_t(v)=D_t v∈ℓ²(I); it is Bochner square integrable since \(\int\|u_t(v)\|²d\mu\le\sum_i e^{-2α_i t}\). For every f∈L²,
\(\int u_t(v) f(v)d\mu=D_t A^*f\in H_1\).
Thus the orthogonal projection onto H_1^\perp applied to u_t is zero a.e., by testing each countably many basis scalar coordinates against all L² test functions. Take a common full measure set over rational t. Norm continuity of u_t(v) for positive t (dominate locally by the summable squared coordinates at a smaller rational time) gives \(u_t(v)\in H_1\) for every t>0 on that set. Consequently the following identity holds for any two good points v,w (including v=w), at all s,t>0 before the null-pair nonnegativity modification:
\[
 \int k_s(v,y)k_t(y,w)d\mu(y)
 =\langle A u_s(v),A u_t(w)\rangle
 =\langle u_s(v), C u_t(w)\rangle
 =\langle u_s(v),u_t(w)\rangle
 =k_{s+t}(v,w).
\]
For a.e. good v, the modification of negative values does not affect its row as an L² function for any time, by the common null-pair set and symmetry. Thus both diagonal and off-diagonal Chapman–Kolmogorov hold exactly in the source's a.e. sense. This argument does not assume the limiting eigenfunctions are orthonormal.

### 2.4 Effective identity at zero and the lost-spectrum classification

The strong limit as t↓0 is T_0=A A*. It is a positive, constant-preserving, selfadjoint contraction. The semigroup law plus strong continuity at zero of the constructed family gives T_0²=T_0 (take equal times down to zero). The closed range of this projection equals closure of range A, by ker(AA*)=ker A*; thus every coordinate v_i is fixed. For any real fixed f∈L², positivity gives |f|≤T_0|f| and equal integrals via selfadjointness and constant preservation, so |f| and all clippings of f are fixed. Every bounded fixed real f has T_0 f²≥f² by the Markov Jensen inequality, and equal integrals again imply equality. Jensen may be proved directly by applying positivity to (f−r)² for each rational r and taking the supremum of tangents to x². Polarization gives closure of bounded fixed functions under multiplication. Taking bounded continuous functions of the clipped coordinate functions by polynomial approximation, then bounded measurable functions by a monotone class argument, shows that all cylinder functions are fixed. Density yields T_0=I on L²(μ). This proves strong continuity at zero on the coordinate factor.

Now AA*=I means C=A*A is the orthogonal projection onto range A*. The identity (I−C)D_t A*=0 above proves that D_t maps range A* into itself, so selfadjoint D_t commutes with C. It follows that C is the orthogonal direct sum of projections on the finite-dimensional rate groups \(\{i:\alpha_i=\alpha\}\): individual matrix entries C_ij vanish whenever α_i≠α_j, since D_t diagonal and exponential strictly injective for t>0. Restrict D_t to range A*, and transport by A, to obtain an orthonormal spectral representation. This also establishes the precise integer-valued loss in each limiting eigenvalue multiplicity. For the main corrected existence theorem, the projection step is optional, but it makes the lost trace especially clear.

### 2.5 Exact trace and uniform-integrability repair

Tonelli gives
\[
 G(t)=\int k_t(v,v)d\mu=\sum_{i\in I}e^{-\alpha_i t}\|v_i\|_2^2
 =\mathrm{tr}(D_t C)
 \le\sum_{i\in I}e^{-\alpha_i t}=\lim_n G_n(t).
\]
The right limit is along the spectral extraction, and the difference is
\(\sum_\alpha e^{-\alpha t}(m_\alpha-r_\alpha)\), where m_α≥r_α≥0 are integer multiplicities before/after projection. The constant 1 coordinate survives; no finite-time positive trace preservation can hold at one time and fail at another along this subsequence, since every finite exponential weight is strictly positive.

If G_n(1)=2, the nonnegative diagonals Y_n=p_{n,1}(X_n,X_n) converge in law to Y=k_1(V,V) and their means equal 2. By the standard criterion for nonnegative random variables converging in distribution, E Y=2 iff (Y_n) uniformly integrable. For clarity: bounded truncation E(Y_n∧R)→E(Y∧R); the positive excess equals 2−E(Y_n∧R), so convergence of means gives vanishing limiting tail and then uniform integrability after finitely many exceptions. Conversely UI allows passing expectations. The criterion applies to every already-convergent array sequence, independent of extraction because the law of diagonal Y is fixed. Along a fixed extracted spectral subsequence the same criterion at any t uses convergence of G_n(t), proving UI at every t iff no trace defect. 

Finally μ on R^I is a standard Borel probability. It is the pushforward of Lebesgue measure by a measurable map from [0,1] (standard random-variable realization on a nonatomic probability space, e.g. via a Borel injection into [0,1] and quantiles). Pull back k_t through this map in both variables, including diagonal, to obtain the desired direct analytic construction on ([0,1],B,Leb), with correct positive-time CK and properties. The time-zero operator on this atomless carrier can be a conditional projection, not identity; on the coordinate factor the preceding proof gives identity. This distinction is intrinsic, as the existing topology note also shows.

Thus the normalized statement cannot be proved under the printed hypotheses. With exact necessary UI added, it has a purely standard proof; without UI, the natural measure-theoretic compactification survives with trace ≤2.

## Priority and provenance

Exact source confirmed for 2018 historical question and modern Dec2026 reposing. Searches for Towsner/Markov chain limits/normality/uniform integrability/pseudofinite counterexample, standard analytic proof, aiXiv, Zenodo, EulerSolve, and exact current MathNotSlop main reveal no matching correction (main only separate topology note). Zhang's recent primary paper explicitly leaves the question open and assumes normalization. Classical spectral expansion is Towsner's own starting point; this note credits it and supplies the lost-mass-safe analytic compactness and exact obstruction. Fresh complete LTS and direct ProbXiv pending sibling check. No claim of absolute firstness.

AI Usage: OpenAI Dot probability research subagent developed the vanishing-block counterexample and analytic extraction with contraction Gram operator, semigroup passage, diagonal CK and UI criterion. Root independent review passed; exact primary, counterexample, spectral tail and all analytic arguments checked. No independent human or formal verification claimed. No Git.

Final exact external catalogue screen supplied independently at 09:33:15 UTC: official full LTS 91,274 solved rows zero exact source/author/ultraproduct/Markov limit match; ProbXiv official q=Towsner total zero, no comments; complete EulerSolve 482-paper index exact Towsner/ultraproduct/2612.34790 all zero, related other Aldous topics distinct. Main actual 786eceba... only slide5 topology note. Targeted external/aiXiv/Zenodo searches no matching prior correction. No exhaustive firstness claim.
## Independent AI review
26 December 2026: root independently checked actual Aldous slide 4, Towsner Definitions 2.5, 2.6, 2.13 and Theorem 3.4, Zhang2026 Question 2; vanishing blocks, spectral tail, contraction A, semigroup bounded cylinder tests, diagonal CK via ker(I−C), projection range and exact UI classification all passed.
