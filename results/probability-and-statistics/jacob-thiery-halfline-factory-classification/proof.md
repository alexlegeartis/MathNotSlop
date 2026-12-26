# Jacob–Thiery (2014/2015): exact class of nonnegative unbiased mean transforms on a half-line

## 1. Original source and result

Pierre E. Jacob and Alexandre H. Thiery, *On nonnegative unbiased estimators*, Annals of Statistics **43**(2) (2015), 769–784, DOI [10.1214/15-AOS1311](https://doi.org/10.1214/15-AOS1311). The explicit conjecture appears at least in arXiv:1309.6473v2 (12 May 2014), §3.1 p.10, [primary](https://arxiv.org/pdf/1309.6473v2#page=10); the published version arXiv:1309.6473v4 (1 April 2015) retains it in §3.1 p.11 [primary](https://arxiv.org/pdf/1309.6473v4#page=11). v1 Sep 2013 did not contain the indexed conjecture. Thus date the explicit problem 2014, published 2015. v4 source Definition 2.1–2.2 pp.6–7 [primary](https://arxiv.org/pdf/1309.6473v4#page=7): algorithm is a family of measurable real output maps and binary stopping maps on finite input sequences plus independent Uniform(0,1) auxiliary randomization; stopping time is at least 1, nontermination has infinite output; an f-factory must produce a nonnegative integrable output Y with EY=f(E X) for EVERY input law on X with finite first moment, and terminates almost surely. No uniform operations or moment bounds on Y other than its first moment; no computability model imposed on f or on the maps. A single uniform can provide independent auxiliary coins via interlacing binary digits, as the source says.

On X=[a,∞), their Eq.(3.1) defines F as the finite-valued functions Σ_{k≥0} c_k(x−a)^k with c_k≥0. C is all functions admitting an f-factory on this half-line. They prove F⊆C and say **“we conjecture F=C”** (v4 p.11). They separately prove monotonicity necessary (Lemma 3.1), and Theorem 3.1 characterizes continuous functions on a bounded interval. Their introductory sentence to §3.2 asserts necessity of continuity, but the stated theorem itself explicitly assumes continuity.

**Answer: F⊊C, and an exact characterization holds.** By translating inputs to X−a, it suffices to take a=0.

**Theorem.** A finite function f:[0,∞)→[0,∞) admits a Jacob–Thiery f-factory if and only if either f≡0, or:

1. f is nondecreasing;
2. f is lower semicontinuous (equivalently, for a nondecreasing f, left-continuous on (0,∞); no right-continuity at 0 required);
3. there exist c>0 and an integer m≥0 such that f(x)≥c min{x^m,1} for all x≥0; at m=0 use x^0=1 even at zero.

Further, an admissible f has a factory whose entire input sample count is selected before sampling, independent of the input law. Its sample count T can have E exp(sT)<∞ for every fixed s>0 simultaneously. This is purely an existence statement about input draws; no practical bound on variance of Y, deterministic computation, or expected runtime is asserted. For a=0, f(x)=x/(1+x) is a smooth bounded nonconstant member of C, disproving F=C; a direct explicit factory appears below. For general a the same holds with x replaced by x−a. The complete classification and continuity clarification accompany the single conjecture.

## 2. Explicit rational counterexample (elementary and implementable)

Take f(x)=x/(1+x). Let µ=E X<∞ and a_j=E min(X,j), a_0=0. By monotone convergence a_j↑µ. For each j≥1,
\[
 f(a_j)-f(a_{j-1})=\frac{a_j-a_{j-1}}{(1+a_j)(1+a_{j-1})}.
\]
Each factor has a nonnegative unbiased finite-input estimator. For first factor use D_j=min(X,j)−min(X,j−1) in [0,1]. For reciprocal of 1+a_k where 0≤k≤j, take L=j+1, an independent K≥0 with q_k(n)>0, e.g. q_k(n)=2^{-n-1}, and
\[
 R_k=\frac{1}{L q_k(K)}\prod_{i=1}^{K}\left(1-\frac{1+\min(X_i,k)}{L}\right).
\]
Empty product is one, all factors nonnegative, E R_k=L^{-1}Σ_{n≥0}(1−(1+a_k)/L)^n=1/(1+a_k); convergence since 1+a_k∈[1,L]. Use independent blocks for D_j,R_j,R_{j−1}. Randomize j≥1 with π_j>0 (e.g. 2^{-j}), return D_j R_j R_{j−1}/π_j. Tonelli and telescoping give E output=f(µ), exactly. Every output finite a.s., with finite samples and measurable maps. Hence C contains bounded nonconstant f; F cannot, since any positive coefficient of degree≥1 forces divergence at infinity. The geometric-series reciprocal on bounded input is already in source §3.2 (v4 p.13); random unbiased summation prior Eq.(1.2). Novel mechanism is cap telescoping of positive increments, allowing unbounded input support, not a new reciprocal factory.

## 3. Necessity of exact characterization

Monotonicity is exactly Jacob–Thiery Lemma 3.1. For completeness use point mass at x and contaminations: if y>x, choose iid X'=x with probability 1−ε and x+(y−x)/ε with probability ε, yielding E X'=y. When the original point-mass factory stops by N and no contamination occurs in the first N inputs, its output is identical on the two coupled runs with common auxiliary U. Hence
\[
 f(y)\ge (1-\epsilon)^N E[Y_x\,1_{T_x\le N}].
\]
Send ε→0 and then N→∞, giving f(y)≥f(x). This avoids any regularity assumptions. Swapping sign of input gives the symmetric upper-bounded half-line result.

For LSC and endpoint floor, fix M>0 and restrict to the two-point family X=M B, B∼Bern(p), p∈[0,1]. Let w be any binary word of length n≥1, with r ones. Define
\[
 c_w =\int_0^1 1_{\{T(u,Mw)=n\}}\phi_n(u,Mw)\,du.
\]
The condition T=n only depends on the word and U. At p=1/2 every finite word has positive probability; nonnegativity and finiteness of E output imply c_w is finite and nonnegative (negative output on that word only on null set of U). Therefore, at every p including endpoints (0^0=1),
\[
 f(Mp)=\sum_{n\ge1}\sum_{w\in\{0,1\}^n}c_w p^{r(w)}(1-p)^{n-r(w)}.
\]
Tonelli and a.s. termination justify the identity (null sets countable). Every finite partial sum is continuous and nonnegative, and the sums increase pointwise, so f on [0,M] is lower semicontinuous. M arbitrary gives LSC on the half-line. This cylinder representation is explicitly already in source v4 p.13 proving Theorem 3.1; the LSC rather than continuity consequence is crucial.

If f(0)>0, monotonicity gives c=f(0),m=0. Otherwise f(0)=0 and f is not identically zero, choose x*>0 with f(x*)>0 and M>x*. Some word in the above sum has c_w>0 because p*=x*/M∈(0,1). Its r must be ≥1, since f(0)=0 excludes all-zero words with positive coefficients. For 0≤p≤1/2, f(Mp)≥c_w 2^{-(n-r)}p^r. Thus f(x)≥C x^r on [0,M/2]. Take r0=min{M/2,1}>0. Monotonicity gives for x≥r0 the bound f(x)≥C r0^r>0; combining gives f(x)≥c min{x^r,1} for a sufficiently small c>0. Necessity proved, including positivity at every x>0. No f with flat zero interval after 0 or superpolynomial vanishing at 0 is possible.

## 4. Positive-polynomial expansion lemma (self-contained)

Let R:[0,1]^2→(0,∞) be finite, lower semicontinuous, and satisfy R≥c0>0. R need not be bounded above. Then R is a sum of countably many polynomials P_i of the form
\[
 \sum_{u,v=0}^{d_i} b_{iuv}{d_i\choose u}p^u(1-p)^{d_i-u}
 {d_i\choose v}q^v(1-q)^{d_i-v},\quad b_{iuv}\ge0,
\]
pointwise for all p,q, including vertices. Such polynomials are nonnegative expectations of the table b_{i,K,L} for independent K∼Bin(d_i,p), L∼Bin(d_i,q). (Same proof in any dimension.)

To prove the lemma, define R_n(z)=inf_{y∈[0,1]^2}(R(y)+n||z−y||). Since R is finite positive on compact cube, R_n is finite, n-Lipschitz and lower bounded by c0. R_n≤R and nondecreasing in n. It converges upward to R: near-minimizing y_n with error 1/n has n||z−y_n||≤R(z)−c0+1/n, hence y_n→z; LSC gives liminf R_n(z)≥R(z). Set G_n=(1−2^{-n})R_n, G_0=0. The differences D_n=G_n−G_{n-1} are continuous and D_n≥2^{-n}c0 (n=1 included). Sum D_n=R.

Each strictly positive continuous D on cube has a positive Bernstein decomposition. Let Rem_0=D. Given Rem_k positive continuous, uniform Bernstein approximation permits a degree d such that |B_d Rem_k−Rem_k|≤(min Rem_k)/4. Indeed B_d Rem_k(z) is its expectation at independent binomial empirical proportions based on d draws each; uniform convergence follows uniform continuity and the uniform coordinate variance ≤1/(4d), via Chebyshev and boundedness. Define P=(1/2)B_d Rem_k, which has positive Bernstein coefficients. Pointwise (3/8)Rem_k≤P≤(5/8)Rem_k, so Rem_{k+1}=Rem_k−P is strictly positive continuous and ≤(5/8)Rem_k. Induction yields uniform convergence of the series of P to D. Apply to each D_n and enumerate the countable doubly indexed P. This proof uses only classical Bernstein approximation and positive rescaling, no appeal to hard Bernoulli-factory theorem. In particular it works for R unbounded and merely LSC.

## 5. Sufficiency for arbitrary input law on [0,∞)

Assume nonzero f satisfies conditions 1–3. h(t)=c min(t^m,1) is continuous and nondecreasing, h≤f. Construct the continuous nondecreasing left approximants C_j(t)=inf_{s≥0}(f(s)+j|t−s|), j≥1. They are j-Lipschitz, finite, ≥0 and C_j↑f by exactly the same approximate minimizer proof as in §4 (noncompact domain causes no issue since candidate s=t bounds and forces s_j→t). Monotonicity in t holds because in the infimum s>t cannot improve on s=t (f is nondecreasing); for t2≥t1 the terms s≤t1 increase with t, while t1<s≤t2 have f(s)≥f(t1)≥C_j(t1). Set H_j=max(h,C_j), G_j=(1−2^{-j})H_j, G_0=0. All continuous nondecreasing functions of t≥0, G_j(t)↑f(t), and
\[
 G_j-G_{j-1}\ge 2^{-j}h.
\]

For each input law with finite mean µ, let a_j=E(X∧j), a_0=0. Then G_j(a_j) is nondecreasing in j and tends to f(µ): upper bound f(µ); for each k fixed and j≥k, G_j(a_j)≥G_k(a_j)→G_k(µ) by continuity, then sup over k equals f(µ). Therefore
\[
 f(\mu)=\sum_{j\ge1} \big[G_j(a_j)-G_{j-1}(a_{j-1})\big].
\]
Each increment is nonnegative, and it remains to represent it independently of the unknown distribution.

For a fixed j, use independent input draws and uniforms to generate independent Bernoulli coins with biases p=a_j/j and q=a_{j-1}/j. Specifically, flip success if U≤(X∧j)/j or U≤(X∧(j−1))/j, respectively. True p≥q, but extend increment to all (p,q)∈[0,1]^2:
\[
 g_j(p,q)=G_j(j\max(p,q))-G_{j-1}(j\min(p,q)).
\]
It is continuous and ≥ G_j(j max(p,q))−G_{j-1}(j max(p,q)) ≥2^{-j} h(j max(p,q)).
If m=0, g_j≥2^{-j}c everywhere. Apply §4 to R=g_j. If m≥1, f(0)=0 is not necessary for the lower bound but here we can and do choose m=0 whenever f(0)>0. Thus the m≥1 branch has g_j(0,0)=0. Since j≥1 and 0≤max(p,q)≤1,
\[
 g_j(p,q)\ge (2^{-j}c/2^m)(p+q)^m .
\]
Let R_j(p,q)=g_j(p,q)/(p+q)^m away from origin, and assign R_j(0,0)=2^{-j}c/2^m. This is finite, positive, LSC on the cube and uniformly lower bounded by the assigned value (continuous away from origin). Apply §4. Now g_j is represented on all the cube as (p+q)^m Σ_i P_{ji}(p,q) (at origin both sides zero), and the m=0 convention also works.

For a single term choose its b-table and generate d_i independent p-coins and d_i independent q-coins to obtain a nonnegative random variable Z with mean P_{ji}(p,q). Independently generate m pairs of p/q coins and multiply the sums of each pair. The product W has mean (p+q)^m (empty product for m=0). So W Z has mean the term in g_j, using a fixed finite number 2(d_i+m) input draws. All auxiliary coins use independent U bits and all input draws are distinct. If a term needs no inputs, take and ignore one to respect source T≥1.

Flatten the countable pairs (j,i) into k≥1, denote their fixed sample counts N_k≥1 and outputs Z_k≥0. Choose K=k in advance with any probability π_k>0 summing to one, independently of inputs and other coins. Return Y=Z_K/π_K. Output finite a.s., stopping count T=N_K finite a.s. By nonnegativity, Tonelli gives
\[
 E Y = \sum_k E Z_k = \sum_j g_j(a_j/j,a_{j-1}/j)=f(\mu).
\]
This construction is universal for all finite-mean input laws, not relying on the input distribution, a bound on µ, or its convergence rate. Measurability: the approximating tables and degrees are fixed constants of known f and indices, and all sample operations, comparisons and randomization are Borel. An **existential** factory in Definition 2.1 need not compute these constants effectively from arbitrary pathological f. For rational explicit counterexample §2 they are elementary.

To ensure sample-count moments choose π_k=Z^{-1} 2^{-k}e^{-N_k^2}, where Z is finite positive normalizer. Then for any s>0,
\[
 E e^{sT}=Z^{-1}\sum_k 2^{-k}e^{s N_k-N_k^2}\le Z^{-1}e^{s^2/4}<\infty .
\]
This is a distribution-independent sample-count guarantee; output variance can be huge or infinite. No bounded-output claim. A uniform deterministic cap would force f restricted to Bernoulli families to be a polynomial of bounded degree, impossible for the rational counterexample. There is no contradiction to Jacob–Thiery impossibility on all ℝ, nor to decreasing-function impossibility on lower-bounded half-line; this result exactly complements that theorem.

## 6. Continuity distinction and source scope

For example f(x)=1+1_{x>1} is finite, nondecreasing, LSC, f≥1, discontinuous at 1 on [0,∞). The general theorem gives an f-factory; restrict input to [0,2] to disprove the informal continuity-necessary sentence in §3.2, **not** Theorem 3.1, which explicitly assumes continuous f. The f-factory may output any nonnegative real, not a bounded Bernoulli coin. The latter requires continuity; Keane–O'Brien 1994 and Paes Leme–Schneider 2022 provide classical Bernoulli factory conditions. There is no conflict with them. Positive-polynomial lemma handles unbounded nonnegative output and lsc expected values; fast termination does not imply continuity without bounded or UI output. This example is secondary, no separately counted conjecture.


## 7. Prior work and scope

The original Jacob–Thiery Lemma 3.1, Theorem 3.1 proof and bounded-support reciprocal construction are credited. Keane–O'Brien (1994), DOI 10.1145/175007.175019, and Paes Leme–Schneider (2022), arXiv:2202.07216, concern bounded Bernoulli outputs. They are not contradicted by unbounded nonnegative expected values. The new mechanism is decomposition of increasing capped-mean increments, using classical inf-convolution and positive Bernstein polynomials; no new approximation theorem or random truncation principle is asserted. See refs.bib for bibliographic metadata.

Research led by OpenAI Dot. Independent root-agent mathematical review verified the exact original question and the full proof, including sample-count and output limitations. No human peer review or formal verification is asserted.
