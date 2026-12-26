# Jensen–Rechnitzer (2008): nested rotated staircase polygons, fixed-depth exact critical exponent and all-depth growth

Primary: Iwan Jensen and Andrew Rechnitzer, *Exact perimeter generating function for a model of punctured staircase polygons*, arXiv:cond-mat/0610605v2 (9 May 2008), published J. Phys. A: Mathematical and Theoretical 41 (2008), 215002, DOI 10.1088/1751-8113/41/21/215002. https://arxiv.org/pdf/cond-mat/0610605v2#page=13. Section 7 p.13 expressly states the leading singularity is at x=1/4 with exponent −2+1/2^{k−1}, observed only for 1≤k≤10, and asks about the sum over arbitrary nesting depths. We prove the first full all-k assertion with explicit amplitude and coefficient asymptotic, and give the sharp two-sided real singular order of the all-depth sum. The separate conjecture of Section 6 p.12 concerning all 2^{k+1} indicial exponents and minimal differential-equation order is NOT claimed; neither a precise leading constant nor absence of log-periodic oscillations for the all-depth sum is claimed. No prize claim.

## Exact source recurrence
Use the already proved source Eq.(16), Eq.(18)–(19), where at each nesting level the outer staircase polygon avoids the whole minimum bounding rectangle of the inner configuration. All perimeters are counted, using x and y to mark total half-horizontal and half-vertical perimeters. The unwrapped generating function is P(x,y)=(1−x−y−sqrt D)/2 with D=(1−x−y)^2−4xy. The source kernel root σ=(1−x+y−sqrt D)/(2y)=1+P/y, so (1−σ)(1−yσ)+xσ=0. Let
  X=x²/(1−σy)², Y=σ²y²,
  B=(σ²y/(1−σ²y))² x²/(1−σy)².
Then P_0=P, P_k(x,y)=B(x,y) P_{k−1}(X,Y). This is Eq.(16) with width/height markers x/(1−σy)² and σ²y absorbed into the inner polygon's x,y, as explained by Eq.(18)–(19) and its four preceding facts; Eq.(18) prints a common variable z for the inner perimeter before absorption, rather than the two separate x,y total-weight markers. This paper's specified nested bounding-rectangle avoidance, not arbitrary independently placed or aligned holes, is essential. For isotropic z the source writes P_k(z)=P_k(z,z).

## Exact conjugacy
For real 0<a,b and a+b<1 put x=a²,y=b², δ=1−a−b, and let t=1−4z denote the diagonal singular variable. Write a'=sqrt X=a²/(1−σb²), b'=sqrt Y=σb². The kernel identity gives a'=1−1/σ, and therefore
  δ'=1−a'−b'=1/σ−σb²=√D
      =sqrt[δ(2−δ)(1−(a−b)²)],
  B=(a'b'/δ')².
For the positive root branch, σ∈(1,1/b) because the root polynomial b²s²−(1−a²+b²)s+1 is positive at 1 and negative at 1/b. Thus b'<b. The same polynomial at s=1/(1−a) is a[b²−(1−a)²]/(1−a)²<0, so σ<1/(1−a) and a'<a. Both stay positive. In particular every iteration is strictly subcritical (δ'>0), and δ' increases. On the limiting line a+b=1, σ=1/b and map fixes (a,b), with square-root normal departure. Start a_0=b_0=√z, and iterate; B_j=(a_jb_j/δ_j)² for j≥1.
  P_k(z)=P(a_k²,b_k²) ∏_{j=1}^k B_j.
All base and prefactor series have nonnegative coefficients (σ=1+P/y, geometric denominator expansions). For fixed z<1/4 the subcritical finite product converges as the original positive generating function; the formula is not just a meromorphic branch identity.

## Full fixed-depth theorem
For any fixed integer k≥1, as z→1/4 from below, a_j,b_j→1/2 for j≤k and δ_1=√t exactly, since a_0=b_0. Then δ_j∼C_j t^{1/2^j}, where C_1=1 and C_j=√(2C_{j−1})=2^{1−2^{1−j}}. Thus for fixed k,
  P_k(z)∼A_k t^{−2+2^{1−k}},
  A_k=2^{2−6k−2^{2−k}}.
Indeed P(1/4,1/4)=1/4 and the product has numerator asymptotic 16^{−k}, denominator t^{2∑2^{-j}} (∏ C_j)^2=t^{2−2^{1−k}}2^{2k−4+2^{2−k}}. Nonzero amplitude verifies radius exactly 1/4; positivity and convergence for every real z below 1/4 exclude smaller radius. k=1 gives A_1=1/64, matching source Eq.(5a)–(6) p.7 (−F_1/4 leading pole). k=2 gives A_2=1/2048 and exponent −3/2. For k=0 the ordinary staircase GF has positive finite limit 1/4 and square-root cusp, outside the question's k≥1 pole family.

Optional coefficient consequence: [z^n]P_k(z)∼ A_k 4^n n^{1−2^{1−k}}/Γ(2−2^{1−k}), by the standard algebraic-function transfer theorem. To check uniqueness of dominant singularity, on |z|=1/4 away from positive real z, |σ(z,z)|<2 by nonnegative absolutely convergent series σ=1+z+…; constant and first coefficient imply strict triangle inequality. Hence |X|<1/4 and |Y|<1/4, since |1−zσ|>1/2, and outer B denominators nonzero (|σ²z|<1). σ itself analytic at each such z via its explicit sqrt(1−4z). The remaining inner P_{k−1} analytic in the open bidisc (absolute convergence follows by positive coefficients and diagonal real convergence at any r<1/4). Thus no other singularity on radius. At z=1/4 the finite sequence of square roots of analytic functions admits convergent Puiseux expansions in t^{1/2^{k+1}}, with above positive leading term on the positive-real branch, giving a dented analytic neighborhood and the standard transfer hypothesis. No claim that every possible Puiseux residue class appears or that the minimal ODE order is their count.

## All nesting depths: sharp two-sided singular order
Let Q(z)=∑_{k≥0}P_k(z). Then as z↑1/4,
  Q(z) ≍ t^{-2} (log(1/t))^{-6}.
Constants are absolute for sufficiently small t. This also proves radius 1/4 and convergence for 0≤z<1/4. It does NOT prove a precise leading amplitude or coefficient asymptotic.

Proof: With a_j,b_j≤1/2 and δ_j=1−a_j−b_j, each coordinate differs from 1/2 by at most δ_j and |a_j−b_j|≤δ_j. Let N be the first j with δ_j≥d=1/16, starting t sufficiently small that δ_1<d. Before threshold, δ_j≥5δ_{j−1} by the exact δ recurrence, since δ'/δ≥sqrt[(2−d)(1−d²)/d]>5. Thus threshold is reached in finite time, and δ_N≤sqrt(2d)=√(1/8), while ∑_{j=1}^N δ_j is bounded by the geometric series δ_N ∑5^{-i}. For j≥2 up to N,
  log δ_j=(log2+log δ_{j−1})/2+η_j,
  η_j=(log(1−δ_{j−1}/2)+log(1−(a_{j−1}−b_{j−1})²))/2=O(δ_{j−1}).
Writing e_j=logδ_j−log C_j−2^{-j}log t gives e_1=0, e_j=e_{j−1}/2+η_j. Therefore ∑_{j=1}^N |e_j|≤2∑|η_j|=O(1) uniformly in t. Similarly ∑_{j=1}^N |log(16 a_j²b_j²)|=O(∑δ_j)=O(1) because each a_j,b_j≥1/2−√(1/8)>0. P(a_k²,b_k²) bounded above and bounded away from zero uniformly for k≤N (P≥a_k²b_k² and P≤1/4). Hence the fixed-k leading form remains comparable with absolute multiplicative constants simultaneously for all 1≤k≤N:
  P_k(z) ≍ 64^{-k} t^{-2} exp(−2^{1−k} L), L=log(1/t).
Here the exact bounded factor 2^{2−2^{2−k}} from ∏ C_j is absorbed into constants. Also δ_j lies between t^{2^{-j}} and 2t^{2^{-j}} up to N because the square-root factors lie between 1 and √2, and δ_1=√t. Applied at N, δ_N≥d and δ_N≤√(1/8) imply log(1/√(1/8))≤L/2^N≤log(2/d), so N=log₂L+O(1). In particular P_N≍t^{-2}L^{-6} gives the lower bound. For the upper bound sum k≤N, use m=floor(log₂L), write k=m+i, then 64^{-k} exp(−2^{1−k}L)≤C L^{-6} 2^{-6i} exp(−2^{1−i}). The sum over all integer i is finite: the positive tail geometric, the negative tail superexponential.

For the remaining tail, δ_{N+1}²=δ_N(2−δ_N)(1−(a_N−b_N)²) ≥ d(2−sqrt(1/8))(1−1/8)>0.09, so δ_{N+1}>0.3. All subsequent δ_j only increase. By a_jb_j≤(1−δ_j)²/4, each corresponding B_j=(a_jb_j/δ_j)² ≤[(0.7)²/(4·0.3)]²<0.17. With P(a_j²,b_j²)≤1/4 and the same base P(a_N²,b_N²) bounded below, ∑_{k>N}P_k(z)≤C P_N(z) by a geometric series. P_0 bounded. This proves Q(z) ≍t^{-2}L^{-6}. For smaller positive z convergence follows by monotonicity of the nonnegative coefficients compared to any sufficiently large real z_0<1/4. Divergence at radius follows.

## Probability-free diagnostic (not proof)
mpmath 160-digit evaluation of the exact source recurrence and conjugacy, at t=10^{-8},10^{-32},10^{-128}, gave fixed-depth ratios P_k t^{2−2^{1−k}}/A_k:
k=1: 0.9715277, 0.99999997, 1.0;
k=2: 0.6543186, 0.9996636, 0.9999999999999997;
k=3: 0.0907711, 0.9630096, 0.99999996;
k=4: 0.00021746, 0.60796295, 0.99961692.
The all-depth normalized sum Q(z)t²L⁶ with at most 20 terms (stopped early upon a_jb_j<10^{-50}) was 1.63696, 2.34150, 2.56739. Numerics show the very slow nested-root approach to the fixed-k asymptotic, not convergence to an exact all-depth constant. At each step checked δ'=√D to 150 digits. Kernel stable evaluation σ=2/(1−a²+b²+√D); stable base P=2a²b²/(1−a²−b²+√D).

## Related work and priority audit
The exact wrap operator and finite k≤10 conjectural exponents, k=1 closed solution and k=2 ODE are Jensen–Rechnitzer's own results, fully credited. The distinct Richard–Jensen–Guttmann finite number of ordinary nonnested punctures theorem (arXiv:math/0701633) is cited by source as Thm2; the growth law there is not for nested rotated bounding-rectangle holes. Standard Flajolet–Sedgewick transfer and elementary Puiseux theory credited. Searched exact title/arXiv ID/author names, and 'nested rotated staircase polygons' exponent and nested critical exponent modern literature; no later matching proof found. Full LTS direct API Dec26 91,225 solved rows, raw full exact title/ID/name regex no match. Current MathNotSlop main README blob b126fcafb2c2b3186f23f611ca6891a1169d476f, 789,608 characters, no source-title/name/ID matches. Direct DataCite query '"nested staircase polygons"' returned total zero, '"Jensen" "Rechnitzer" "staircase polygons"' returned only original 10.48550/arxiv.cond-mat/0610605. Direct ProbXiv search ?q=nested%20staircase, punctured%20staircase, Jensen%20Rechnitzer, 0610605 all zero full-statement matches, so no exact candidate comment thread; broader staircase polygons produced distinct 'perimeter preserving bijection for two staircase unimodal polygons' and a reflexive convex polygon question; inspected first entire returned page, no target terms. Site-restricted aiXiv and Hexagon searches found no exact match, direct aiXiv /problems and /api/v1/problems via shell returned HTTP403; web base page and API description accessible but parameterized search returned error, so direct complete archive search not yet fully verified. Hexagon shell also HTTP403; indexed exact search no related work. EulerSolve direct complete papers index (482 entries) had no match. Direct aiXiv and Hexagon remain access-blocked; priority is provisional. No claim of mathematical priority purely owing to search negatives.

## AI usage/review
Independent derivation and archival research by OpenAI Dot subagent, no human proof verification or Lean claim. Root independently reviewed the primary and mathematical proof and passed. Standing no Git and no prize contact.
