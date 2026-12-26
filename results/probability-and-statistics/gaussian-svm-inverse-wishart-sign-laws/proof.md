# Gaussian SVM equality-multiplier signs and the exact proliferation window: two full original questions
## Exact source and scope

1. Tong Wen and Alan Edelman, *Support Vector Machine Lagrange Multipliers and Simplex Volume Decompositions*, August 2000 MIT preprint (author publication list describes submission to SIAM J Matrix Anal Appl; journal publication not located), https://math.mit.edu/~edelman/publications/support_vector.pdf#page=17, Conjecture 1 on printed p.17/PDF17. Author list https://math.mit.edu/~edelman/publications.php. PDF pages 13,16,17 visually checked (Eq.4.15, Eqs.4.20–4.23, Theorem4.3, Conjecture 1). Exact setup n iid standard Gaussian columns x_i in R^n, m positive points x_1,...,x_m, n−m random negatives and the deterministic origin 0 negative. E-separating hyperplanes (all training constraints equalities). The conjecture asks monotone decrease in m of Pr(alpha_1^+≥0), independence of n, and, for m<n, Pr(alpha_1^+≥0)>Pr(alpha_1^-≥0)=1/2. Compact literal phrase “decreases monotonically as the number of positive points m increases and it does not depend on n”. Here alpha_1^- means an ordinary random negative point, NOT the deterministic origin. The paper already gives m=1,2 special cases, diagonal and off-diagonal individual inverse-Wishart laws, and explains independence of n. Their fourth section is the E-separator rather than optimizer of inequality constraints, whose true KKT multipliers are automatically nonnegative. Candidate gives general formula and full sign process.
2. Navid Ardeshir, Clayton Sanford, Daniel Hsu, *Support vector machines and linear regression coincide with very high-dimensional features*, arXiv:2105.14084v1 (28 May 2021), https://arxiv.org/abs/2105.14084; NeurIPS 34 (2021), final §4, Theorem4 and Remark3 on PDF p7, https://proceedings.neurips.cc/paper/2021/file/26d4b4313a7e5828856bc0791fca39a2-Paper.pdf#page=7 . Exact original asks whether O(n sqrt(log n)) transition-width estimate is sharp and asks to exhibit a sequence with nondegenerate proliferation probability. Short literal fragment: “It remains an open problem to determine if this transition width estimate is sharp.” §2.3 Proposition1 and §2.4 exact model: n iid N(0,I_d) feature rows, fixed arbitrary signs y independent of Gaussian data, NO affine intercept. All examples have margin equality iff the minimum Euclidean norm interpolation solution is the hard-margin SVM. We answer whole Remark3 in this Gaussian model, not its experimental broader universality or conjectural l1 case. Earlier preprint numbering differs; final Remark3 used.


## 1. Common exact inverse Wishart direction law

Let X be a d-by-n matrix of iid standard normals, d≥n≥1, W=X^T X, u any fixed unit vector in R^n, P=I−uu^T. Let D~chi-square_(d−n+1), V~chi-square_(d−n+2), Z~N(0,I_n), mutually independent. Then

    W^{-1}u =_law (u+P Z/sqrt(V))/D.                          (1)

Proof. Rotate columns to put u=e_1 and write X=[a,B], B d-by-(n−1). With probability one B full rank. Set beta=(B^TB)^−1B^Ta and D=a^T(I−P_B)a; Schur complement inversion gives W^−1 e_1=D^−1(1,−beta). Conditional on B, the residual projection and least-squares fitted coefficients are independent Gaussians in orthogonal subspaces; residual squared norm has chi-square_(d−n+1) law independent of B. Thus D and beta are independent unconditionally. Right rotations of B show beta spherical in R^(n−1). By partial regression its first coordinate equals b_perp^T a/‖b_perp‖², where b_perp is projection of the first column of B off its remaining n−2 columns. Squared norm of b_perp is chi-square_(d−n+2), and standardized inner product is standard normal independently of b_perp and B (its conditional law is fixed). Consequently the first-coordinate law is N/sqrt(V). By spherical symmetry the same holds for all unit projections, and Cramér–Wold identifies the whole beta vector law as Z_{n−1}/sqrt(V) with independent V. Symmetric signs absorb the minus, giving (1) after rotation. For n=1, P=0 so directly (1).

Important: d−n+2 for the direction, distinct from d−n+1 for the inverse scale. This is simply the usual multivariate Student regression representation; use (1) directly to avoid source's Cholesky normalization issue.

Corollary (all cones): put nu=d−n+2. Direction of W^−1u has density proportional to (u·z)_+^(nu−1) with respect to uniform sphere measure. Equivalently for any measurable scale-invariant cone C,

    Pr(W^−1u ∈ C)=E[(u·Z)_+^(nu−1) 1_{Z∈C}]/E[(N)_+^(nu−1)],      (2)

where N standard normal. Indeed scaling removes D and V, giving vector sqrt(V)u+P Z. Its u-coordinate is chi_nu, independent standard normal projections on u^perp. Weighting a standard normal vector by the positive-part power of the u-coordinate produces just this product, with constant E[N_+^(nu−1)]. Direction density follows because standard Gaussian radius and direction independent, with finite required moment. This applies to measurable homogeneous constraints, not just orthants.

## 2. Wen–Edelman original

For 1≤m≤n, let v=(1_m,0_{n−m}), u=v/sqrt(m), y_i=+1 for i≤m and −1 for others. In their square d=n system, negative origin equality fixes affine offset at −1, so X^T w=2v and w=2XW^−1v. Their nonorigin equality multiplier vector is alpha(1:n)=2 diag(y)W^−1 v (Eq4.15; same minimization after replacing d=n by d≥n). The origin multiplier is separately alpha_0=Σ_i y_i alpha_i by stationarity of affine offset. Positive common factors do not affect signs; the paper's normalization of individual Cholesky variables does not need to be invoked.

By (1), signs of positive-point multipliers are signs of 1/sqrt(m)+(Z_i−bar Z_+)/sqrt(V), i≤m. Negative nonorigin signs are signs of −Z_i for i>m. Here bar Z_+=m^−1 Σ_{i≤m} Z_i. For m=1, positive multiplier always positive; for m>1 centered normal variance=(m−1)/m, so

    p_+(m;d,n)=F_{t_nu}(sqrt(nu/(m−1))),   p_−(m;d,n)=1/2.     (3)

For d=n, nu=2. Student t2 CDF is 1/2+t/(2 sqrt(2+t²)) (integrate density 1/(2sqrt2)(1+t²/2)^−3/2), hence

    p_+(m;n,n)=(1+m^−1/2)/2.                                 (4)

Formula also valid at m=1. It is independent of n, strictly decreasing and strictly >1/2 for every finite m, proving all original clauses m<n, and positive-class same formula at m=n when ordinary random negative absent. Their exact m=2 value already included. No claim for deterministic origin sign.

Joint refinements: negative nonorigin signs are iid fair and mutually independent of all positive signs. Positive-class angular law with u=1_m/sqrt(m), nu=2 has Gaussian tilt sqrt(2pi)(u·Z)_+. Given one sign pattern s∈{−1,+1}^m, conditioning independent norm magnitudes N_i~N(0,1) under ordinary Gaussian reference,

    Pr(s)=2^(−m) sqrt(2pi/m) E[(Σ_i s_i |N_i|)_+].             (5)

So probability all positive-class multipliers ≥0 equals 2^(1−m)sqrt(m). If K_+ denotes their positive count, law Pr(K_+=r) is binom(m,r) times (5) with r plus signs. The origin sign must also be checked for actual E-separator optimality. All n+1 equality multipliers nonnegative iff W^−1v has plus signs in first m, minus signs in rest and sum nonnegative. Because E-separator yields feasible inequalities and the KKT multipliers are unique, this is exactly E-separator optimality. From (2) with nu=2,

    Pr(E-separator optimal) =
       2^(-n) sqrt(2pi/m) E[A_m 1_{A_m≥B_(n−m)}],            (6)

with independent sums A_m,B_(n−m) of absolute standard normals and B_0=0. Without testing origin probability sqrt(m)2^(1−n); at m=n origin sign automatic. Ties have zero probability except structurally positive m=1.

Optional asymptotic: as m→∞, (K_+−m/2)/sqrt(m) converges to R/sqrt(2pi)+sigma G, independent Rayleigh R and standard normal G, sigma²=1/4−1/(2pi). Under Gaussian reference joint CLT for S_m=ΣZ_i/sqrt(m), T_m=Σ(1_{Z_i>0}−1/2)/sqrt(m), covariance matrix entries 1,1/4,1/sqrt(2pi). Tilt by sqrt(2pi)(S_m)_+ (bounded in L², ensuring convergence of bounded tests via UI) sends S_m limit to Rayleigh and leaves independent residual Gaussian unchanged. This quantifies sign dependence; no stronger claim about actual optimized support count.

## 3. ASH no-intercept isotropic Gaussian exact transition

Let A=diag(y)X where X now n-by-d feature matrix (transpose of notation in lemma). Conditional on labels, A iid standard Gaussian. Let W=AA^T and u=1/sqrt(n). Min-norm interpolation w=A^TW^−1 1; stationarity and strict convexity imply it is hard-margin SVM iff W^−1 1≥0 coordinatewise. Conversely when all hard-margin constraints are equalities, min norm uniquely agrees with interpolation. For n≥2 any particular equality multiplier has zero probability of exactly 0 by (1). Thus strict positivity can be substituted; n=1 trivial. This is the known deterministic equivalence of ASH Prop1. Taking minus of Gaussian variables in (1), with independent V~chi-square_(d−n+2),

    p_(n,d)=Pr(SVP)=Pr(max_i (Z_i−bar Z) ≤ sqrt(V/n)).        (7)

This finite exact identity provides an efficient O(n) random sample of full hypothetical interpolation signs using n+nu normal squares, or n independent normals plus single chi-square gamma draw. It is not a claim about optimized SVM cost/test error. Probability nondecreasing in integer d≥n, by increasing degree chi-square coupling. It tends to 1 as d→∞ for fixed n.

Define a_n=2 log n−log log n−log(4pi). For real x and integer d=d_n satisfying

    d/n=a_n+1+2x+o(1),                                      (8)

we prove

    p_(n,d_n) → exp(−exp(−x)).                              (9)

M_n=max_i Z_i. For u_n(x)=sqrt(a_n+2x), Mills ratio gives n barPhi(u_n(x))→exp(−x). Thus Phi(u_n(x))^n→exp(−exp(−x)), and Pr(M_n<0)=2^−n, proving (M_n²−a_n)/2→Gumbel. Since M_n=O_p(sqrt(log n)), bar Z=O_p(n^−1/2), squared centered maximum differs by o_p(1). The centered maximum is nonnegative deterministically, avoiding any squaring ambiguity. V/n=(d−n+2)/n + O_p(sqrt(d)/n)=a_n+2x+o_p(1), from chi-square variance 2(d−n+2) and d=O(nlog n). Slutsky and continuity of Gumbel show (9). The +1 term in d/n is important: replacing nu by d in (7) would shift the center by order n.

In particular for 0<p<q<1, d_p(n)=min integer d≥n with p_(n,d)≥p,

    d_p(n)=n[a_n+1−2log(−log p)]+o(n),
    d_q(n)−d_p(n)=2n[log(−log p)−log(−log q)]+o(n).          (10)

To justify quantile inversion, for any fixed epsilon>0 take floor/ceil dimensions corresponding to x_p±epsilon. Convergence (9) yields strict p-bracketing for large n, monotonicity of p_(n,d) sandwiches d_p, and epsilon↓0 gives o(n). Thus the original 0.1–0.9 width is Theta(n) with exact coefficient (about 6.17n). Their O(n sqrt(log n)) bound is not sharp. A concrete nondegenerate sequence in their parameterization d=(2−epsilon_n)n log n is epsilon_n=(log log n+log(4pi)−1−2x)/log n, eventually positive. Integer rounding is o(n).

Poisson sharpened statement: let B_n count negative entries of the hypothetical interpolation multiplier W^−1 1, NOT the number of nonsupport vectors after actual inequality-constrained optimizer. By (1), B_n has law # {i: Z_i>T_n} with T_n=bar Z+sqrt(V/n), and (8) gives T_n²=a_n+2x+o_p(1), T_n>0 with high probability. For any fixed δ>0, with probability tending to 1, u_n(x−δ)≤T_n≤u_n(x+δ). The upper/lower deterministic exceedance counts are ordinary iid binomials tending to Poisson(e^{−x∓δ}). Their difference has expected value asymptotic e^{−x+δ}−e^{−x−δ}. Hence by Markov, their discrepancy probability tends to at most this difference, going to zero with δ, and the intervening random-threshold count converges in law to Poisson(e^−x). This proves the zero-count Gumbel result again and provides exact expected scale of sign failures in the critical window, without claiming their expectation converges (not required) or the reoptimized SVM support count.
