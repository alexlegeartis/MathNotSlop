# Bourin–Hiai (2010/2011): exact two Schatten congruence questions

Independent mathematical root review PASS. Two original questions, one note, ★4. No absolute historical priority claim.

## Exact source

Jean-Christophe Bourin and Fumio Hiai, "Norm and anti-norm inequalities for positive semi-definite matrices," International Journal of Mathematics 22(8) (2011), 1121–1138, DOI 10.1142/S0129167X1100715X. arXiv:1012.5171v1, submitted December 23, 2010; v2 February 7, 2011; both primary full texts carry the two same questions immediately after Corollary 3.13, printed author pp.7–8. https://arxiv.org/pdf/1012.5171v1#page=7 and https://arxiv.org/pdf/1012.5171v2#page=7 . Example 3.4 defines the Schatten q-anti-norm exactly as (Tr A^q)^(1/q) on PSD matrices for 0<q<1. The source's preceding Theorem 2.4 (p.3) recalls the unitary-orbit Jensen theorem.

The first question after Eq. (3.2) explicitly requests a counterexample to the same inequality with symmetric norms instead of anti-norms. Hypotheses: f: Ω→[0,∞) concave, Ω an interval containing 0, Hermitian A with spectrum in Ω, Z a contraction. The second explicitly asks whether the reverse expansive-congruence inequality (3.3) is true for Schatten q-anti-norms, q∈(0,1), on Ω=[0,∞), thus with A PSD and f nonnegative concave on the positive half-line. The source already says (3.3) is false for general Ky Fan anti-norms other than trace, and known true for symmetric norms. No new claim on these prior facts.

## Theorem A: negative original (3.2), exact sharp repair

For every p∈[1,∞], under the original contraction hypotheses,
  ||Z* f(A) Z||_p ≤ 2^(1−1/p) ||f(Z* A Z)||_p,
where 1/∞=0. The coefficient is optimal uniformly in dimension, already for n=3; thus the constant-one inequality is false for every p>1, including the operator norm. In particular a finite rational explicit 3×3 example resolves the original request.

Proof of upper bound. Let K=(I−Z*Z)^(1/2), and apply the source's Theorem 2.4 to the unital positive linear map
  Φ([A X; Y B])=Z* A Z+K* B K
on M_(2n), and input diag(A,0), whose spectrum lies in Ω. This gives
  f(Z* A Z) ≥ ½(U D U*+V D V*)
for some unitaries U,V, with D=Z* f(A) Z+f(0)K*K≥C:=Z* f(A) Z≥0. (The argument also shows the spectrum of Z*AZ lies in Ω: its quadratic forms are convex combinations of values in Ω and 0, or use the compression by the isometry (Z,K).) Drop the positive f(0) term. Denote X=UCU*, Y=VCV*. Eigenvalue monotonicity and the classical trace superadditivity Tr(X+Y)^p≥Tr X^p+Tr Y^p for PSD matrices and p≥1 (also original source Corollary 2.3 applied to t^p) give
  Tr f(Z*AZ)^p ≥ 2^(−p) Tr(X+Y)^p ≥ 2^(1−p) Tr C^p.
Take pth roots. p=∞ follows by p→∞ for fixed dimension, or directly from PSD domination of UCU*/2.

Sharp example. Fix 0<r<1, put a=sqrt((1−r²)/2), w=(a,r,a)^T∈R³, P=I−ww^T, Z=P, A=diag(0,1,2), Ω=[0,2], f(t)=1−|t−1|. Then f is finite, nonnegative, concave on Ω; P is an orthogonal projection (contraction). The restriction of PAP to w^⊥ has eigenvalues 1−r,1+r. Indeed D=A−I=diag(−1,0,1), w^T D w=0 and w^T D²w=1−r². Hence Tr(PDP)=0 and Tr(PDP)²=Tr D²−2w^TD²w+(w^T D w)²=2r². The two eigenvalues on w^⊥ are ±r. The remaining eigenvalue of PAP is zero, so f(PAP)=(1−r)P. By contrast f(A)=e₂e₂^T and P f(A) P=(Pe₂)(Pe₂)^T has a single nonzero eigenvalue 1−r². The ratio of RHS norm from the desired original inequality to LHS norm is
  ||P f(A) P||_p / ||f(PAP)||_p = (1+r)/2^(1/p).
It tends to 2^(1−1/p) as r→1, proving optimality. For r=1/3, a=2/3, w=(2,1,2)/3, the operator-norm pair is exactly 8/9 and 2/3, refuting the original with rational A,Z and piecewise-linear f. For any p>1, take r>2^(1/p)−1 to refute constant one. p=1 is the original known trace case. The optimal coefficient is a supremum; no general attainment claim.

## Theorem B: affirmative original (3.3), exact functional criterion

Fix any 0<q≤1. For an arbitrary finite-valued function f:[0,∞)→[0,∞), the inequality
  Tr f(Z* A Z)^q ≤ Tr (Z* f(A) Z)^q
for all finite n, PSD A∈M_n, and expansive Z∈M_n (Z*Z≥I) holds if and only if g(t)=f(t)/t is nonincreasing on (0,∞). In particular all nonnegative concave f satisfy it, because for 0<a<b concavity yields f(a)≥(a/b)f(b)+(1−a/b)f(0)≥(a/b)f(b). This answers (3.3) in the affirmative for every originally requested q. The extension to arbitrary g nonincreasing is a companion characterization of the admissible functions, not a third original problem.

Proof. Necessity follows in dimension one: for any 0<a≤b, take A=[a], Z=[sqrt(b/a)] so f(b)^q≤((b/a)f(a))^q; taking qth roots gives g(b)≤g(a).

For sufficiency first let A>0. Expansivity implies invertibility of Z and ZZ*≥I. Put
  X=A^(1/2) ZZ* A^(1/2) ≥ A.
As Gram products WW* and W*W with W=A^(1/2)Z, the positive matrices X and Z*AZ have identical eigenvalues. Write G=g(A)≥0. Then Z*f(A)Z = W*GW, hence also has exactly the same eigenvalues (including zero multiplicities) as Y=G^(1/2) X G^(1/2). Classical reverse Araki–Lieb–Thirring for 0<q≤1 (Araki 1990) gives
  Tr Y^q ≥ Tr G^(q/2) X^q G^(q/2) = Tr X^q g(A)^q.
The rest is scalar spectral order, not a claim that g is operator monotone. Let a₁≤...≤a_n, x₁≤...≤x_n be the ordered eigenvalues of A and X. By min-max, a_i≤x_i. The eigenvalues x_i^q are increasing and the values g(a_i)^q decreasing. Expanding the trace in the respective orthonormal eigenbases gives the doubly stochastic overlap matrix of squared inner products, and the classical rearrangement inequality (or Birkhoff theorem) gives the lower bound
  Tr X^q g(A)^q ≥ Σ_i x_i^q g(a_i)^q ≥ Σ_i x_i^q g(x_i)^q = Tr f(X)^q.
The same rearrangement can be proved without named theorem via finite layer cake: for each positive level of decreasing g^q, the corresponding A-eigenspace is a lower spectral interval, and its rank is at least the rank for X; Ky Fan's variational minimum of Tr X^q times a projection shows the weighted trace inequality for each level. Hence the asserted inequality for A>0 follows.

For singular A, no regularity of f is needed. Collect the finite set of positive eigenvalues of A and Z*AZ, say 0<t₁<...<t_s. If none, A=0 and the assertion follows from Z*Z≥I. Otherwise construct a continuous nonnegative h matching f at 0 and each t_i, with h(t)/t nonincreasing. On [0,t₁] choose the affine segment joining f(0) and f(t₁), which is nonnegative, and its ratio is f(0)/t+(f(t₁)−f(0))/t₁, nonincreasing. On each [t_i,t_(i+1)] interpolate the nonincreasing nonnegative ratios g(t_i),g(t_(i+1)) linearly, and multiply by t. Above t_s keep the ratio constant. This gives the desired continuous h. Apply the positive-definite case to A+εI and h, and let ε→0 using continuous finite-dimensional functional calculus on common compact spectral ranges. The two limits match f(A), f(Z*AZ) exactly. This also handles original concave f with an endpoint discontinuity at zero. Taking the qth root gives the requested anti-norm inequality.

## Literature and gates

Classical background: H. Araki, "On an inequality of Lieb and Thirring," Letters in Mathematical Physics 19(2) (1990), 167–170, DOI 10.1007/BF01045887, supplies the reverse trace inequality for 0<q≤1; standard trace rearrangement and spectral min-max supply the rest. The sharp upper estimate for the contraction question is a direct reduction to the source Theorem 2.4 (unitary orbit Jensen) and Corollary 2.3 (power superadditivity); the explicit sharp family supplies the missing witness and best coefficient. Earlier Brown–Kosaki trace inequality and monotone or operator-concave cases credited in source. The 2023 Bourin habilitation A Journey into Matrix Analysis, arXiv:2307.03064, Remark 3.2.18 discusses expansive Jensen reversals under other hypotheses, credits ordinary norm inequalities but does not state the q-anti-norm Schatten result. Related Aujla–Bourin subadditivity, Audenaert–Kittaneh questions, crossed Heinz, positive maps are distinct; many are solved and not counted here.

Exact checks: actual MathNotSlop main commit 16ee5963a224fe68fece3704a1afdd20d95d218c README exact title, author pair, DOI, arXiv and semantic anti-norm terms all zero. Complete official Left to Solve export https://lefttosolve.com/api/solved 88,721 solved rows, exact zero for 1012.5171/1100715X/Bourin–Hiai/title/expansive anti-norm/contractive nonmonotone concavity. Targeted public priority searches on Eq3.2 and Eq3.3, author's later matrix analysis survey and anti-norm work, exact Schatten anti-norm expansive congruence, found original and related results but no exact closure. No absolute novelty claim; refresh before publication.

Keys:
- bourin-hiai-2010-2011-corollary3-13-eq3-2-symmetric-norm-counterexample
- bourin-hiai-2010-2011-eq3-3-expansive-schatten-antinorm
(shared attempt topology-20261225-bourin-hiai-congruence-ALT-sharp-01; canonical second key ASCII "bourin-hiai-2010-2011-eq3-3-expansive-schatten-antinorm".)

AI Usage: independent OpenAI Dot analysis research agent derived proof and explicit witness; independent root reviewer checked the complete proof and source. Prior results credited, no human/Lean review claim.
