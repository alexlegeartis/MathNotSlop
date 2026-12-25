# Local spectra of unilateral weighted shifts: exact Dunford criterion and two counterexamples (2003–2004)

[PDF](note.pdf).

## Historical questions

Abdellatif Bourhim, "On the local spectral properties of weighted shift operators", Studia Mathematica 163(1) (2004), 41–69, DOI https://doi.org/10.4064/sm163-1-3. Earliest accessible exact version arXiv:math/0303070v1, submitted 5 March 2003, https://arxiv.org/pdf/math/0303070v1#page=11 and #page=12. Its introduction records an earlier April 2001 thesis and revised manuscript resubmitted January 3, 2003; no exact earlier thesis text verified. Publisher's final PDF https://www.impan.pl/shop/en/publication/transaction/download/product/90721#page=10 (printed p50) and #page=11 (printed p51). Verified actual exact source text in both versions. Q1 asks whether every nonzero vector x of a unilateral positive-weight shift S has local spectrum {λ: |λ|≤r_S(x)}. Q2 asks whether {λ: |λ|≤r_3(S)} ⊂ σ_S(x) for all x≠0. After Theorem 3.8, p51 conjectures equivalence: (a) fat local spectra σ_S(x)=σ(S) for every nonzero x; (b) Dunford condition (C); (c) r(S)=r_3(S). The preprint numbering is Theorem 3.7, p11–12, same questions and conjecture. Theorem 3.8 proves (b)⇒(c), (a)⇒(b) is immediate; full case (c)⇒(a) is proved below. Earlier Prop3.1 and Theorem3.5 give smaller disk using r_2 or actual power-series convergence radius; convergent β_n^(1/n) case is stated as prior. Q1/Q2 counterexample uses strongly oscillating β_n^(1/n), with r>r3, so cannot interfere with positive theorem.

T.L. Miller, V.G. Miller, M.M. Neumann, "Local spectral properties of weighted shifts", J. Operator Theory 51 (2004), 71–88, primary https://jot.theta.ro/jot/archive/2004-051-001/2004-051-001-005.pdf#page=3. Their p73 records Bourhim–Zerouali, 2001 preprint "Which weighted shift operators have Dunford’s condition (C)?" and the fat-spectrum-or-circle conjecture; their Theorem2.7 handles stronger Bishop (β), not all Dunford (C). The precise earlier 2001 preprint not independently retrieved. Miller–Miller 1998 counterexample to generic C⇒β, "An operator satisfying Dunford’s condition (C) but without Bishop’s property (β)", Glasgow Math J 40:427–430, DOI10.1017/S0017089500032754, is an independent prior question only, cited rather than claimed. It uses lim β_n^(1/n)=r, where the original Bourhim theorem already guarantees fat local spectra. Grivaux–Matheron 2022 typical contractions with C but not β is likewise generic, not the present shift classification. Bourhim's 2000 thesis arXiv:math/0008197 and 2002 cyclic bounded point evaluation work show dense vectors and hyponormal class, not arbitrary shift Q1/Q2 or (c)⇒(a). Targeted searches exact author, title, arXiv ID/DOI, Question1/2, r3, local spectra, fat local spectra, Dunford condition and later citations found original or prior partial results only; no exact later closure located. Unilateral questions only; bilateral Remark4.11/other Bishop questions not claimed.

## Definitions and coordinate formula

On H=ℓ²(N_0), e_n standard, Se_n=w_n e_{n+1}, all weights strictly positive, sup w_n<∞. Set β_0=1 and β_n=w_0...w_{n-1}, r_3=limsup β_n^{1/n}, spectral radius r=r(S)=lim ||S^n||^{1/n}, local spectral radius r_S(x)=limsup ||S^n x||^{1/n}. The usual local resolvent ρ_S(x) consists of points with a neighborhood on which an H-valued analytic f solves (S−λ)f(λ)=x. Its complement is σ_S(x). The operator has no eigenvalues (at λ≠0 coordinate zero forces all coordinates zero, at λ=0 injectivity), hence SVEP. Dunford C says {x:σ_S(x)⊂F} closed for every closed F.

For λ≠0, set c_k=x_k/β_k, P_n(z)=Σ_{k=0}^n c_k z^k. Coordinate equations force uniquely
$$
 f_n(\lambda)=-\beta_n\lambda^{-n-1} P_n(\lambda).
$$
Indeed −λ f_0=x_0, and w_{n-1}f_{n-1}−λf_n=x_n. Conversely, if this formula defines an H-valued holomorphic function on a neighborhood, it is exactly a local solution.

For completeness, σ(S) is the disk |λ|≤r. The outer inclusion is ordinary spectral radius. If λ≠0 and S−λ invertible, solving for e_k yields coefficient −β_{k+n}/(β_k λ^{n+1}) at e_{k+n}; hence ||S^n||=sup_k β_{k+n}/β_k≤|| (S−λ)^{-1} || |λ|^{n+1}, and r≤|λ|. At 0 S is not onto, and the spectral radius circle belongs to spectrum by closure. Every nonzero local spectrum is nonempty: SVEP glues all local solutions, if they existed everywhere, to an entire f, which agrees with global resolvent applied to x at large λ and tends to zero there, so Liouville forces x=0.

## Theorem A: full affirmative classification

For every such shift the following are equivalent:
1. Every nonzero x has σ_S(x)=σ(S).
2. S has Dunford condition C.
3. r(S)=r_3(S).

First 1⇒2: analytic spectral subspaces are H or {0}. Next 2⇒3, the known implication from Bourhim, can be seen directly: for finite support x, P_n eventually a fixed polynomial P, and the coordinate formula defines a holomorphic ℓ² solution for |λ|>r3 by root test locally uniformly. Thus the closed spectral subspace for F={|λ|≤r3} contains all finitely supported vectors, hence all of H. In particular S−λ surjects on H for every |λ|>r3 and is injective, so bounded invertibility gives r≤r3, while r3≤r always.

The remaining implication 3⇒1:
If r=0, σ(S)={0} and nonempty local spectra settle it. Assume r=r3>0 and nonzero x. Suppose an interior point of |λ|<r belongs to ρ_S(x). Shrink to a closed disk \overline U avoiding 0 inside local resolvent and |λ|<r; there is analytic solution f in a neighborhood, with sup_{\overline U}||f(λ)|| finite. Pick \(n_j\to\infty\) such that β_{n_j}^{1/n_j}→r. For λ∈U the formula gives
$$
 \sup_{\overline U}|P_{n_j}(\lambda)|
 \leq C\frac{a^{n_j+1}}{\beta_{n_j}},\quad a=\max_{\overline U}|\lambda|<r.
$$
There is therefore c>0 so this is ≤e^{-cn_j} for all sufficiently large j. Choose \(\max_{\overline U}|\lambda|<R<r\). For any ε>0, spectral radius formula gives ||S^m||≤C_ε(r+ε)^m for all m≥0. Since β_n/β_k≤||S^{n-k}||,
$$
 \sup_{|z|\leq R}|P_{n_j}(z)|
 \leq \|x\| C_\epsilon\frac{(r+\epsilon)^{n_j}}{\beta_{n_j}}\sum_{k\geq0}(R/(r+\epsilon))^k .
$$
Thus \(\limsup_j n_j^{-1}\log\sup_{|z|\leq R}|P_{n_j}(z)|\leq0\), by letting ε↓0.

Let h be the harmonic function on Ω={|z|<R}\setminus\overline U with boundary values 0 on the outer circle, 1 on ∂U. h is strictly positive in Ω by the maximum principle; smooth disjoint circles give the elementary Dirichlet solution. Choose a small centered circle |z|=s disjoint from \overline U and inside Ω, h≥h_0>0 on it. Let \(u_j=n_j^{-1}\log|P_{n_j}|\), subharmonic (zeros −∞). For any δ>0, eventually u_j≤δ on the outer boundary and u_j≤−c on ∂U. The subharmonic maximum principle gives \(u_j≤δ(1-h)-ch\). Choosing δ<c h_0/2 implies u_j≤−ch_0/2 on |z|=s. Hence for each fixed coefficient index k≤n_j, Cauchy's estimate yields \(|c_k|≤s^{-k}e^{-ch_0 n_j/2}\to0\). All c_k zero, contradiction x≠0. No open local gap exists in disk |λ|<r, so that disk and its boundary (local spectrum closed) belong to σ_S(x). This proves 3⇒1, the complete conjecture.

## Theorem B: negative Q1 and Q2 for general weights

There is a single explicit recursive positive-weight shift with r3=1, r=e^8 and nonzero real-coordinate x such that 1/2 is in ρ_S(x). Hence both Q1 and Q2 fail, because r_S(x)≥r3=1. The proof uses high-order polynomial correction in blocks separated by small weights and long finite recovery ramps; all estimates are uniform on the fixed complex disk U={|z−1/2|<δ}, δ=2^{-20}. In particular \(1/4<|\lambda|<3/4\) on the closure of U.

Start β_0=c_0=1, m=0. Inductively β_m=1 and P_m(z)=Σ_{i=0}^m c_i z^i are already fixed. All β_i>0. Define \(h(z)=-P_m(z)/z^{m+1}\) analytic in the disk |z−1/2|≤1/4. Let A=max_{|z−1/2|=1/4}|h(z)| and h Taylor series around 1/2 with coefficients a_l (|a_l|≤A 4^l). For integer k large, set D=m+1+k and
$$
 H_k(z)=\sum_{l=0}^k a_l(z-\tfrac12)^l,\qquad
 \widetilde P_D=P_m+z^{m+1}H_k.
$$
All old coefficients ≤m are preserved, degree ≤D. The real input implies all new coefficients real. Choose k so large (explicitly smallest such integer satisfying the following bounds, computable from finite polynomials) that
$$
 D\geq 4(m+1),\quad
 \max_{0\leq i\leq D}|[z^i]\widetilde P_D|\leq e^{3D},\quad
 \sup_{\overline U}|\widetilde P_D|\leq e^{-8D}.
$$
Such k exist: on |z|=1, |H_k|≤A Σ_{l≤k}6^l, so coefficients by Cauchy ≤||P_m||_{|z|=1}+(6/5)A 6^k≤e^{3D} for large D. On U use \(\widetilde P_D=z^{m+1}(H_k-h)\) and Taylor error
$$
 |\widetilde P_D|\leq A(4\delta)^{k+1}/(1-4\delta)
 \leq \frac A{1-4\delta}\exp(-\tfrac34 D \cdot18\log 2)\leq e^{-8D}
$$
for large D, since (3/4)18 log2>9>8. (One can choose D using these explicit upper bounds, avoiding numerical sup checks.)

Assign on correction block \(m<n\leq D\): \(c_n=[z^n]\widetilde P_D,\,\beta_n=e^{-8D}\).
On recovery block \(D<n\leq 2D\): \(c_n=0,\,\beta_n=e^{-8(2D-n)}\).
The resulting P_D is exactly \(\widetilde P_D\), and P_n=P_D for every recovery index. Set next m=2D, so at each peak β_m=1. Repeating infinitely fills every nonnegative index, with m,D strictly increasing at least geometrically. Define weights \(w_n=\beta_{n+1}/\beta_n\). They are positive, ≤e^8, with blocks of D consecutive weights e^8 for unbounded D, and all β_n≤1. Therefore \(\limsup\beta_n^{1/n}=1\) (peaks equal1), \(\|S^j\|=e^{8j}\) for each j (arbitrarily long recovery blocks), and \(r=e^8\).

Define \(x_n=\beta_n c_n\). At n=0 x_0=1; correction coordinates satisfy |x_n|≤e^{-5D}, recovery coordinates zero, each stage length at most2D, so x∈ℓ². For every λ∈\overline U define f_n by the coordinate formula. During correction, since all coefficients in P_D are ≤e^{3D},
$$
 |P_n(\lambda)|\leq e^{3D}\sum_{l=0}^{n}|\lambda|^l\leq4e^{3D},\quad
 |f_n(\lambda)|\leq16e^{-(5-\log4)D}.
$$
Here |\lambda|^{-n-1}≤4^{D+1}; n≤D. During recovery P_n=P_D, β_n≤1, n≤2D so
$$
 |f_n(\lambda)|\leq4e^{-(8-2\log4)D}.
$$
Both exponents positive, and with at most2D indices per stage the squares are summable across stages uniformly in λ. At n=0, f_0(λ)=−1/λ analytic. Thus the finite coordinate vector functions converge in ℓ² norm uniformly on \overline U, giving an ℓ²-valued holomorphic f on U. Since coordinate recurrences are exact and S bounded, (S−λ)f=x everywhere on U. In particular λ0=1/2 lies in ρ_S(x). But |x_0|β_n=β_n≤||S^n x||, since the e_n coordinate of S^n x is β_n x_0 with no cancellation from other input coordinates. Thus r_S(x)≥r3=1. So the two disks in Q1 and Q2 both contain λ0 even though σ_S(x) excludes it. This proves both full negative answers.

This construction does not claim bilateral circle criterion or other Bishop-property questions. No finite computation substitutes for the proof.

## AI Usage
OpenAI Dot developed the harmonic-measure propagation argument and the recursive Taylor correction construction, checked exact source scope and related partial results, and drafted the note.

## AI Reviewers
A separate OpenAI Dot review independently checked the original questions, equivalence criterion, spectral disk and single-valued extension arguments, harmonic propagation, coefficient estimates and holomorphic local solution. This is mathematical review, not a Lean formalization.

