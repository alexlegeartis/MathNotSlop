# Convexity of complex negative-moment intersection bodies
**Status:** full mathematical proof frozen, independent root mathematical review PASS (26 Dec 2026). Main complete original question + optional exact completion of authors' nonsymmetric negative examples. Proposed ★4 Proof via reduction for core, not published. Key ellmeyer-hofstaetter-2023-theoremb-complex-lp-intersection-convexity, geom26-151. Both proofs valid for all p∈(-2,-1), not just an isolated exponent. The compact main proof uses Koldobsky–Paouris–Zymonopoulou's complex Busemann theorem and Ball's radial norm construction.

## Source and priority
Simon Ellmeyer and Georg C. Hofstätter, *Complex \(L_p\)-intersection bodies*, Advances in Mathematics 431 (2023), 109247, DOI https://doi.org/10.1016/j.aim.2023.109247. First preprint 3 April 2023 https://arxiv.org/pdf/2304.00794v1#page=4 printed p4 immediately before Theorem B. Published full text official https://www.sciencedirect.com/science/article/pii/S0001870823003900, §1 before Theorem B. Exact question: “It is an interesting (open) question whether pseudo-convexity can be strengthened to convexity.” For every planar convex body C⊂C containing 0 in its interior, and every S¹-invariant convex body K⊂C^n containing 0 in its interior, Theorem B proves only pseudoconvexity of int I_{C,p}K for -2<p<-1. Their full convexity was already known for -1≤p≠0; main novelty is the entire missing interval. Ellmeyer 2024 thesis, https://repositum.tuwien.at/bitstream/20.500.12708/200221/1/Ellmeyer%20Simon%20-%202024%20-%20Complex%20Lp-intersection%20bodies.pdf#page=18, repeats question. On p4 source Definition1.1 Eq(6) gives \(\rho_{I_{C,p}K}(u)^{-p}=\int_K h_{Cu}(x)^p dx\) for unit u. Here Cu={cu:c∈C}, with real Euclidean support function h. Source §4.4 final journal also explicitly asks whether S¹-invariance is essential; Proposition4.12 proves examples for -1≤p<1,p≠0 only. Our optional companion supplies examples for every missing p∈(-2,-1) by a different degeneration. This is a linked refinement of existing §4.4 counterexample theorem, not automatically a second original solution count.

Pre-attack actual main README 781134 chars, official full LTS 90983 rows, no relevant author/title/arXiv/DOI/subject matches. Further modern searches exact source/phrases, convexity negative moment, 2025/26, no exact affirmative proof found. The article explicitly invokes the prior complex Busemann theorem as Thm1.3, which we use in one higher complex dimension. Koldobsky, Paouris, Zymonopoulou, *Complex intersection bodies*, J. London Math. Soc. (2) 88 (2013), 538–562, DOI10.1112/jlms/jdt014, original theorem 7.1 at arXiv:1201.0437v1 p25, https://arxiv.org/pdf/1201.0437v1#page=25. Ball, *Logarithmically concave functions and sections of convex sets in R^n*, Studia Math. 88 (1988), 69–84, DOI10.4064/sm-88-1-69-84, radial norm theorem. We give self-contained elementary proof of the particular Ball lemma used, to avoid relying on access to Ball full text. No new claim to either prior theorem. Berck's real Lp convexity theorem cited by Ellmeyer–Hofstätter covers p>-1; original proof's real moment reduction unavailable below -1, replaced by complex cylinder construction. The result is a short nontrivial synthesis.

## 1. Complete affirmative convexity theorem
In fact let 0<q<2, p=-q. For any C and S¹-invariant K as in the source, the Minkowski gauge of I_{C,-q}K is a positive constant multiple of
\[
 N_q(u)=\left(\int_K |\langle x,u\rangle_{\mathbb C}|^{-q}\,dx\right)^{-1/q},\qquad u\ne0,\quad N_q(0)=0.
\]
To see this, \(h_{Cu}(x)=h_C(\langle x,u\rangle_{\mathbb C})\) under the convention linear in x (or use conjugate, immaterial). For \(\langle x,u\rangle=z\ne0\), phase averaging gives \( (2\pi)^{-1}\int_0^{2\pi} h_C(e^{i\theta}z)^{-q}d\theta = b_{C,q}|z|^{-q}\), where \(b_{C,q}>0\) finite because 0∈int C. S¹-invariance makes the K integral equal to its phase average by Tonelli; the zero complex hyperplane is Lebesgue-null. Negative moments are finite for q<2: K bounded and ordinary complex projection coordinates reduce local singularity to ∫_{|z|<1}|z|^{-q}d²z. The gauge identity follows from Eq(6) and homogeneity.

**Step 1: a norm for slab masses by one higher dimensional complex Busemann theorem.**
For \(u\in\mathbb C^n,t>0\), set \(F_u(t)=V_{2n}(\{x\in K:|\langle x,u\rangle_\mathbb C|\le t\})\). It is positive finite. Let \(P=K\times D\subset\mathbb C^{n+1}\) with D the unit disk. This is S¹-invariant, convex and full-dimensional (even invariant under separate phase rotations of both factors). The complex hyperplane perpendicular to \(w=(u,t)\) is graph \(y=-\langle x,u\rangle_\mathbb C/t\). The real volume Jacobian of graph map on C^n is \(1+|u|^2/t^2\): the Hermitian Gram map is identity plus a rank-one term with unique nontrivial eigenvalue \(1+|u|²/t²\); complex linearity repeats it twice in real dimension, so square root of the real Gram determinant gives stated factor. Therefore
\[
 V_{2n}(P\cap w^{\perp,\mathbb C})
   =\frac{|u|^2+t^2}{t^2}F_u(t).
\]
The usual complex intersection body I_c(P) is characterized by \(\pi\rho_{I_c(P)}(w/|w|)^2=V_{2n}(P\cap w^{\perp,\mathbb C})\) (source Eq5, prior KPZ 2012/13). By their complex Busemann theorem, I_c(P) is convex. Hence define \(g(w)=\|w\|_{I_c(P)}/\sqrt\pi\), a norm, whose restriction to \(\mathbb C^n\times\mathbb R\) satisfies exactly
\[
 g(u,t)=t/\sqrt{F_u(t)},\quad t>0 .
\]
This holds also u=0 for t>0. At t=0 use continuous norm, no division by zero. The norm is separately invariant under \(u\mapsto -u\) and \(t\mapsto -t\), because the body's defining central sections are carried by corresponding unitary invariances of P.

**Step 2: fractional moment reduces to a log-concave radial integral.**
Let \(G=\{(z,t)\in\mathbb C^n\times\mathbb R:g(z,t)\le1\}\) and \(R(z)=\max\{t\ge0:(z,t)\in G\}\) for z in its projection onto the first factor, zero outside. This is a compact convex body symmetric in t with each vertical fiber [-R(z),R(z)]. R is nonnegative, bounded, concave on the compact projection, even, and strictly positive near 0. For r=2−q∈(0,2), the function f=R^r extended by zero is even log-concave (concavity of R implies log-concavity when positive, and if either value is zero the log-concavity inequality trivial). It has bounded support and is strictly positive in a neighborhood of 0; in particular, every ray has a nonzero finite radial integral.

By layer cake and Tonelli, for u≠0,
\[
 \begin{aligned}
 M_q(u)&=\int_K|\langle x,u\rangle|^{-q}dx
     =q\int_0^\infty F_u(t)t^{-q-1}\,dt\\
 &=q\int_0^\infty g(u,t)^{-2}t^{r-1}\,dt\\
 &=q\int_0^\infty 2s^{-3}\left(\int_{\{t\ge0:g(u,t)\le s\}}t^{r-1}\,dt\right)ds\\
 &=\frac{2q}{r}\int_0^\infty s^{r-3}R(u/s)^rds
 =\frac{2q}{r}\int_0^\infty f(vu)v^{q-1}dv.
 \end{aligned}
\]
The first identity uses \(a^{-q}=q\int_a^\infty t^{-q-1}dt\) for a>0. Third uses \(a^{-2}=\int_a^\infty2s^{-3}ds\); fourth uses homogeneity and vertical interval extent sR(u/s), including empty and degenerate fibers where weighted integral zero. Last is substitution v=1/s, exponent 1-r=q−1. Ball's radial norm theorem for even log-concave f (for q≥1 in original sufficient classical statement, the proof below works all q>0) gives \(u\mapsto (\int f(vu)v^{q-1}dv)^{-1/q}\) a norm. By the exact identity, N_q is a norm, thus the original star body I_{C,-q}K is convex. This establishes whole missing -2<p<-1 and recovers negative p>-1. Since M_q(cu)=M_q(u) for |c|=1, it is indeed a complex norm.

**Optional self-contained proof of the Ball lemma in our exact setting.**
Let f≥0 even, log-concave, bounded compact support and f positive near 0; in our case R concave gives continuity along the interior of every radial support. Let \(I(u)=\int_0^\infty f(tu)t^{q-1}dt\) for u≠0, q>0. It is finite positive, with gauge B(u)=I(u)^{-1/q} homogeneous. By evenness and homogeneity, to show convex unit ball it is enough to take B(u)=B(v)=1, and z=(1−λ)u+λv, 0<λ<1. The z=0 case trivial. Let r(a),s(a), a∈(0,1), be inverse cumulative mass functions of the radial probability densities \(f(ru)r^{q-1},f(sv)s^{q-1}\) (total mass 1 by assumption), strictly positive continuous on radial support interiors, possibly with endpoint jump. Thus r',s'>0 and \(f(ru)r^{q-1}r'=f(sv)s^{q-1}s'=1\). Set \(h=[(1−λ)/r+λ/s]^{-1}\), \(A=(1−λ)h/r,B'=λh/s\); A+B'=1, \(h z=A(ru)+B'(sv)\), \(h=Ar+B's\), \(h'=h(A r'/r+B' s'/s)\). Log-concavity, AM–GM applied to each weighted sum yields
\[
 f(hz)h^{q-1}h'
 \ge h^q\left[f(ru)r'/r\right]^A
             \left[f(sv)s'/s\right]^{B'}
 = (h/(r^A s^{B'}))^q \ge1 .
\]
All radial masses on a∈(0,1) positive and h strictly increasing; monotone substitution in integral gives I(z)≥∫_0^1 1\,da=1 (first restrict [η,1−η] then let η↓0). B(z)≤1. This is Ball's norm construction (credited; proof provided so no need for unread primary theorem numbering).

## 2. Companion: S¹ assumption cannot be dropped even in entire missing range
For every fixed q∈(1,2) and every n≥1, there exist **origin-symmetric ellipsoids** C⊂C, K⊂C^n such that I_{C,-q}K is not convex. In n=1 this is already a complex plane example, and for all n the failure occurs in first complex-coordinate plane. This completes the negative counterexamples missing in §4.4; source's Prop4.12 already had non-S¹ counterexamples for p≥−1 and p<1. Context rather than independent new original count.

Take \(C_\varepsilon\) ellipse with semiaxes 1 and ε>0, support \(h_{C_\varepsilon}(s+it)=(s^2+\varepsilon^2t^2)^{1/2}\). In the first complex coordinate plane, let Eδ ellipse with real semiaxis δ^{-1} and imaginary semiaxis 1, δ>0. Set
\[
  K_\delta=\{(z_1,\ldots,z_n): \delta^2(\Re z_1)^2+(\Im z_1)^2+\sum_{j=2}^n|z_j|^2\le1\}.
\]
It is an origin-symmetric ellipsoid, and n≥2 optional although original dimensional hypotheses satisfied. For δ≠1 it is not S¹-invariant. With u unit in first plane and x,y coordinates of the projected complex inner product, integrate remaining dimensions to obtain marginal
\[
 F_u(x,y)=\kappa_{2n-2}\Big(1-\|x u+y Ju\|_{E_\delta}^2\Big)_+^{n-1},
\]
supported in rotated ellipse (n=1 interpret as indicator and κ₀=1). Signs/conjugation only flip y, which does not affect the quadratic h. For each fixed δ and u, F_u is bounded and compactly supported; F_u(εs,y)→F_u(0,y) a.e. including n=1 except endpoints. By changing x=εs,
\[
 \varepsilon^{q-1}\int_K h_{C_\varepsilon u}(z)^{-q}\,dz=
 \int_\mathbb R\int_\mathbb R F_u(\varepsilon s,y)(s^2+y^2)^{-q/2}ds\,dy
 \longrightarrow c_q\int_\mathbb R F_u(0,y)|y|^{1-q}dy
 =c_{n,q}\rho_{E_\delta}(Ju)^{2-q}.
\]
Justification: dominated by \(\kappa_{2n-2}\mathbf1_{\{|y|\le\max(1,\delta^{-1})\}}(s^2+y^2)^{-q/2}\), integrable because q<2 near (0,0) and q>1 as |s|→∞ in bounded y strip. F_u(0,y)=κ_{2n−2}(1−y²/ρ_{Eδ}(Ju)²)_+^{n−1}, so substitution y=rτ yields exponent 2−q and positive constant independent of u,δ. c_q=∫_R(1+s²)^(-q/2)ds>0. In n=1 same formula with indicator. Thus on all nonzero u in first plane (by homogeneity), the scaled Minkowski gauge of I_{Cε,-q}Kδ,
\[
 c_{n,q}^{1/q}\varepsilon^{-(q-1)/q}\|u\|_{I_{C_\varepsilon,-q}K_\delta},
\]
converges as ε↓0 to
\[
 H_\delta(u)=|u|^{1-a}\|Ju\|_{E_\delta}^a,
 \quad a=(2-q)/q\in(0,1).
\]
For \(u=(u_1,u_2)\in\mathbb R^2\), \(\|Ju\|_{E_\delta}=(u_1^2+\delta^2u_2^2)^{1/2}\), so for each u, as δ↓0, \(H_\delta(u)\to H_0(u)=|u|^{1-a}|u_1|^a\). Not convex: take U=(0,1), V=(1,1), W=(U+V)/2=(1/2,1). Then H₀(U)=0, H₀(V)=(√2)^{1-a}, \(H_0(W)=(\sqrt5/2)^{1-a}(1/2)^a\), and
\[
 \frac{H_0(W)}{(H_0(U)+H_0(V))/2}
 = (\sqrt{5/2})^{\,1-a}>1 .
\]
Fix a sufficiently small positive δ by this strict margin, then sufficiently small positive ε using the three pointwise convergences with that fixed δ. The gauge of I_{Cε,-q}Kδ violates midpoint convexity on first complex-coordinate plane; hence the star body is not convex. All choices strictly positive so both ellipsoids full dimensional; no singular-limit counterexample alone. This is valid for each q in the whole missing interval. No claim for simultaneously all q with one fixed pair, or that individual non-S¹ bodies never yield convex output; just no unconditional theorem without S¹ invariance.

