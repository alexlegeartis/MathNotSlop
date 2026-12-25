# The exact range of the Koplienko spectral shift function (2007)

## Source and precise scope

Fritz Gesztesy, Alexander Pushnitski and Barry Simon, “On the Koplienko spectral shift function, I. Basics,” Journal of Mathematical Physics, Analysis, Geometry 4(1) (2008), 63–107; arXiv:0705.3629v1, May 24, 2007. Official metadata https://www.mathnet.ru/eng/jmag85 and Caltech https://authors.library.caltech.edu/records/v88ga-mt387 ; primary author full PDF https://arxiv.org/pdf/0705.3629v1#page=29 and https://web.ma.utexas.edu/mp_arc/c/07/07-127.pdf#page=29 . Open Question 11.3 on author p.29, journal p.92 (PDF p.30); §6, author pp.19–20. Journal full PDF https://www.mathnet.ru/links/714e20fb78411f5e3df170ac5f24b88d/jmag85.pdf#page=30 . The question asks whether the class η(I₂) defined in §6 is every compactly supported integrable function, just Riemann-integrable functions, or an intermediate class. Context specifies nonnegative compactly supported L¹ functions and bounded self-adjoint A,B on a separable complex Hilbert space, with A−B∈I₂=S₂. Theorem 6.1 already constructs every nonnegative compactly supported Riemann-integrable function, using diagonal 2×2 swaps to realize rectangle profiles.

## Theorem

The exact class η(I₂) consists of all nonnegative compactly supported L¹(R) classes that admit an extended-valued nonnegative lower semicontinuous (lsc) representative. This class is strictly intermediate between the nonnegative compactly supported Riemann-integrable functions (under a.e. identification) and all nonnegative compactly supported L¹ functions.

We prove necessity and sufficiency with the same original normalization of the Koplienko trace formula
Tr(f(A)−f(B)−Df(B)[A−B]) = ∫ f''(t)η(t;A,B)dt.
In particular ∫η= ||A−B||₂²/2.

## Necessary lower semicontinuity

Let X=A−B∈S₂. On the Hilbert space S₂ with inner product ⟨U,V⟩=Tr(U*V), define left multiplication L_A(Y)=AY and right multiplication R_B(Y)=YB. Both are commuting bounded self-adjoint operators. Their joint spectral measure E on R² gives a finite positive measure
ν(S)=⟨X,E(S)X⟩,
of mass ||X||₂², with compact support in σ(A)×σ(B).

The diagonal projection E({(λ,μ):λ=μ}) is the orthogonal projection onto ker(L_A−R_B). It annihilates X. Indeed let Y∈S₂ satisfy AY=YB. Taking adjoints gives Y*A=BY*, so Y*Y commutes with B, hence so does |Y|. For n≥1, Y_n=Y 1_[1/n,∞)(|Y|) has finite rank (compactness of |Y|), is still an intertwiner, and Y_n→Y in S₂. Therefore
Tr(Y_n*X)=Tr(Y_n*A−Y_n*B)=Tr(BY_n*−Y_n*B)=0
by cyclicity for finite-rank operators. Taking the Hilbert–Schmidt limit gives ⟨Y,X⟩=0. Thus ν(diagonal)=0. This argument also handles continuously distributed joint spectra; no atomic-spectrum assumption.

For z∉R, write R_C(z)=(C−z)⁻¹. The exact resolvent identity yields
R_A−R_B+R_B X R_B = R_B X R_A X R_B.
The right-hand side is trace class, and cyclicity of a pair of Hilbert–Schmidt factors times bounded operators and joint functional calculus give
Tr(R_B X R_A X R_B)
= Tr(X R_A X R_B²)
= ∬ [(λ−z)(μ−z)²]⁻¹ ν(dλ,dμ).
The positive measure identity is justified for complex bounded resolvent factors by linearity of the joint spectral calculus. The left-hand side is the second-order remainder for f_z(t)=(t−z)⁻¹ because Df_z(B)[X]=−R_B X R_B.

For λ≠μ set
q_{λ,μ}(t)= |λ−t|/|λ−μ|² · 1_{(min(λ,μ),max(λ,μ))}(t),
with value zero at endpoints. It is nonnegative, lsc, supported between endpoints, has integral 1/2, and
∫ f''(t)q_{λ,μ}(t)dt
=∫_0^1 (1−s) f''(μ+s(λ−μ))ds
=[f(λ)−f(μ)−f'(μ)(λ−μ)]/(λ−μ)².
For f_z this last quotient is exactly [(λ−z)(μ−z)²]⁻¹. Put q=0 on the diagonal, harmless since ν gives it mass zero. The Borel function
η̃(t)=∫ q_{λ,μ}(t)ν(dλ,dμ)
is nonnegative and lsc by Fatou's lemma along every convergent real sequence, even where it is infinite. Its support is contained in the compact convex hull of σ(A)∪σ(B), and Tonelli gives ∫η̃=||X||₂²/2. Fubini with bounded f_z'' shows that η̃ satisfies the original resolvent Koplienko identity. Compactly supported L¹ representatives are unique: if d is their difference, ∫(t−z)⁻³ d(t)dt=0 for all nonreal z; expansion for |z| greater than a common support bound gives all polynomial moments zero; polynomial density in continuous functions on that interval yields d=0 a.e. Thus η=η̃ a.e.

## Sufficient construction

Suppose h≥0 is an extended lsc representative of a compactly supported L¹ function. Its positivity set is open, so if h is zero a.e. outside a compact interval it is identically zero outside that interval. The subgraph
G={(x,y)∈R²:0<y<h(x)}
is an open set of finite area ∫h with bounded horizontal projection. Use the usual nested dyadic square grid. Consider the maximal closed dyadic squares contained in G; maximal ancestors exist because G has finite area. The interiors of different maximal squares are disjoint, and every point of G not lying on one of the countably many dyadic grid lines belongs to one of these interiors: openness supplies a sufficiently small square with closure in G, and one can ascend the dyadic parents until maximal. Thus the union covers G up to a two-dimensional null set. Enumerate their open horizontal projections I_j=(a_j,b_j), side lengths ℓ_j=b_j−a_j. Fubini gives
h(x)=Σ_j ℓ_j 1_{I_j}(x) a.e.,
Σ_j ℓ_j²=|G|=∫h(x)dx<∞.
The empty set case is immediate.

On C² use the authors' original diagonal swap construction A_j=diag(b_j,a_j), B_j=diag(a_j,b_j). Its second-order scalar trace remainder is ℓ_j[f'(b_j)−f'(a_j)]=ℓ_j∫_(a_j,b_j) f''(t)dt, and ||A_j−B_j||₂²=2ℓ_j². Let A=⊕A_j, B=⊕B_j. Both operators are bounded because their diagonal entries lie in the same fixed compact interval, and A−B∈S₂. The direct-sum second-order resolvent remainders converge absolutely in trace norm, bounded by |Im z|⁻³ Σ_j||A_j−B_j||₂². Hence the trace formula holds with Σ_j ℓ_j1_{I_j}=h a.e. by monotone convergence and boundedness of f_z''. Uniqueness gives η(.;A,B)=h a.e.

The use of rectangle profiles is already the original authors' method. The sufficiency extension is the finite-area open-subgraph dyadic decomposition, which removes Riemann-integrability without increasing the Hilbert–Schmidt cost.

## Strictness

Every nonnegative compactly supported Riemann-integrable h has an lsc representative: replace it by its lower limit at each point, allowing neighborhoods to include the point itself. This is the lower semicontinuous envelope h_*(x)=sup_{δ>0} inf_{|y−x|<δ} h(y), equal to h at its continuity points and hence a.e. The original paper already proves the inclusion independently.

Let C⊂(0,1) be a compact nowhere dense set of positive Lebesgue measure. U=(0,1)\C is open, and indicator 1_U is lsc compactly supported. It has no Riemann-integrable representative: at every density point of C (almost every point of C), arbitrarily small neighborhoods meet both C in positive measure and U in positive measure. Any function a.e. equal to 1_U therefore has oscillation at least 1 at each such point, a positive-measure discontinuity set. On the other hand 1_C has no nonnegative lsc representative. If such h existed, {h>1/2} would be open and would have positive measure since h=1 a.e. on C. Each nonempty open interval meets the open complement of C in a positive-measure interval, contradicting h=0 a.e. off C. So the two inclusions are strict.


## Related work and scope

Koplienko’s 1984 trace formula (DOI 10.1007/BF00968686), the Birman–Solomyak double operator integral framework and the original authors' rectangle representation in Theorem 6.1 are credited. Peller’s 2024 *Besov spaces in operator theory* discusses related operator calculus. Potapov–Sukochev 2012 (DOI 10.1007/s00220-011-1338-2) settles a separate unitary/contraction trace-formula question. No exact earlier range characterization for Open Question 11.3 was located. We make no trace-class-range or absolutely-continuous-spectrum claim.

**AI Usage.** OpenAI Dot developed the positive mixed-spectral triangular kernel and the open-subgraph decomposition, checked sources and drafted the note.

**AI Reviewers.** A separate OpenAI Dot review independently checked the original statement and all mathematical steps. This is not a Lean formalization.
