# Continuous Cartesian primitives for multidimensional quasiasymptotics (2010)

## Original question

> To find the complete structure of quasiasymptotic behaviors of distributions in the multidimensional case. (Vindas, 2010, §6.2, p. 313.)


Vindas's 2010 §6.2 ([author PDF p20](https://cage.ugent.be/~jvindas/Publications_files/The%20Structure%20of%20quasiasymptotics%20of%20distributions%2C%20BCP.pdf#page=20), published p313) asks for multidimensional structure. Neyt's 2020 [OP9.4.6, p172](https://backoffice.biblio.ugent.be/download/8673560/8673583#page=178) repeats the request in the ordinary pointwise primitive context. We prove the Cartesian continuous-primitive form for ordinary distributions. The 2006, 2012 and 2013 complete or partial spherical-representation work by Drozhzhinov and Zavialov is expressly prior (DOIs 10.1070/IM2006v070n06ABEH002341, 10.1070/IM2012v076n03ABEH002592, 10.13108/2013-5-1-17). The indexed primary later theorem statements use distribution-valued angular coefficients; the full English PDFs were unavailable for direct inspection. We make no prior-firstness claim about general structural descriptions, and do not address ultradistributions or arbitrary comparison scales.

## Theorem
Let d≥2, f∈D'(R^d), α∈R, L positive measurable slowly varying at the chosen endpoint e=0 or ∞. Put a(s)=s^α L(s). Distributional dilation is f(s·): <f(s·),φ>=s^{-d}<f,φ(·/s)>. Then the following are equivalent.

(A) f(s·)/a(s) converges in D'(R^d) to some distribution g as s→e (allow g=0; require g≠0 if using the nonzero convention).

(B) There are an integer M>max(−α,0), a finite family F_β indexed by |β|=M, and continuous A_β:S^{d−1}→C (real for real f), such that
f = Σ_{|β|=M} D^β F_β
in distributions, on a neighborhood of the origin when e=0, or all R^d when e=∞. The F_β are continuous on a neighborhood of zero in the first case, or all R^d in the second, and
sup_{ω∈S^{d−1}} | F_β(rω)/(r^{α+M}L(r)) − A_β(ω) | → 0 as r→e.

In the necessity direction M may be **any sufficiently large integer** (threshold depends on f, α and endpoint). The limit is explicitly
g = Σ_{|β|=M} D^β H_β, H_β(rω)=r^{α+M}A_β(ω), H_β(0)=0.
Every α, including −d,−d−1,..., is covered, no support assumptions anywhere. The same proof gives the exact O and o analogues: normalized dilation bounded in D' or tending to zero iff the continuous F_β have corresponding uniform spherical O(r^{α+M}L(r)) or o(...) (with sufficiently large M). This is within regularly varying scales only, not the separate §6.1 question. All statements are local near zero in that endpoint, naturally allowing arbitrary distribution behavior elsewhere.

## 1. Compact moment-neutral derivative lemma
Let K be compact in a connected open Ω⊂R^d. Fix an order k≥0. For every integer M≥d(k+2), every distribution T supported in K of order at most k, with <T,x^ν>=0 for |ν|<M (moments defined by any cutoff identically 1 near K), can be written
T = Σ_{|β|=M} D^β U_β
with continuous U_β supported in a *fixed* compact K'⊂Ω. Moreover the construction is linear in T and if a family T_j, all supported in K, is uniformly bounded in order-k distribution norm on a fixed compact test neighborhood, and converges in D' to T, then the constructed U_{β,j} converge uniformly on R^d to U_β. With convergence replaced by boundedness, the outputs are uniformly bounded. This property also yields continuous dependence on a continuous scalar parameter for locally uniformly order-bounded families.

### Box lemma
First take K compact in an axis-parallel open box B=∏ I_i. For each coordinate i choose smooth compactly supported bumps ρ_{i,b} on I_i, b=0,...,M−1, dual to monomials t^a of these degrees: ∫ t^a ρ_{i,b}(t)dt=δ_ab. Existence follows by inverting the positive-definite Gram matrix of monomials against a fixed positive bump (nonzero polynomial cannot vanish on an interval). Define the partial moment projector Π_i on compact distributions as
Π_i T = Σ_{b=0}^{M−1} ρ_{i,b}(x_i) ⊗ (∫ y_i^b T(dy_i,x_{\hat i})).
The latter integral is distributional: pair with y_i^b times an arbitrary test in other coordinates, with a cutoff=1 near the compact support. These projectors commute, are idempotent, preserve bounded order, and (I−Π_i)T has its first M partial moments in x_i zero as distributions in the other variables. Their supports are in a fixed compact subbox of B containing projections of K and bump supports.

Expand
T=Σ_{J⊂{1,...,d}} (∏_{i∈J}(I−Π_i))(∏_{i∉J}Π_i)T.
For nonempty J the term is a finite combination of products of smooth compact bumps in coordinates outside J and compact order-k distributions in coordinates J with partial moments of every degree 0,...,M−1 zero separately in each j∈J. Choose integers n_j≥k+2 for j∈J and Σ n_j=M, possible by M≥d(k+2); each n_j≤M. In coordinate j integrate n_j times from −∞, i.e. convolve with (x_j)_+^{n_j−1}/(n_j−1)! (partial convolution of compact distributions). The product kernel, restricted to a compact test neighborhood of the distribution support, is C^k in integration variables and depends continuously on x in C^k on compact ranges. Thus the resulting primitive in all J coordinates is continuous, with distributional mixed derivative ∏∂_j^{n_j} equal to the original term. It vanishes when any coordinate is below its support interval; above that interval the kernel is a polynomial of degree n_j−1<M in that integration variable, so partial moment vanishing makes it zero, even when other kernels are merely C^k (approximate those by smooth functions in C^k). The smooth factors outside J remain unchanged. Consequently the primitives have compact support inside B and derivative total order M.

For J empty the term is Σ_b <T,x^b>∏ ρ_{i,b_i}(x_i), over 0≤b_i<M. Terms with |b|<M vanish. For each remaining b choose integers 0≤n_i≤b_i with Σ n_i=M and take n_i-fold primitives of the smooth ρ_{i,b_i}, using zero-fold identity when n_i=0. Lower moments up to degree b_i−1 vanish by duality, so every primitive of positive order is smooth compactly supported in its interval. Again obtain exactly M total derivatives.

This is a fixed finite linear construction. All moments, projectors and primitive test kernels preserve convergence of uniformly order-k bounded families. For the continuous primitives, the relevant kernel family over the fixed compact support is compact in C^k, so convergence on smooth tests extends uniformly on this family: approximate by smooth tests and use a finite ε-net and uniform norm bound. This proves the claimed uniform continuity property inside the box. If needed, use cutoffs fixed on the union of original compact supports and bump supports to interpret C^k pairing.

### Transfer to connected Ω
Cover K by finitely many relatively compact axis-parallel boxes B_i⊂Ω. Enlarge this finite collection with boxes along paths in Ω so its intersection graph is connected (open connected Euclidean sets are path connected). Pick smooth χ_i supported in B_i with Σχ_i=1 near K. For each box and each nonempty overlap used in a fixed spanning tree choose smooth bumps η_{i,ν}, η_{ij,ν} supported therein and dual to all multivariate monomials of total degree <M; positive-definite Gram inversion works on every open subset. Put a_{i,ν}=<χ_i T,x^ν>. Each
χ_iT−Σ_ν a_{i,ν}η_{i,ν}
is compactly supported in its box and has all moments <M zero, hence has the box decomposition.
For each ν, Σ_i a_{i,ν}=0. Fix a base box. Express
Σ_i a_{i,ν}η_{i,ν}=Σ_i a_{i,ν}(η_{i,ν}−η_{base,ν})
as a telescoping sum along the spanning-tree paths, inserting η_{ij,ν} between the adjacent box bumps. Each resulting difference has its support in a single box and all moments <M zero. Apply the box lemma to these finitely many terms and sum. Supports remain in fixed compact union of subboxes in Ω; uniform convergence follows from the same finite linear construction. This proves the lemma.

## 2. Necessity: compensation converts scaled balls to moment-neutral annuli
Assume (A). For fixed compact support, the normalized f(s·)/a(s) form a uniformly finite-order family as s→e by uniform boundedness on the Fréchet space of smooth compactly supported tests. Choose a smooth radial ζ∈C_c^∞(R^d), ζ=1 near 0, and a fixed open annulus Ω={r_−<|x|<r_+} of enough width to contain the support of Eζ (E=x·∇), with this support strictly inside Ω. Since d≥2, Ω connected. Pick smooth η_ν supported in a fixed compact subannulus, monomial-dual for all |ν|<M, using the Gram construction. The width/compact support region for the η can be fixed independently of M, choosing bumps inside a fixed ball within Ω. Let s0=1 (or any convenient positive fixed scale).

Choose k large enough for the family f(s·)/a(s) on a ball containing supp ζ and Ω's annular support near the chosen endpoint, and also the unnormalized f(s·) for compact intervals of s in I=(0,s0] or [s0,∞) as appropriate, and f's order on compact support of ζ(x/s0) and correction terms. Intermediate compact intervals have finite order because f has finite order on the corresponding fixed compact ball. Choose any M≥d(k+2) with α+M>0. The order k can be chosen independently of M: the moment corrections are smooth and only introduce scalar coefficients, while multiplication by fixed ζ or Eζ preserves order. All slowly varying normalizations below are used near the chosen endpoint, where Potter and uniform convergence apply; L can be redefined away from the endpoint if necessary.

With s>0 set the ordinary scalar moment
m_ν(s)=<f(y), y^ν ζ(y/s)>,
and
B_s(x)=ζ(x/s)f(x) − Σ_{|ν|<M} m_ν(s) s^{-d−|ν|} η_ν(x/s).
By duality of η, <B_s,x^μ>=0 for ALL |μ|<M, since the test monomial integral of s^{-d−|ν|}η_ν(x/s) is s^{|μ|−|ν|}δ_{μν}=δ_{μν}. B_s has compact support in a ball of radius C s. The family is smooth in s in distribution pairings.

Write W_s=s∂_s B_s, differentiating at *fixed physical x*. Then W_s has the same zero moments (differentiate) and lies in the fixed rescaled annulus sK⊂sΩ, since Eζ is zero near zero and η_ν, Eη_ν are annular. The exact formula in scaled z=x/s is
W_s(sz)=−(Eζ)(z) f(sz) − Σ_ν s^{-d−|ν|} { [s m_ν'(s)−(d+|ν|)m_ν(s)]η_ν(z) − m_ν(s) Eη_ν(z)}.
There is no derivative of L here. Scaling the test in the moment formulas yields
m_ν(s)/(s^{d+|ν|}a(s)) = <f(s·)/a(s), z^ν ζ(z)> → q_ν,
s m_ν'(s)/(s^{d+|ν|}a(s)) = <f(s·)/a(s),−z^ν Eζ(z)> → q'_ν.
Thus T_s:=W_s(s·), supported in fixed compact K⊂Ω and moment-neutral, satisfies T_s/a(s)→T_* in D', with uniform order k on compact test support. All terms except Eζ f(s·) are smooth fixed bump functions times scalar coefficients; hence k independent of M, as required. The same holds for any compact s interval unnormalized, by scaling continuity and finite order of f over compact physical sets.

Apply part 1 in fixed connected Ω with chosen M, obtaining
T_s = Σ_{|β|=M} D_z^β u_{β,s}(z)
where u_{β,s} continuous, supported in fixed compact K'⊂Ω, and u_{β,s}/a(s)→u_{β,*} uniformly on R^d. The construction is linear and depends continuously on s, locally uniformly in z, because T_s varies continuously in D' and has locally uniform order bounds. Scale back:
W_s(x) = Σ_{|β|=M} D_x^β [s^M u_{β,s}(x/s)].
No summation multiplicities or factorials lost: D_x^β on u(x/s) contributes s^{-M}, canceling s^M.

## 3. Integrating across scales and exact boundary terms
Define for x≠0
F_β(x) = ∫_I s^M u_{β,s}(x/s) ds/s,
with I=(0,s0] at origin, I=[s0,∞) at infinity.
Because all u_{β,s} are supported in the same fixed annulus a_0≤|z|≤a_1 with a_0>0, the nonzero integrand for fixed x is restricted to s∈[|x|/a_1,|x|/a_0]. Hence the integral is finite and locally continuous away from 0. For x=rω, substitute s=r t:
F_β(rω)/(r^{α+M}L(r)) =
∫_{t∈I/r} t^{α+M} [L(rt)/L(r)] [u_{β,rt}(ω/t)/a(rt)] dt/t.
The integral is restricted to a fixed compact t interval [1/a_1,1/a_0]. Near the endpoint I/r eventually contains the full interval. By the uniform-convergence theorem for slowly varying functions, and uniform convergence of u_{β,s}/a(s), the ratio tends uniformly in ω to the continuous function
A_β(ω)=∫_{1/a_1}^{1/a_0} t^{α+M}u_{β,*}(ω/t) dt/t.
As α+M>0, r^{α+M}L(r)→0 at origin, so extend F_β continuously by F_β(0)=0. At infinity F_β already vanishes on a whole neighborhood of 0 because s≥s0 and the annulus has inner radius a_0; extend by zero.

The fundamental theorem of calculus for the smooth distribution family B_s gives B_b−B_a=∫_a^b W_s ds/s. Passing to integration endpoints is valid in distributions. At origin, for fixed test φ,
<B_s,φ> = s^d a(s) <B_s(s·)/a(s), φ(s·)−P_{M−1}φ(s·)>,
where P is Taylor polynomial at 0 and a fixed cutoff =1 near scaled support may be inserted. The subtracted polynomial pairs to zero because B_s has all moments <M zero. On the fixed compact support, the normalized B_s(s·)/a(s) are uniformly order-k bounded (use the explicit B formula and scalar normalized moments), while the test remainder C^k norm is O(s^M), as k≤M. Hence <B_s,φ>=O(s^{d+α+M}L(s))→0. Also ∫_0^{s0}∫ |s^M u_{β,s}(x/s) D^βφ(x)| dx ds/s is finite: near0 use support volume O(s^d), sup u≤C a(s), giving ∫ s^{d+M+α}L(s) ds/s finite; compact scale intervals harmless. Fubini with distributional derivatives yields
B_{s0} = Σ D^β F_β.
Near physical origin B_{s0}=f exactly because ζ≡1 and all η corrections vanish there. This is the necessary local representation.

At infinity B_s→f locally, in fact for every compact test eventually ζ(y/s)=1 and η(y/s)=0 on its support. Scale integration on compact tests is now locally finite at the upper endpoint (annular support). Thus
f−B_{s0} = Σ D^β F_β.
The compact B_{s0} has order ≤k and all moments <M zero; use the box lemma with a box containing its entire compact support to write B_{s0}=Σ D^β C_β with compactly supported continuous C_β. Absorb C_β into F_β without affecting their asymptotic sphere limits. This proves global (B).

## 4. Sufficiency and exact limit
For a continuous F_β as in (B), b=α+M>0, set H_β(rω)=r^b A_β(ω), H_β(0)=0. Then F_β(s·)/(s^bL(s))→H_β uniformly on compact sets of R^d. On compact annuli this is uniform spherical limit + uniform slowly-varying theorem. For |x| small, Potter with 0<ε<b gives bound C|x|^{b−ε} whenever s and s|x| lie near the chosen endpoint. At origin this covers all sufficiently small |x| (F_β(0)=0 by continuity and the asympt). At infinity the exceptional s|x| below some fixed radius contribute at most the compact sup of |F_β| divided by s^bL(s)→∞, hence uniformly negligible. Thus compact convergence holds even including x=0. It follows by passage to distributional derivatives and the dilation identity that
f(s·)/(s^αL(s)) = Σ_{|β|=M} D_x^β [F_β(sx)/(s^bL(s))] → Σ D^βH_β.
The local origin representation is valid on every fixed scaled compact for sufficiently small s. This proves (A) and the displayed limit. The limit is homogeneous of degree α, as expected.

For the O and o statements, run the same argument: uniform boundedness or convergence to zero of normalized W_s is inherited respectively from normalized f(s·), giving uniform O or o outputs by the moment-neutral lemma. The sufficiency uses the same compact annulus/near-zero Potter bounds (for o take the supremum normalized profile arbitrarily small at the endpoint). No supplementary assumption on L beyond positive measurable slow variation there.

## Related Work
The annular moment transfers through connected Ω are the decisive higher-dimensional step. They ensure all primitives have the same exact finite derivative order and continuous scalar angular profiles, even when critical moments are present. On R\{0} the two half-lines cannot be connected within the annulus, which explains why ordinary one-dimensional descriptions require separate critical logarithmic terms. We do not claim a uniform noncritical classification was absent before the 2012/2013 works, nor that their general anisotropic or ultradistribution scope is obtained. The new precise theorem is the continuous Cartesian primitive criterion for ordinary Schwartz distributions, in the pointwise asymptotic sense emphasized by the later 2020 request.

Optional illustration (not counted separately): for a homogeneous distribution g of any real degree α in d≥2, take f=g, L=1 and extract H_β as above. Every such g is a sum of M-th derivatives of continuous homogeneous functions of degree α+M>0, with no critical logs. Even δ and its derivatives are covered, because the compensating moments retain their mass in annular W_s. This confirms the theorem includes critical profiles rather than silently deleting them.


## AI Usage

Research led by OpenAI Dot.

## AI Reviewers

An OpenAI Dot research agent derived the compensated-ball construction and proof, and a separate OpenAI Dot parent independently reviewed the compact mixed primitives, annular moment transfer, endpoint/Fubini identities, and converse. No human verification or formalization is claimed.

