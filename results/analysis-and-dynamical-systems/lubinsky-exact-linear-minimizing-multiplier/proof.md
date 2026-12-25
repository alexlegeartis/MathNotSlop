# The exact degree-one minimizing multiplier (2004/2006)

Alexey Kravatskiy. Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/). 25 December 2026.

## Original question

[Baratchart et al., Electronic Transactions on Numerical Analysis 25 (2006), 511–525](https://emis.de/ft/18860), Section 6, Question 6.1(I), p. 517, attributed to Lubinsky following the 2004 Constructive Functions workshop:

> Compute Λ₁(ℓ; z), where ℓ(t)=t−a is a linear function.

Here Λₙ is the infimum of max on the unit circle |Q(t)S(t)| divided by |Q(z)S(z)| over nonzero polynomials S of degree at most n, for nonzero Q of degree n and interior z. The quotient with zero denominator is infinite. We answer Part (I) exactly, including uniqueness. The companion to Part (II) is separately labeled; its uniform small-value estimate is classical.

## Exact theorem (Part I)

If a=0, Λ₁(t;z)=1/|z| for z≠0 and +∞ for z=0. If a≠0, write a=Ae^{iθ} where A=|a|>0, w=e^{-iθ}z, B=A+A^{-1}, u=Re w, v=|w|²<1. For z≠a let s be the unique root in (0,1) of

P(s)=−1+(B−4u)s+3(1−v)s²+(4u−Bv)s³+v s⁴=0.

Then

Λ₁(t−a; z)=(A+s)(1+As)/(2√(As)|w−A||1+s w|).

A minimizing multiplier is S(t)=1+s e^{-iθ}t, unique up to nonzero complex factor. At z=a the value is infinity. The original definition assumes |z|<1; no formula for the boundary is needed (the uniform/global tail-area companion uses the boundary only as a null set). The quartic provides an exact finite algebraic computation rather than an unevaluated optimization.

### Proof
Rotate the variable to a=A>0 and evaluate at w. If w≠A, normalize S(w)=1 (homogeneity allows this), and minimize N(S)², where N(S)=max_|t|=1 |(t−A)S(t)|. This is a norm on the two-dimensional complex vector space of linear polynomials, since Q is nonzero and all polynomials have continuous boundary values. A minimum on the affine plane S(w)=1 exists by finite-dimensional compactness. Its squared value divided by |w−A|² is Λ₁².

**At least two norm-attaining circle points.** If the maximum of |Q(t)S(t)|² were attained only at t₀, its directional derivative in a direction H(t)=h(t−w) would equal
2 |t₀−A|² Re( conjugate(S(t₀)) h(t₀−w)).
Indeed the function is differentiable in each fixed boundary sample; the maximum over the compact circle has its derivative at a unique maximizer as seen by subsequences of nearby maximizers and the matching upper/lower directional bounds. The maximum is positive and |w|<1 implies t₀−w≠0, so choose complex h to make the derivative negative. This contradicts minimality under S(w)=1. Hence at least two distinct boundary contacts.

Write |S(e^{iφ})|²=γ(1+h cos(φ−ψ)), where γ>0 and 0≤h≤1. Since |e^{iφ}−A|²=C−2A cosφ with C=1+A², the product is
G(φ)=γ[C−Ah cosψ +(Ch cosψ−2A)cosφ + Ch sinψ sinφ − Ah cos(2φ−ψ)].
If h=0 the maximum is uniquely at φ=π, contrary to the contact lemma. Thus h>0. The nonnegative trig polynomial N(S)²−G has degree exactly 2. At its two distinct zeros φ₁,φ₂ each zero has even multiplicity. Therefore multiplying by t² (t=e^{iφ}) gives a polynomial of degree exactly 4 with exactly the two double circle roots, and matching it with |(t−e^{iφ₁})(t−e^{iφ₂})|² gives
N(S)²−G(φ)=K[cos(φ−m)−c]²
for K>0, m=(φ₁+φ₂)/2, c=cos((φ₁−φ₂)/2). The sign follows from nonnegativity. Compare second harmonics: +γAh cos(2φ−ψ)=(K/2)cos(2φ−2m), so m=ψ/2 mod π. Compare first harmonic vectors: the vector 2A−Ch e^{iψ} is a real multiple of e^{im} (if c=0 it is zero, still true). Rotating by e^{-im}, its imaginary part is, up to sign, −(2A+Ch)sin(ψ/2). Hence ψ=0 mod 2π. Both coefficients of S are nonzero and, after common phase, positive real.

At an optimum therefore S(t) is a nonzero multiple of 1+s t with s>0 real. If s>1 replace by s+t, preserving boundary modulus, while
|s+w|²−|1+s w|²=(s²−1)(1−|w|²)>0.
Thus s≤1. For such S, the squared boundary modulus is the quadratic
(C−2A x)(1+s²+2s x), x=cosφ.
Its parabola is strictly concave with vertex x_*=(C s−A(1+s²))/(4As). Having two distinct maximizing circle points is equivalent to −1<x_*<1, because either endpoint corresponds to only one circle point. Evaluating at the vertex gives
N(1+s t)²=C(1+s²)+[C s−A(1+s²)]²/(4As)
=[A(1+s²)+Cs]²/(4As)
=[(A+s)(1+As)]²/(4As).
This formula holds on an open neighborhood of any optimal s by the strict vertex condition. If s=1, differentiating log(N(1+s t)/|1+s w|) at s=1 gives
1/2−Re[w/(1+w)]=(1−v)/(2|1+w|²)>0,
so decreasing s improves the value. Thus 0<s<1 and the stationary equation is obtained by differentiating
[1+B s+s²]²/[s(1+2us+v s²)].
Writing D(s)=1+2us+v s², its vanishing logarithmic derivative is
2s D(s)(B+2s)−(1+Bs+s²)(D(s)+s D'(s))=0,
which expands to P(s)=0.

**Unique admissible root:** P(0)=−1 and P(1)=(1−v)(B+2)>0. Apply Descartes to (1+t)^4 P(t/(1+t)). Its coefficients in increasing order are
c₀=−1;
c₁=B−4u−4;
c₂=3(B−4u−1−v);
c₃=2+(3−v)B−8u−6v;
c₄=(1−v)(B+2)>0.
If c₁≥0 then c₂>0 because v<1. If c₂≥0 then B−4u≥1+v, and
c₃=2+(3−v)(B−4u)+4(1−v)u−6v
≥(1−v)(5+v−4√v)>0,
using u≥−√v. Hence the coefficient sequence, with zeros omitted, has exactly one sign change. The quartic has exactly one root in (0,1). Since the compactness/contact argument already guarantees a stationary optimum, this root necessarily satisfies the strict vertex condition and realizes the optimum. The harmonic argument also forces every minimizer to be this multiplier up to scale. For a=0, the boundary norm is ||S||∞ and |S(z)|≤||S||∞ by maximum modulus; equality for a nonzero constant gives the stated result, and strict interior maximum principle forces constant multipliers when z≠0. End of proof.

## Companion to Part II: full fixed-Q tail and uniform estimates
For arbitrary degree-n Q define
L_Q(z)=max{|S(z)|: deg S≤n, ||QS||∞≤1}.
Its unit ball is compact in finite dimension, so L_Q is continuous on the closed unit disk (indeed on C), strictly positive via a constant multiplier, and uniformly bounded there. Homogeneity gives Λ_n(Q;z)=1/(|Q(z)| L_Q(z)) at nonzeros of Q, and infinity at its zeros.

If no root of Q lies in the closed disk, the area in Part II is zero for all sufficiently large r. Otherwise let M be the largest multiplicity of a root in the closed disk. For each such root a of multiplicity m_a define c_a=|Q^{(m_a)}(a)/m_a!| L_Q(a)>0 and ω_a=1 if |a|<1 or 1/2 if |a|=1. Then
meas{ z: |z|≤1 and Λ_n(Q;z)≥r }
~ π r^{-2/M} Σ_{a: |a|≤1, m_a=M} ω_a c_a^{-2/M}
as r→∞.
Proof: away from disjoint small root neighborhoods, |Q|L_Q has a positive minimum. At a say |Q(z)|L_Q(z)=c_a |z−a|^{m_a}(1+o(1)), uniformly by continuity and polynomial factorization. The tail set there is sandwiched between the small disks centered a of radii [(1±ε)c_a r]^{-1/m_a}, intersected with the unit disk. These have areas asymptotic to ω_a π radius² as radius→0 (at |a|=1 use local half-plane via scaling). Distinct root neighborhoods do not overlap; terms of lower multiplicity are negligible. Let ε→0.

All constants L_Q(a) are given by a finite SDP: set d=2n, p=(p₀,...,p_d) affine in the coefficients of S through QS, and v(t)=(1,\bar t,...,\bar t^d)^T. The boundary constraint ||QS||∞≤1 is equivalent to existence of Hermitian G of order d+1 such that
Σ_{j=0}^{d−k} G_{j+k,j}=δ_{k0}, 0≤k≤d,
and [[G,p],[p*,1]]≽0.
Indeed v(t)*Gv(t)=1 using the diagonal sums (either orientation works because Hermitian and offdiagonals sum to zero). The Schur complement G−pp*≽0 implies 1−|QS(t)|²≥0. Conversely this nonnegative trigonometric polynomial of degree at most d has a polynomial spectral factor R of degree≤d by classical Fejér–Riesz; if r denotes its coefficient vector, take G=pp*+rr*. Maximize Re S(a) subject to these constraints; because boundary constraint is invariant under common phase, this maximum is L_Q(a). Thus the exact asymptotic coefficient is obtained by a finite explicit convex optimization.

The sharp uniform exponent prior-implied by earlier polynomial-small-value results is
π r^{-2/n}≤sup_deg Q=n meas{ |z|≤1: Λ_n(Q;z)≥r }≤min(π,4π r^{-2/n}), r≥1.
For the lower bound Q=t^n, maximum modulus yields Λ_n=|z|^{-n}. For the upper, S constant gives Λ_n≤||Q||∞/|Q(z)|. By Cuyt–Driver–Lubinsky's 1996 result on normalized polynomial small values, repeated by Lubinsky 1999, the latter level set has capacity≤2 r^{-1/n}; Pólya area-capacity yields the upper. Alternatively directly factor Q: each (1+A)/|z−A e^{iθ}| for A≥1 decreases with A on |z|<1, since its log derivative has numerator |w|²+Re w−A(1+Re w)≤|w|²−1. Project each exterior root radially to the unit circle, producing monic P of degree n all roots in the disk. Then ||Q||∞/|Q(z)|≤2^n/|P(z)|. Pólya's monic lemniscate bound gives area≤π(2^n/r)^{2/n}. This upper is not novel; the fixed-Q exact asymptotic is supplied as a companion, not counted as another solved historical problem without independent judgment.



## Related Work
[On the size of lemniscates of polynomials in one and several variables, Cuyt–Driver–Lubinsky (1996)](https://medialibrary.uantwerpen.be/oldcontent/container2652/files/papers/Cu_Dr_ea_siz_96.pdf); [Lubinsky 1997](https://doi.org/10.1155/S1025583497000143); [Lubinsky 1999](https://doi.org/10.1090/S0002-9939-99-04549-9); [Crane 2004](https://www.cambridge.org/core/journals/bulletin-of-the-london-mathematical-society/article/abs/the-areas-of-polynomial-images-and-preimages/EB08D3B0CD01A65BD87B42651116C1D6). These establish normalized polynomial small-value and area estimates, not the exact minimizing multiplier. Fejér–Riesz and Pólya's lemniscate bound are credited explicitly.

## AI Usage
OpenAI Dot developed the two-contact optimization and quartic proof, checked the historical source and related literature, and drafted the note.

## AI Reviewers
A separate OpenAI Dot review independently checked the original question, the harmonic factorization, the stationary quartic, and uniqueness via Descartes's rule. This is not a Lean formalization.
