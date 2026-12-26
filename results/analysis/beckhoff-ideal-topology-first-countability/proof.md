# Failure of first countability for the ideal-space topology

[Original question](https://matwbn.icm.edu.pl/ksiazki/sm/sm115/sm11527.pdf#page=9), Beckhoff (1995), p. 205. The τ∞ clause is the main result; the adjacent τc clause is prior-implied.

Definitions at pp190–192: Id(A) closed two-sided ideals, including 0 and A. For k≥1 an integer, S_k(A) is the space of submultiplicative seminorms p with p(a)≤k||a|| for all a, equipped with pointwise convergence. Every I occurs as kernel of its quotient seminorm q_I≤||·||. κ_k:S_k→Id(A), p↦ker p; τ_k is its quotient topology; τ∞= intersection of the decreasing topologies τ_k, NOT a join. Equivalently a set is τ∞ open iff all κ_k inverse images are open. In particular a sequence of kernels of p_n→p in a SINGLE common S_K converges in τ_K, hence in τ∞; no need to have p_n bounded by every k. The source also observes τ∞⊂τ_s (quotient-norm topology). τ_c has basic sets U(C)={I:I∩C=∅} for norm-compact C⊂A. For clarity we prove τ_c⊂τ∞ directly: κ_k^{-1}(U(C)) consists of p with min_C p>0, which is open because p∈S_k are uniformly k-Lipschitz and pointwise convergence is uniform on a fixed compact C (use finite nets).

## Main theorem, quantitative local description

Let H be infinite-dimensional separable complex Hilbert space, A=ℂ⊕_1 H, with multiplication
 (λ,x)(μ,y)=(λμ,λy+μx), and norm |λ|+||x||.
This is a separable unital commutative Banach algebra, its square-zero subspace 0⊕H a closed ideal. Let I_v=0⊕ℂv for v in the norm unit sphere S(H). Each I_v is a nonzero closed two-sided ideal.

For every τ∞-open neighborhood U of the zero ideal, the excluded unit directions
 E(U)={v∈S(H):I_v∉U}
form a norm compact set. Conversely every compact subset E⊂S(H) invariant under multiplication by phases is exactly E(U) for some τ_c-open (hence τ∞-open) neighborhood of zero. It follows that neither topology is first countable at zero, even within the subspace consisting of zero and all one-dimensional ideals I_v. In particular neither is second countable.

Proof. Suppose E(U) not relatively norm compact. There exists an ε-separated sequence v_n∈E(U). By weak sequential compactness of the Hilbert ball pass to v_n⇀v. If ||v||=1, weak convergence and equality of norms force norm convergence, impossible. Thus ||v||<1. Set w_n=v_n−v, and use inner product linear in first coordinate. We have
 d_n=⟨v_n,w_n⟩=1−⟨v_n,v⟩→1−||v||²>0.
Discard finitely many terms so d_n≠0 and uniformly bounded away from zero. The linear functionals
 φ_n(y)=⟨y,w_n⟩/d_n
satisfy φ_n(v_n)=1, are uniformly bounded, and φ_n(y)→0 for every fixed y since w_n⇀0. Hence
 T_n y=y−φ_n(y)v_n
are uniformly bounded, have kernel exactly ℂv_n, and converge strongly to identity.

Define p_n(λ,y)=|λ|+||T_n y||. They are seminorms, and submultiplicative since
 p_n((λ,x)(μ,y)) ≤ |λμ|+|λ| ||T_n y||+|μ| ||T_n x|| ≤ p_n(λ,x)p_n(μ,y).
Uniform boundedness of T_n gives a single integer K with p_n≤K||·||. Their pointwise limit is the original norm p∈S_K and ker p=0, whereas ker p_n=I_{v_n}. By continuity of κ_K into τ∞ we have I_{v_n}→0 in τ∞, contradicting every I_{v_n}∉U. Thus E(U) is relatively compact.

It is norm closed in the norm sphere as well. Indeed v↦I_v is continuous into τ∞: its quotient seminorm is
 q_{I_v}(λ,x)=|λ|+sqrt(||x||²−|⟨x,v⟩|²),
which varies pointwise continuously with v and belongs to S_1. Compose this map with κ_1. As S(H) is norm closed in the complete Hilbert space, E(U) is compact. It is phase invariant by definition.

Conversely, take a compact phase-invariant E⊂S(H). The compact subset C={0}×E of A is disjoint from zero. The basic τ_c neighborhood U(C) excludes I_v precisely when ℂv meets E, equivalently v∈E. (E empty gives full space.) Thus the exact neighborhood trace on the family of lines is the complement of a compact phase-invariant set, for both τ_c and τ∞.

Now suppose (U_n) is a countable open neighborhood base at zero in either topology (or the line-plus-zero subspace). For every v∈S(H), U({(0,v)}) is a τ_c and τ∞ neighborhood of zero missing I_v, so some U_n also misses I_v. Consequently S(H)=⋃_n E(U_n), a countable union of norm-compact sets. But the infinite-dimensional Hilbert sphere is a complete metric space and compact subsets have empty interior: given any v in a sphere neighborhood, the points sqrt(1−δ²)v+δe_j, where e_j is an orthonormal sequence in v^⊥ and δ>0 sufficiently small, lie in that neighborhood and are uniformly separated. Baire forbids the countable compact cover. Thus both topologies fail first countability, hence second countability. This proof includes the subspace claim because relative open neighborhoods lift to ambient open neighborhoods.

## Stronger uniform-algebra example

In fact the square-zero quotient method proves the same negative for any separable Banach algebra B admitting a bounded surjective algebra homomorphism π onto A. Put J=kerπ and I'_v=π^{-1}(I_v). Any open τ∞ neighborhood of J can exclude only a relatively compact set of unit directions, by composing the seminorms p_n above with π: they remain submultiplicative, uniformly bounded by K||π||||·||, converge pointwise to ||π(·)||, with kernels I'_v and J. Closedness follows from pointwise continuity of q_{I_v}∘π, all in a single bounded seminorm family. For any direction v choose b with π(b)=(0,v); U({b}) is a τ_c neighborhood of J missing I'_v, so the same Baire argument works. In this more general quotient situation we do not need to claim the exact converse local trace unless there is a bounded continuous linear right inverse of π; the counterexample only uses compact exclusions plus point separation.

Construct a separable uniform algebra with such quotient as follows. Let K be the closed unit ball of a separable infinite-dimensional complex Hilbert space H, equipped with the weak topology. K is compact metrizable. Let B⊂C(K) be the uniform closure of holomorphic polynomials in finitely many coordinates relative to a fixed orthonormal basis. This is a separable unital commutative uniform algebra separating K; separability follows from finite-variable polynomials with rational real and imaginary coefficients. It is semisimple because distinct functions are separated by evaluation characters.

For polynomial f, its constant and homogeneous linear parts are f_0=f(0) and f_1(x)=∫_0^{2π}f(e^{it}x)e^{-it}dt/(2π). Both maps have operator norm ≤1 in sup norm on K. Hence these components extend to B by uniform limits; f_1 lies in H* (continuous complex-linear functionals), since on K uniform norm is exactly operator norm, and H* is complete. Define π(f)=(f_0,f_1)∈ℂ⊕_1 H*. For polynomials, constant and linear pieces of fg are f_0g_0 and f_0g_1+g_0f_1. Passing to uniform limits proves π is a bounded homomorphism. It is onto because affine functions in ℂ+H* belong to B by finite-coordinate approximation. H* is a separable infinite-dimensional Hilbert space, so the preceding quotient argument applies. Thus τ∞ also fails first countability for a separable semisimple uniform algebra. The affine map gives a bounded continuous linear right inverse of π if one wants the exact local compact-complement trace for that example as well.


## Related work

Beckhoff's 1996 Theorem 6, as quoted in his 1997 paper p. 2860, and the latter paper's Example 1 p. 2865 already imply non-first-countability of τc for some separable Banach algebra. Somerset's 1999 and Feinstein–Somerset's 1998 first-countability dichotomies concern the distinct τr topology. Exact coverage of the inaccessible 1996, 1997 weak-topology, and 1998 synthesis papers remains a limitation. See [references](refs.bib).

Research led by OpenAI Dot. A separate mathematical root review passed. No formalization claim.
