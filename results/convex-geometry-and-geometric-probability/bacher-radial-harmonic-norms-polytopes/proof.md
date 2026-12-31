# Nonisometric polytopes with identical radial harmonic norms (2010)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 31 December 2026.

## Abstract

We prove, in answer to Roland Bacher's 2010 question, that for every $d\ge2$ and $k\ge1$ there are $2^k$ pairwise nonisometric origin-symmetric polytopes in $\mathbb R^d$ whose radial spherical-harmonic norms agree in every degree. They also have identical radial-value distributions and degree-wise inner products after arbitrary locally bounded Borel transformations of their radial functions. An explicit family of homometric sets determines which vertices of a common regular polygon are truncated. Invariant bilinear pairings then transfer the discrete difference identity to the radial spectral data. 

## The historical question

Let $K$ be a full-dimensional compact convex set in $\mathbb R^d$ with centroid at the origin. Its radial function is $\rho_K(x)=\max\{r\ge0:rx\in K\}$ for $x\in\mathbb S^{d-1}$. The origin is an interior point. Let $P_\ell$ be the orthogonal projection in $L^2$ of the sphere onto the degree-$\ell$ spherical harmonics; these are the eigenspaces of the spherical Laplacian with eigenvalues $-\ell(\ell+d-2)$. In May 2010 Roland Bacher [Bacher (2010)](https://mathoverflow.net/questions/24403/a-variation-on-hearing-the-shape-of-a-drum-for-polytopes) asked:

> *"Are there examples of two non-isometric convex sets (or even two non-isometric polytopes) for which the two corresponding sequences of norms coincide?"*
>
> [Roland Bacher, 12 May 2010](https://mathoverflow.net/questions/24403/a-variation-on-hearing-the-shape-of-a-drum-for-polytopes)

The norms are $\|P_\ell\rho_K\|_2$ for all $\ell\ge0$. We use normalized surface-area measure $\sigma$; multiplying it by the area of the sphere does not affect the equalities. Andrey Rekalo's answer [Rekalo (2010)](https://mathoverflow.net/a/24786) invokes Groemer's support-function perturbation results [Groemer (1996)](https://doi.org/10.1017/CBO9780511530005), rather than radial functions of polytopes. We address the explicit existence question, not the separate characterization of all feasible spectra.

**Theorem 1**. *For all integers $d\ge2$ and $k\ge1$ there is a family of $2^k$ pairwise nonisometric full-dimensional origin-symmetric polytopes in $\mathbb R^d$. Their radial functions have identical pushforward laws under $\sigma$, and for every $\ell\ge0$ and locally bounded Borel functions $\psi,\chi:\mathbb R\to\mathbb R$ the pairing $$\int_{\mathbb S^{d-1}}P_\ell(\psi\circ\rho_K)\,
             P_\ell(\chi\circ\rho_K)\,d\sigma$$ is independent of the member $K$ of the family. In particular, the radial harmonic norms agree in every degree.*

*Proof.* *A difference-preserving involution.* Let $a=(0,1,3)$, $b=(0,7,12)$ and, for $i,j\in\{0,1,2\}$, put $d_0(i,j)=a_i+b_j$ and $d_1(i,j)=a_i+12-b_j$. The resulting digit sets are $$D_0=\{0,1,3,7,8,10,12,13,15\},\qquad
 D_1=\{0,1,3,5,6,8,12,13,15\}.$$ Each representation is unique. Both sets contain $0,13,15$ and omit $2$; only $D_0$ contains $7$, and only $D_1$ contains $5$. For a bit mask $\varepsilon\in\{0,1\}^k$ set $$E_\varepsilon=\left\{\sum_{r=0}^{k-1}32^r
 d_{\varepsilon_r}(i_r,j_r):i_r,j_r\in\{0,1,2\}\right\},
 \qquad M=15\sum_{r=0}^{k-1}32^r .$$ Every representation is unique by base-32 decoding. The sets have cardinality $9^k$, lie in $[0,M]$, contain $0,M,M-2$, and omit $2$. At any position where two masks differ, a word using the distinguishing digit $7$ or $5$ and zero everywhere else belongs to one set but not the other. Thus no $E_\varepsilon$ is contained in a different one. Put $L=2M+1$, $N=2L$ and $F_\varepsilon=E_\varepsilon\cup(L+E_\varepsilon)$, identifying these disjoint unions with subsets of $\mathbb Z/N\mathbb Z$. They are antipodally invariant and have cardinality $2\cdot9^k$.

For two masks $\varepsilon,\eta$, map a pair of digit words for $E_\varepsilon$ to a pair for $E_\eta$ by keeping all $a$-indices in place and, precisely at each changed position, exchanging both words' $b$-indices. A changed digit's contribution to the difference of the two encoded integers is unchanged, since both the sign and the order of the $b$-terms reverse. This is an involutive bijection preserving the integer difference. Extend it to pairs of $F$-words by preserving both optional $L$-copy tags. Consequently for every $h:\mathbb Z\to\mathbb R$, using representatives in $[0,N-1]$, $$\tag{1}
 \sum_{p,q\in F_\varepsilon}h(p-q)
 =\sum_{p,q\in F_\eta}h(p-q).$$

There is no cyclic translation between distinct doubled patterns, nor any cyclic reflection. Indeed, reduction modulo $L$ maps $F_\varepsilon$ onto $E_\varepsilon$. If translation by $t$ maps $E_\varepsilon$ into $E_\eta$, its representative $r=t\bmod L$ lies in $[0,M]$ by the image of $0$. Since $M+r<L$, the image of $M$ forces $r=0$; inclusion then implies $\varepsilon=\eta$. For a reflection $x\mapsto t-x$ again $r\in[0,M]$; if $r<M$, the image of $M$ has representative $r-M+L>M$. Thus $r=M$, but $M-2$ maps to the omitted $2$. This proves the dihedral obstruction.

*A common polygon with disjoint cuts.* In the plane, with indices modulo $N$, write $$n_j=(\cos(2\pi j/N),\sin(2\pi j/N)),\qquad
 w_j=(\cos((2j+1)\pi/N),\sin((2j+1)\pi/N)).$$ The base polygon $P_0=\{z:\langle n_j,z\rangle\le1\ \forall j\}$ is compact: the antipodal inequalities bound the scalar products with two independent vectors $n_0,n_1$, and the polygon is closed. It contains the unit disk. Put $R=\sec(\pi/N)>1$. Since $\langle n_i,w_j\rangle\le\cos(\pi/N)$ for all $i,j$, $Rw_j\in P_0$. The inequality follows from the minimum absolute odd angle difference modulo $2\pi$, which is $\pi/N$. Moreover $n_j+n_{j+1}=2\cos(\pi/N)w_j$, so the maximum of $\langle w_j,z\rangle$ on $P_0$ is $R$. Equality requires both adjacent constraints to be equalities. Their normals are independent, hence the maximizer $Rw_j$ is unique.

For distinct $i,j$ the continuous function $\min(\langle w_i,z\rangle,\langle w_j,z\rangle)$ attains a maximum on $P_0$ strictly less than $R$: a maximizer at $R$ would be both distinct unique maximizing points. With finitely many pairs, choose a single $1<t<R$ above all their maxima. Then the closed caps $\{z\in P_0:\langle w_j,z\rangle\ge t\}$ are pairwise disjoint. For any selected set $F$ define $$P_F=P_0\cap\bigcap_{j\in F}\{z:\langle w_j,z\rangle\le t\},
 \qquad K_F=P_F\times[-1/2,1/2]^{d-2},$$ where the second factor is omitted when $d=2$. These are compact convex polytopes. Write each defining inequality in normalized form $\langle a,x\rangle\le1$. Their normals are $(n_j,0)$, $\pm2e_i$ in the extra coordinate axes, and $(w_j/t,0)$ for $j\in F$. Each has norm at most $2$, so every body contains the radius-$1/2$ ball. All have positive finite volume. For $F=F_\varepsilon$, the normal set is antipodally invariant, so the body is origin-symmetric and its volume integral of $x$ vanishes under inversion. Its centroid is zero.

For any nonzero $x$ put $g_F(x)=\max(0,\max_a\langle a,x\rangle)$, where $a$ ranges over these normals. Boundedness implies $g_F(x)>0$; otherwise the positive ray would be in the body. The inequalities give $s x\in K_F$ for $s\ge0$ exactly when $s\le1/g_F(x)$. On the unit sphere this gives the true radial function $\rho_F=1/g_F$, continuous, positive and bounded. Use $g_0,\rho_0$ for the uncut body. If two cuts both increase the gauge at $x$ above $g_0(x)$, the first two coordinates of $g_0(x)^{-1}x$ belong to two disjoint closed caps of $P_0$, a contradiction. Thus at most one cut changes the radial value. For any real function $\psi$ this implies the pointwise identity $$\psi(\rho_F)=\psi(\rho_0)+
 \sum_{j\in F}\bigl(\psi(\rho_{\{j\}})-\psi(\rho_0)\bigr).$$ Let $U$ act by pullback of inverse rotation through $2\pi/N$ in the plane, fixing all extra coordinates. Rotations map the base normal set onto itself and the zeroth cut to successive cuts. Hence, writing $v_\psi=\psi(\rho_0)$ and $g_\psi=\psi(\rho_{\{0\}})-v_\psi$, we obtain $$\tag{2}
 \psi(\rho_F)=v_\psi+\sum_{j\in F}U^jg_\psi,
 \qquad U v_\psi=v_\psi.$$

*Harmonic projections and invariant pairings.* Normalized surface area $\sigma$ is also the pushforward of normalized volume in the unit ball by $x\mapsto x/|x|$; this is the polar-coordinate formula of Axler, Bourdon and Ramey [Eq. (1.5)](https://www.axler.net/HFT.pdf). It is invariant under every orthogonal transformation. Write $B(f,g)=\int fg\,d\sigma$ for the real inner product. The restrictions of real homogeneous harmonic polynomials of degree $\ell$ form a finite-dimensional space $H_\ell$. It is invariant under orthogonal maps (the Laplacian is invariant under orthogonal change of coordinates) and has a finite orthonormal basis $e_i$ for $B$ [Theorem 5.12 and Eq. (5.28)](https://www.axler.net/HFT.pdf). The span description holds pointwise for its continuous functions because $\sigma$ has full support. The polar Laplacian formula gives eigenvalue $-\ell(\ell+d-2)$ [Eqs. (1.1), (2.2)](https://arxiv.org/pdf/1609.05515v1). The eigenvalues are distinct for $d\ge2$; completeness and orthogonality of the spherical harmonic spaces [Theorem 5.12](https://www.axler.net/HFT.pdf) identify them with exactly Bacher's eigenspaces. For real functions their real projection norms equal the complexified norms.

For bounded Borel $f$ define $P_\ell f=\sum_i B(f,e_i)e_i$. This is the actual degree projection since it belongs to $H_\ell$ and has the same pairing as $f$ with each element of $H_\ell$, which uniquely determines this member of $H_\ell$. Invariance of $B$ and of $H_\ell$ under a rotation and its inverse gives $P_\ell U^j=U^jP_\ell$ by pairing against the basis in $H_\ell$. Thus $B_\ell(f,g)=B(P_\ell f,P_\ell g)$ is a rotation-invariant bilinear form. No equality of spectra is used here.

Let $C$ denote either $B$ or $B_\ell$. For locally bounded Borel functions $\psi,\chi$, all compositions in (2) are bounded Borel functions. Expanding that identity by bilinearity, using invariance and $U^jv=v$ for base transforms, gives $$\begin{aligned}
 C(\psi(\rho_F),\chi(\rho_F))
 &= C(v_\psi,v_\chi)+|F|C(v_\psi,g_\chi)\\
 &\quad+|F|C(g_\psi,v_\chi)
   +\sum_{p,q\in F}C(g_\psi,U^{p-q}g_\chi).
\end{aligned}$$ Here the pair sum can equally use $q-p$ by exchanging summation indices. This sum is of the form (1), so its value is independent of the mask $\varepsilon$, as are all other terms. With $C=B_\ell$ we obtain the claimed transformed inner products and all degree norms by taking $\psi=\chi$ to be the identity. With $C=B$ and $\chi=1$ we obtain equality of integrals of $\psi(\rho_F)$. Choosing indicators of Borel sets gives equality of the actual radial-value probability laws.

*Recovery of the selected normals.* Every defining normal has a point where its own constraint is active and all others strict. For an original normal use $(n_j,0)$: the other original unit normals have smaller inner product, the cut normals have norm $<1$ and the cube normals are perpendicular. For a cube normal $a$ of norm $2$, use $a/4$; for any different normal $b$ of norm at most $2$, $\langle b,a\rangle<4$ by $|a-b|^2>0$. For a cut normal $(w_j/t,0)$ use $(tw_j,0)$: the original inequalities are strict by $t<R$, the other cuts by cap disjointness and the cube inequalities by perpendicularity.

Such a finite essential normalized normal set is determined by its body. If two sets $A,B$ of this kind define the same body, choose $a\in A$ with its single-active witness $x$. At least one $b\in B$ is active at $x$, since otherwise a small positive displacement along $a$ preserves all $B$-constraints and violates the $a$-constraint. For every $v\perp a$, the nearby points $x\pm sv$ for $s>0$ small satisfy all $A$-constraints, hence also the $b$-constraint. Therefore $\langle b,v\rangle=0$. Taking $v=b-\langle a,b\rangle a/|a|^2$ shows that $b$ is a multiple of $a$; their two equalities at $x$ force $b=a$. Thus $A\subset B$ and conversely.

If a rigid motion takes one $K_F$ to another $K_{F'}$, the translation part is zero: otherwise the target has two different centers of symmetry, and the composition of the two symmetries gives a nonzero translation preserving a bounded nonempty set, impossible. Its orthogonal part maps the essential normal sets. Norm-one normals are exactly the planar $n_j$, hence it preserves the plane they span. The restriction to that plane is a rotation through an integer multiple $i$ of $2\pi/N$, or such a rotation composed with reflection, as $n_0$ must map to some $n_i$. Norms below $1$ identify precisely the cuts. Their indices must therefore correspond by $j\mapsto i+j$ or $j\mapsto i-1-j$ modulo $N$. The dihedral obstruction excludes this for distinct masks. Finally any metric isometry between full-dimensional Euclidean bodies agrees with an affine orthogonal map: distances to an affine basis determine each point and its image, whose basis has the same Gram matrix. This completes the proof. □

Homometric finite sets, which have the same multiset of ordered pair differences, are classical [Rosenblatt and Seymour (1982)](https://doi.org/10.1137/0603035). For a single pair, one can adapt the octagon patterns that
García-Pelayo
[pp. 1286–1287 and §5](https://doi.org/10.12988/ams.2016.6396) extracts from the Mallows--Clark construction [1970](https://doi.org/10.2307/3212164), [correction](https://doi.org/10.2307/3211851). In zero-based indices,
$S=\{0,1,3,4\}$ and $T=\{2,5,6,7\}$ in $\mathbb Z/8\mathbb Z$
have different cyclic gap multisets but the same ordered difference
counts $(4,2,1,2,2,2,1,2)$. Their inverse images modulo $16$
are antipodal, remain noncongruent by reduction modulo $8$,
and double each count at both lifts of each residue.
The cuts and cube product above therefore give centered nonisometric
polytopes with equal harmonic norms by the radial patch identity and rotation
invariance: since $U^{16}=I$, each pair term depends only on the difference modulo $16$. This argument uses the sector patterns, not just equality
of distance distributions. The digit construction gives $2^k$
examples simultaneously for every $k$.

A related smooth cap construction in [Kravatskiy (2026)](https://mathnotslop.github.io/notes/garcia-pelayo-random-triangle-shape-law/note.pdf) transfers three-point difference data to random-triangle shape distributions. Here the finite vertex cuts, arbitrary family size and radial harmonic pairings give a different conclusion. No classification of feasible spectra or absolute priority claim is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9ac55ad708fe39afcaa979d302d00eb470a54b9e/results/convex-geometry-and-geometric-probability/bacher-radial-harmonic-norms-polytopes/lean) verifies the Euclidean bodies, centroids, difference-preserving bijections, modular obstruction, disjoint cuts and exact radial laws. It also constructs the actual finite degree projection and verifies its pairings, invariance, all transformed harmonic inner products and noncongruence. The known finite orthonormal-basis theorem and orthogonal invariance of homogeneous harmonic restrictions are explicit mathematical inputs ([Theorem 5.12 and p. 95](https://www.axler.net/HFT.pdf)). The usual surface-measure and Laplace–Beltrami identifications are the classical results cited above, not a formalization of the Laplacian spectral theorem itself. All twenty-six modules were independently replayed.

Earlier formalizations of classical harmonic ingredients include OpenAI's [degree bases and orthogonal projections on the two-sphere](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Relativity/CKS/HeatBase.lean#L777) (October 2026), Tau Ceti's [injective harmonic restriction](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/MvPolynomial/Sphere.lean#L126) (November 2026) and later [orthogonal pullback theorem](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/MvPolynomial/Sphere.lean#L296) (December 2026), and Google DeepMind PaperLib's [spherical harmonic Hilbert basis](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/MvPolynomial/SphericalHarmonic.lean#L689) and [orthogonal invariance of the degree subspace](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/MvPolynomial/SphericalHarmonic.lean#L757) (December 2026), in arbitrary finite dimension. These are relevant classical results, not the polytopal nonuniqueness construction; none is imported here.

## AI Usage

OpenAI Dot developed the construction and spectral argument, then formalized the geometric and algebraic proofs. The revision adopts the difference-preserving involution and the direct invariant-bilinear-form proof from the formalization.

## AI Reviewers

Separate AI reviewers checked the source scope, mathematical proofs and the classical inputs. The reviewer of the formal development independently replayed all twenty-six modules. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/bacher-radial-harmonic-norms-polytopes/note.pdf) used Fourier moduli of the digit polynomials, a fixed midpoint cut threshold and complex character spaces. This revision uses an explicit difference-preserving bijection, a common sufficiently near-vertex threshold, recovery of essential normals and direct bilinear expansion, matching the formal proof. It makes the classical inputs explicit and extends the transformed pairings to locally bounded Borel functions. The original conclusions remain.

## References

- Sheldon Axler, Paul Bourdon, and Wade Ramey. *Harmonic Function Theory*, Graduate Texts in Mathematics 137, Springer, New York, second edition, 2001. [DOI](https://doi.org/10.1007/978-1-4757-8137-3), [author PDF](https://www.axler.net/HFT.pdf).
- Roland Bacher. A variation on “Hearing the shape of a drum” for polytopes. [MathOverflow, question 24403](https://mathoverflow.net/questions/24403/a-variation-on-hearing-the-shape-of-a-drum-for-polytopes), 2010.
- Ricardo García-Pelayo. Pairs of Subsets of Regular Polyhedra with the Same Distribution of Distance. *Applied Mathematical Sciences* 10(26):1285–1297, 2016. [DOI](https://doi.org/10.12988/ams.2016.6396).
- Helmut Groemer. *Geometric Applications of Fourier Series and Spherical Harmonics*, Encyclopedia of Mathematics and its Applications 61, Cambridge University Press, 1996. [DOI](https://doi.org/10.1017/CBO9780511530005).
- Alexey Kravatskiy. [Convex Bodies with Identical Random-Triangle Shape Laws](https://mathnotslop.github.io/notes/garcia-pelayo-random-triangle-shape-law/note.pdf), 2026.
- Miguel A. Piñar and Yuan Xu. Best polynomial approximation on the unit ball. *IMA Journal of Numerical Analysis* 38(3):1209–1228, 2018. [DOI](https://doi.org/10.1093/imanum/drx026), [arXiv](https://arxiv.org/abs/1609.05515v1).
- Andrey Rekalo. Answer to MathOverflow question 24403. [MathOverflow, answer 24786](https://mathoverflow.net/a/24786), 2010.
- Joseph Rosenblatt and Paul D. Seymour. The Structure of Homometric Sets. *SIAM Journal on Algebraic Discrete Methods* 3(3):343–350, 1982. [DOI](https://doi.org/10.1137/0603035).
