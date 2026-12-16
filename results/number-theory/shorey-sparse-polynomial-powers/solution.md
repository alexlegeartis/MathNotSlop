# Shorey's conjecture on perfect powers of sparse polynomial values (2000)

Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Proof via reduction.** The arithmetic input is the effective truncated height inequality in OpenAI’s December 11 manuscript. No Lean formalization is asserted.

## Abstract

We prove the exact uniform assertion of Shorey's 2000 Conjecture 1.1: for a rational polynomial with a nonzero constant term, two distinct roots, and $L$ nonzero coefficients of height at most $H$, an integer perfect-power value $f(x)=y^m$ with $|y|>1$ has bounded exponent unless the indicated signed sum contains a proper vanishing subsum. The bound is computable in $L,H$. We use Ganz's conditional many-term radical argument with the effective truncated height theorem in OpenAI's December 11 manuscript, and Shorey's reduction. We further give a finite, computable template classification of every sufficiently high exponent solution, including the exceptional ones: $x$ lies in an explicit finite set, the polynomial is a sum of shifts of bounded-degree blocks, and the nonvanishing block and $y$ are determined by powers of the primitive base of $|x|$. The remaining exponent constraint is one integer linear equation and a sign test.

## Original Question

For a reduced rational $a/b$, $b>0$, set $H(a/b)=\max(|a|,b)$. Fix integers $L\ge2$ and $H\ge1$ (round up a real height bound). Consider
$$
 f(T)=\sum_{i=1}^{L} b_i T^{n_i},\qquad n_1>\cdots>n_L=0,\quad
 b_i\ne0,\quad H(b_i)\le H,
$$
with at least two distinct roots over $\overline{\mathbb Q}$. The equation is $f(x)=y^m$ for $x,y\in\mathbb Z$, $|y|>1$, and integer $m\ge2$. Shorey's [Conjecture 1.1, p.632](https://publi.math.unideb.hu/paper/609/download/10_5486_PMD_2000_2217.pdf#page=2) says that $m$ is bounded in $L,H$ unless the *specified* signed sum $y^m-b_1x^{n_1}-\cdots-b_L$ “has a proper subsum which vanishes.” A proper subsum means a nonempty strict subset of the listed summands (not a polynomial identity, and no re-expansion or regrouping is needed). A zero summand at $x=0$ is allowed in this exception. We will prove the exact statement, with a computable bound, and the following stronger description.

**Shorey’s conjecture.** There is a computable integer $M_{\rm nd}(L,H)$ such that every solution outside Shorey’s proper-subsum exception has $m\le M_{\rm nd}(L,H)$.

**Theorem 1 (finite templates).** One can compute integers $M(L,H)$ and $\Delta(L,H)$ so that every solution with $m>M(L,H)$ has $2\le |x|\le 2H^2$ and has the following form. Let $|x|=B^d$, where $B\ge2$ is an integer not itself a proper power and $d\ge1$. There are nonzero rational polynomials $G_0,\ldots,G_J$, $J\ge1$, each with nonzero constant coefficient, degree at most $\Delta$, and coefficient heights at most $H$, and nonnegative integer shifts $e_0,\ldots,e_J$, with $e_0>0$, such that
$$
f(T)=\sum_{j=0}^J T^{e_j} G_j(T),\qquad
G_j(x)=0\ (j>0),\qquad G_0(x)=\sigma B^t
$$
for $\sigma\in\{-1,1\}$ and $t\in\mathbb Z$. The shifted supports are disjoint, their total number of terms is $L$, and at least one shift is zero. For some integer $w\ge1$ and $\tau\in\{-1,1\}$,
$$
 y=\tau B^w,\qquad de_0+t=mw,\qquad
 \tau^m=\sigma(\operatorname{sgn}x)^{e_0}.
$$
Conversely, every such choice satisfying the original two-distinct-roots hypothesis gives a solution. Thus for fixed $L,H$ the list of possible $x,G_0,\dots,G_J,\sigma,t$ is computable and finite; only the integer shifts, $m,w$ and the allowed sign of $y$ run through the displayed constraints. This is a classification of all sufficiently high exponent solutions, not a claim that low exponents have finitely many solutions.

## 2. A computable form of the many-term radical input

For each integer $s\ge 2$, one can compute $C_s\ge1$ such that a primitive tuple $z=(z_1,\ldots,z_s)$ of nonzero integers with $\sum_i z_i=0$ and no proper vanishing subsum satisfies
$$
 h([z])=\log\max_i|z_i|\ \le\ C_s\left(1+\log\operatorname{rad}\!\left(\prod_i |z_i|\right)\right).
 \tag{1}
$$
Here we use the mechanism of [Ganz, Hexagon 2612.01836v1, Lemma 13.4 and Proposition 13.5, pp.75–77](https://hexagonmath.org/pdf/2612.01836v1#page=79). Ganz proves the qualitative inequality under his Hypothesis 13.3, in greater number-field generality; he explicitly uses the source manuscripts' arithmetic assertions as hypotheses in that paper. The computation in this section uses [Theorem A of OpenAI's December 11 manuscript, pinned commit 0a7d702..., lines 212–271](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271), not an assumption that ordinary three-term abc implies (1). We recall the geometric lemma and isolate how to compute every constant. For $s=2$, primitiveness leaves only $(1,-1)$ and its negative.

Let $X_s=(\sum_i Z_i=0)\subset\mathbb P^{s-1}$; let $U_s$ remove all coordinate hyperplanes and all proper-subsums hyperplanes. Write $D_s$ for the reduced coordinate boundary, **not** the full complement of $U_s$. Use downward induction on the dimension of reduced closed $\mathbb Q$-subvarieties $Y\subset X_s$ meeting $U_s$. Decompose into irreducible components effectively; dimension zero gives finitely many points with computable heights (solve the zero-dimensional equations for the rational points). If $\mathbb Q$-integral $Y$ is not geometrically integral, each rational point is on the union of pairwise intersections of its distinct geometric components: the Galois action on them is transitive, and a rational point is fixed. This union is a computable proper closed $\mathbb Q$-subset, obtained over a splitting field and descended (contraction of its ideal). Recurse there. Subsequent $Y$ is geometrically integral.

Resolve the projective $Y$ and then the pulled-back support of $D_s$, obtaining a smooth projective $\widetilde Y$ and a proper birational morphism $\pi$, with $\Delta=(\pi^{-1}D_s)_{\mathrm{red}}$ geometrically SNC. The chosen boundary does not include exceptional divisors above interior singular points. By Ganz's Lemma 13.4, $F=K_{\widetilde Y}+\Delta$ is big. Briefly, over $\mathbb C$ the logarithmic Gauss map on the smooth torus locus takes the tangent plane in the coordinates $d\log(Z_i/Z_s)$. If the general fibre has positive dimension, a curve in such a fibre has, on its completed smooth normalization, a nonzero integer vector of coordinate orders at some zero or pole of a nonconstant ratio. Residues of the constant tangent equations put this vector in the Gauss plane. Countable-union avoidance over $\mathbb C$ gives a *fixed* nonzero integer vector $u$ in the Gauss plane on a dense open. The derivation sending $Z_i/Z_s$ to $u_i Z_i/Z_s$ preserves the Laurent ideal; take $u_s=0$. Applying successive powers of this derivation to $\sum Z_i/Z_s=0$ and inverting the Vandermonde matrix for the distinct weights gives a proper subsum zero identically, contradicting $Y\cap U_s\ne\emptyset$. Thus the Gauss map is generically finite onto its image. Each coordinate ratio locally is a unit times a monomial in SNC parameters for $\Delta$, so the full exterior wedges of logarithmic differentials are sections of $F$ computing the Gauss map. This proves bigness with precisely that boundary and no new arithmetic primes.

Put $A=\pi^*\mathcal O_Y(1)$. It is big (birational pullback of ample) and globally generated by the original $Z_i$; use those generating sections for $h_A=h(\pi(\cdot))$. Present $F=L_1-L_0$ by tensoring with large powers of an upstairs very ample bundle until $L_1,L_0$ are globally generated and computing their sections. Find a positive integer $j$ and nonzero section $s_0$ of $jF-A$ by a terminating search, using bigness and the Kodaira lemma. Off $(s_0=0)$ there is a computable $C_*$ with
$$
j h_F-h_A\ge -C_* . \tag{2}
$$
In detail, generators of $jL_1$ are the full degree-$j$ products of the generators of $L_1$. Augment with $s_0$ times the product generators of $jL_0+A$. The projective image of this augmented map misses the locus where the original generators all vanish. Homogeneous Nullstellensatz identities write a power of each added coordinate as a combination of original coordinates modulo the image ideal. Evaluation, divided locally by the appropriate power of the coordinate maximum, bounds the ratio of augmented to original coordinate maxima by a computable local constant equal to $1$ outside finitely many primes. Sum its logarithms and round upwards. The projective height of the nonzero subtuple of added coordinates equals that of $jL_0+A$ and is no greater than the augmented height. The product tuples give the identities $h_{jL_1}=j h_{L_1}$ and $h_{jL_0+A}=j h_{L_0}+h_A$ for the indicated presentations. This gives (2) without an ineffective height comparison.

Use the projective integral graph-closure model over $\mathbb Z$ for $\pi$ and on it take the schematic inverse image of the coordinate boundary as contact subscheme. The generic support is exactly $\Delta$, all that Theorem A requires. In particular a finite-place contact upstairs implies a contact downstairs, and reduction of a primitive integer projective tuple $z$ meets the coordinate boundary only if that prime divides $\prod_i z_i$. Take $S=\{\infty\}$, degree bound $r=1$, and $\epsilon=1/(2j)$ in Theorem A. A rational point in the isomorphism locus of $\pi$ has rational lift and discriminant zero. For lifts off the exceptional set and $(s_0=0)$, the theorem and (2) give
$$
 h([z])\le 2j\log\operatorname{rad}\!\left(\prod_i|z_i|\right)+2jC+2C_* .
$$
The images of both upstairs excluded sets and the isomorphism-locus complement downstairs lie in a computable proper closed subset of $Y$. Properness of $\pi$ gives closed images and their smaller dimension follows from birationality and dimension monotonicity. Recurse on its irreducible components that meet $U_s$; components contained in deleted hyperplanes are irrelevant. At each finite branch take an integer maximum of the constants, and start at $Y=X_s$. This yields the algorithm for $C_s$, without needing a prescribed exceptional set, any restriction on prime support, or a bound on running time.

## 3. Shorey's original nondegenerate estimate

Take $C=\max_{2\le s\le L+1} C_s$. For a solution without a proper zero subsum, $x\ne0$ since $n_1>0$. Clear denominators with their least common multiple $D>0$. Let $g$ be the positive gcd of the $L+1$ resulting terms. It divides $D b_L$, so $g\le DH$. The absolute value of the $y$-coordinate of the primitive sum is at least $|y|^m/H$. The primes in the coefficients and $D$ are all $\le H$, so the radical is $\le R_H|xy|$, where $R_H=\prod_{p\le H}p$. Thus
$$
 m\log|y|\le C(\log|x|+\log|y|)+C_0,\qquad
 C_0:=H+C(1+H^2), \tag{3}
$$
where $\log H\le H$ and $\log R_H\le H^2$. Set $X_0=2H^2$.

If $1\le |x|\le X_0$, (3) and $\log 2>1/2$ give $m\le C+2(CX_0+C_0)$. If $|x|\ge X_0+1$, distinct monomial degrees and the limiting geometric series give
$$
 \sum_{i>1}|b_i|\,|x|^{n_i}
 \le \frac{H}{|x|-1}|x|^{n_1}
 \le \frac{1}{2H}|x|^{n_1},\qquad
 |f(x)|\ge \frac{1}{2H}|x|^{n_1}.
$$
For $n_1\ge2C$, it follows that $2C\log|x|\le m\log|y|+\log(2H)$. Insert this in (3) to obtain $m\le 2C+4(C_0+H)$. The remaining polynomials have degree $<2C$ and form a finite effectively enumerable set: every coefficient belongs to the finite height-$H$ list, and $\deg f-\deg\gcd(f,f')\ge2$ tests the two roots condition. For each, use the exact rational-polynomial theorem of [Schinzel–Tijdeman (1976), p.199](https://doi.org/10.4064/aa-31-2-199-204), bounding $m$ effectively for two *distinct*, not necessarily simple, roots. The largest of these bounds and the previous two (take zero for an empty list) gives a computable $M_{\rm nd}$. This is Shorey's Corollary 3.1 with every constant effective and the small-$x$ branch made explicit.

## 4. From a proper zero subsum to all high exponent templates

Take $m>M_{\rm nd}$. There is a nonempty vanishing sum made only of polynomial terms: use the given proper zero subsum or its complementary zero sum, whichever omits $y^m$. The same geometric series applied to any subset of distinct degrees rules this out at $|x|\ge X_0+1$. For $|x|\le1$, $|y|^m\le LH$, hence $m\le2LH$. Thus after including this threshold we have $2\le|x|\le X_0$.

Let $\mathcal S=\{p:p\le X_0\}$ and $K_0=C(1+X_0^2)$. Clear denominators as above, and partition all summands into minimal vanishing blocks, iteratively taking a nonempty zero sum of minimum cardinality among the remaining indices. All individual summands are nonzero, so each block has at least two, and the block containing $D y^m$ also contains a polynomial term. For that block, its positive gcd $g_0$ and the coefficient denominator $D$ are supported on $\mathcal S$. Put $q=\prod_{p\mid y,\ p\notin\mathcal S}p$. Its primitive $y$-coordinate is divisible by $q^m$, whereas the primitive block radical divides $q\prod_{p\in\mathcal S}p$. By (1),
$$
 (m-C)\log q\le K_0.
$$
As soon as $m>C+2K_0$, this implies $q=1$. All primitive blocks now have logarithmic height $\le K_0$.

Within a block take the minimum $e$ and maximum $e+r$ of the polynomial-term exponents in that block. Its gcd is at most $DH|x|^e$ (use the minimum exponent term); the maximum exponent term has absolute value $\ge (D/H)|x|^{e+r}$. Hence the height of its primitive tuple is $\ge r\log|x|-2\log H$. It follows that we may take
$$
\Delta=2K_0+4H.
$$
In each block factor out the smallest power $T^e$ of its polynomial terms; call the resulting polynomial $G_j$, with $j=0$ for the block containing $D y^m$. The supports partition the original support; $G_j(x)=0$ for $j>0$ and $y^m=x^{e_0}G_0(x)$. There is at least one $j>0$: if the entire signed sum were minimal it would contradict $m>M_{\rm nd}$; our procedure begins with a proper block whenever there is one. The original constant term has exponent $0$, so at least one shift is $0$.

For $p\in\mathcal S$ set $a_p=v_p(|x|)$, $b_p=v_p(|G_0(x)|)$ and $c_p=v_p(|y|)$. All supports are in $\mathcal S$, including that of the nonzero rational $G_0(x)$ as follows from the equation. The equation of vectors $m c=e_0 a+b$ implies
$$
 m\mid(a_pb_q-a_qb_p)\qquad(p,q\in\mathcal S). \tag{4}
$$
For explicit safe integer cutoffs, the reduced denominator of $G_0(x)$ is $\le H^L$, and its reduced numerator has absolute value $\le LH^{L+1}X_0^\Delta$. Consequently
$$
 |b_p|\le V:=2(L+(L+1)H+\Delta X_0),\quad
 |a_p|\le 2X_0,\quad
 |a_p b_q-a_q b_p|\le4X_0V .
$$
If $m>4X_0V$, every determinant in (4) vanishes. Set $d=\gcd_{p\in\mathcal S}a_p>0$. The nonnegative vector $a'=a/d$ is primitive over $\mathbb Z$, so $b\in\mathbb Q a'$ implies $b=t a'$ with $t\in\mathbb Z$ by Bézout. The same holds for $c=w a'$ with $w\ge1$ (as $|y|>1$ and $c$ is nonnegative). Put $B=\prod p^{a'_p}$. This gives the exact magnitudes and $de_0+t=m w$. In particular $|t|\le V$, so $e_0=0$ contradicts $m>4X_0V$. Checking signs gives the displayed condition on $\tau^m$. Conversely the shifted blocks evaluate exactly to the claimed $m$th power, and their other constraints are separately decidable. One possible cutoff in Theorem 1 is therefore
$$
M(L,H) = \max\{2,\, M_{\rm nd},\,2LH,\, C+2K_0,\,4X_0V\}.
$$
The finite list is obtained by enumerating signed $x$ in the interval and polynomials $G_j$ from the degree/height box, and retaining the exact rational evaluations in the statement. Rational factorization (or trial division for integers), integer gcd, and exact polynomial arithmetic suffice once $C_s$ and the Schinzel–Tijdeman bounds are known. This is a terminating description rather than a claim to optimize or to have numerically computed the thresholds.

A simple test case, also already used by Shorey to justify the exception, is $f(T)=T^m+T-3$, $x=3$, $y=3$. The block $T-3$ has shift $0$ and vanishes; the block $1$ has shift $m$ and $B=3,d=w=1,t=0$. The classification permits rational negative powers $t<0$ (for example a surviving coefficient $1/2$ at $x=2$); signs and the case of repeated nonzero roots are not dropped.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the finite-template argument, checked the reduction, and drafted the text.

## AI Reviewers

A separate OpenAI Dot review independently checked the effective deduction, the finite-template argument, and the boundary and sign conditions. No human referee report or formal verification is claimed.

## Related Work and precise scope

- T. N. Shorey, *Some conjectures in the theory of exponential diophantine equations*, Publ. Math. Debrecen 56 (2000), 631–641, [DOI 10.5486/PMD.2000.2217](https://doi.org/10.5486/PMD.2000.2217), formulated Conj.1.1 on p.632 and proved its conditional implication in Cor.3.1, [pp.635–636](https://publi.math.unideb.hu/paper/609/download/10_5486_PMD_2000_2217.pdf#page=5). Section 2 observes that a proper zero subsum forces bounded $|x|$ for nonzero constant term. Our classification resolves the exceptional branch structurally; it is not an independent discovery of the original implication.
- H. Darmon and A. Granville, *On the equations $z^m=F(x,y)$ and $Ax^p+By^q=Cz^r$*, Bull. London Math. Soc. 27 (1995), 513–543, [DOI 10.1112/blms/27.6.513](https://doi.org/10.1112/blms/27.6.513), [§5.2, p.533](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf#page=21), state the weak generalized $abc$ formulation used by Shorey. No claimed optimal exponent in this many-term inequality, and no inference from the ordinary three-term theorem alone.
- D. Ganz, *Stable maps of every degree and entire curves on a smooth hypersurface*, [Hexagon 2612.01836v1](https://hexagonmath.org/2612.01836v1), December 14, 2026, Lemma 13.4 and Proposition 13.5, gives the same geometry and qualitative radical argument under Hypothesis 13.3. We specialize and make the recursion effective using [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, December 11, 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Neither source states the finite-template assertion. This paper is a deduction from that specified preprint theorem, not a new verification or formalization of its proof.
- A. Schinzel and R. Tijdeman, *On the equation $y^m=P(x)$*, Acta Arith. 31 (1976), 199–204, [DOI 10.4064/aa-31-2-199-204](https://doi.org/10.4064/aa-31-2-199-204), handle each fixed polynomial. Hajdu–Varga, *Diophantine equations for polynomials with restricted coefficients, I (power values)*, Bull. Aust. Math. Soc. 106 (2022), 254–263, [DOI 10.1017/S0004972722000132](https://doi.org/10.1017/S0004972722000132), Theorems 2.1–2.2, work with fixed prime support in the coefficients and estimates depending on degree (with additional dense hypotheses); not uniform in unbounded degree at fixed term count. Santicola's [2023 reverse-engineering result](https://doi.org/10.5802/jtnb.1268) designs a polynomial realizing specified perfect power values rather than bounding exponents in the present family.
- Recent near results: Yann Bugeaud, [*On the difference between perfect powers and integral S-units*](https://doi.org/10.2140/om.2027.4.85), published online manuscript / Orbita Math. issue dated 2027, gives effective separation of powers with varying exponent and base coprime to a prescribed prime support from $S$-units. Recent [Alderliefste’s fixed-prime-support preprint](https://hexagonmath.org/2612.00881v1), later withdrawn by the submitter, records effective nondegenerate unit-equation algorithms and fixed-prime-support three-term applications; the set of primes dividing $xy$ in (3) is not assumed fixed. Samuel Korsky’s recent [sparse polynomial power work (Hexagon 2612.01645v1)](https://hexagonmath.org/2612.01645v1) concerns coefficient sparsity of polynomial powers as identities, not power values at integers. No resolution of Shorey 1.1 was located under the exact wording/title in current arXiv, Hexagon, the Turchet December-consequences catalogue, or canonical MathNotSlop; limit claim to checked sources, not priority.

No claim is made about the complete low-exponent solution set, unrestricted perfect powers of sparse values when $f(0)=0$, other Shorey conjectures, or any numerical quality of the computable cutoff.
