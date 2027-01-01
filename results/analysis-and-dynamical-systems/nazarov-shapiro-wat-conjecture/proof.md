# A direct proof of the Nazarov–Shapiro conjecture on weak asymptotic Toeplitzness (2005)

Note 440

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

We give a direct proof of the absolute continuity of a fixed-point Herglotz measure associated with a holomorphic self-map of the disk that does not fix the origin. This yields an alternative proof of the Nazarov–Shapiro conjecture (2005), previously resolved in a December 2026 manuscript curated by Paata Ivanisvili. The argument transports any singular mass to a positive-length set of boundary points with angular derivative one, contradicting angular uniqueness.

Let $\mathbb D$ be the open unit disk and $m$ normalized arc length on $\mathbb T=\partial\mathbb D$. We also write $m(dt)=dt/(2\pi)$ on one full angular turn. On the Hardy space $H^2(\mathbb D)$, let $Sf(z)=zf(z)$ and $C_\varphi f=f\circ\varphi$, where $\varphi:\mathbb D\to\mathbb D$ is holomorphic. Littlewood's subordination principle ensures that $C_\varphi$ is bounded [5, Introduction]. An operator $T$ on $H^2$ is weakly asymptotically Toeplitz (WAT) if $S^{*n}TS^n$ converges in the weak operator topology. Nazarov and Shapiro posed the following conjecture in their 2005 preprint, published in 2007:

> If $\varphi$ is neither a rotation nor the identity map, then $C_\varphi$ is weakly asymptotically Toeplitz with asymptotic symbol $\equiv0$.
>
> [Nazarov and Shapiro (2005), p. 8](https://joelshapiro.org/Pubvit/Downloads/Toeplitzness/toeplitzness.pdf#page=8)

Their Proposition 2.1 covers symbols fixing the origin, and Theorem 2.2 proves convergence of arithmetic means. More precisely, they express matrix entries using a weighted image measure on the contact set, prove it atomless, and explicitly propose proving its absolute continuity [8, preprint pp. 9--10, Eq. (13) and the following discussion]. Proposition 2.3 treats the open-arc regime (using analytic reflection); Corollary 2.4 covers inner symbols with a null singular set. Shayya [11], Čučković and Le [13, arXiv p. 3], and Abi-Khuzam [1, p. 1754, Eq. (1)] studied the conjecture and related mean estimates. Those estimates alone do not yield ordinary WAT convergence.

The full conjecture was resolved in the earlier manuscript [curated by Paata Ivanisvili](https://github.com/paatai/nazarov-problems/blob/eff047bec2605bbbd9c85c1452fc3e662382a3ea/paper/wat-conjecture/main.pdf) [9, Theorem A, p. 2]; the theorem therein also gives absolute continuity of the contact-set image for every nonrotation. We instead study the positive measure for the main diagonal and prove its absolute continuity directly.

**Theorem 1.** If $\varphi:\mathbb D\to\mathbb D$ is holomorphic and not of the form $\varphi(z)=\omega z$, $|\omega|=1$, then 

$$
S^{*n}C_\varphi S^n\longrightarrow 0
 \quad\text{in the weak operator topology.}
$$

 If $\varphi(0)\ne0$, the pushforward of $m$ restricted to $E=\{\zeta\in\mathbb T:|\varphi^*(\zeta)|=1\}$ under $\zeta\mapsto\varphi^*(\zeta)/\zeta$ is absolutely continuous with respect to $m$. Here $\varphi^*$ is the almost-everywhere radial boundary value.

*Proof.* By Proposition 2.1 of Nazarov–Shapiro [8], it suffices to handle $c=\varphi(0)\ne0$. Denote $d_n=[z^n]\varphi(z)^n$. The fixed-point representation of Abi-Khuzam–Shayya (2009), recorded in Abi-Khuzam [1, §3, p. 1759], gives a holomorphic map $a:\mathbb D\to\mathbb D$ such that $a(w)$ is the unique fixed point of $z\mapsto w\varphi(z)$ in the disk, 

$$
a(0)=0,\qquad a'(0)=c,\qquad
 \sum_{n\ge0}d_nw^n=\frac{wa'(w)}{a(w)}\quad(0<|w|<1).
$$

 The right-hand side is well-defined because $a(w)=w\varphi(a(w))$ and $c\ne0$ imply $a(w)\ne0$ when $w\ne0$. The identity can also be obtained by integrating the geometric series on a circle of radius $\rho>|w|$: Rouché gives exactly one simple zero of $z-w\varphi(z)$. This also proves uniqueness and, by the holomorphic implicit function theorem, analytic dependence on $w$. Hence the normalized contour integral of $1/(z-w\varphi(z))$ equals $1/(1-w\varphi'(a(w)))$. Differentiating the fixed-point equation gives the same expression for $wa'(w)/a(w)$.

Write this logarithmic derivative as $F(w)$. For $0<|w|<1$, Schwarz–Pick [6, §3.5, p. 90] and the fixed-point equation show 

$$
|a(w)|=|w||\varphi(a(w))|<|w|,\qquad
 |w\varphi'(a(w))|\le |w|
 \frac{1-|\varphi(a(w))|^2}{1-|a(w)|^2}\le |w|<1.
$$

 Thus 

$$
F(w)=\frac1{1-w\varphi'(a(w))},\qquad \Re F(w)>\frac12,
$$

 the latter since $|q|<1$ implies $2\Re(1/(1-q))>1$. Also $F(0)=1$ by continuation. Herglotz's representation applied to $2F-1$, together with its integrated logarithmic form, gives a probability measure $\mu$ on the circle such that 

$$
\begin{split}
 F(w)&=\sum_{n\ge0}w^n\int e^{-ins}\,d\mu(s),\\
 2\Re F(w)-1&=\int \frac{1-|w|^2}{|1-we^{-is}|^2}\,d\mu(s),\\
 a(w)&=c w\exp\left(-\int \log(1-we^{-is})\,d\mu(s)\right).
 \end{split}
$$

 The integration is in angular coordinates $s\in I=[0,2\pi]$ (choose just one representative at the endpoints), using the branch of the logarithm with value zero at $w=0$. These identities are the classical order-$1/2$ starlike representation; see Aharonov–Friedland [2, §2, (2.2), (2.6), (2.7)]. The first series follows by expanding the Herglotz kernel, uniformly for each fixed $|w|<1$. Uniqueness of power series [3, Theorem 13.2, p. 35] gives $d_n=\int e^{-ins}d\mu(s)$.

*Phase and transport.* The measure $\mu$ has no atoms. Indeed, if an atom of mass $b>0$ lies at $s_0$, then at $w=re^{is_0}$ the logarithmic formula yields 

$$
\log|a(w)|\ge\log|c|+\log r-b\log(1-r)-(1-b)\log 2.
$$

 Here the kernel satisfies $|1-we^{-is}|\le2$ for every $s$. The right side tends to $+\infty$, contradicting $|a(w)|<1$.

The absence of atoms permits an explicit boundary argument for $a$. Choose one real argument of $c$, and define 

$$
\theta_r(t)=\arg c+t-\int\arg(1-re^{i(t-s)})\,d\mu(s)
 \quad (0<r<1,\ 0\le t\le2\pi).
$$

 The polar form of the logarithmic representation shows $a(re^{it})=|a(re^{it})|e^{i\theta_r(t)}$. For $0<s<2\pi$, $s\ne t$, the angular factor has the limit 

$$
\arg(1-e^{i(t-s)})
 =\frac{t-s}{2}+\frac\pi2-\pi\mathbf1_{\{s\le t\}}.
$$

 This follows from $1-e^{ix}=-2i e^{ix/2}\sin(x/2)$, treating the sign of $x\in(-2\pi,2\pi)\setminus\{0\}$. All the arguments for $r<1$ lie between $-\pi/2$ and $\pi/2$. Dominated convergence therefore gives the continuous real lift 

$$
\theta(t)=\arg c+\frac t2+\frac12\int s\,d\mu(s)-\frac\pi2
               +\pi\mu([0,t]).
$$

 In particular, for $0\le u\le v\le2\pi$, 

$$
\theta(v)-\theta(u)=\tfrac12(v-u)+\pi\mu((u,v]).
 \tag{1}
$$

 Continuity follows from atomlessness and strict monotonicity from the first term. The increment over the whole interval is $2\pi$.

We will need the following consequence: if $K\subset[0,2\pi]$ is compact with $\mu(K)>0$, then the Lebesgue measure of $\theta(K)$ is positive. To see it directly, put $I=[0,2\pi]$, $J=[\theta(0),\theta(2\pi)]$, and let $\lambda$ be Lebesgue measure. Formula (1) and atomlessness show on the initial intervals of $I$ that 

$$
\theta_*\bigl(\lambda|_I+2\pi\mu|_I\bigr)=2\lambda|_J .
$$

 Indeed, for $t=\theta(v)$ the inverse image of $(-\infty,t]$ in $I$ is $[0,v]$; both sides assign it the mass $2(\theta(v)-\theta(0))$. Below and above $J$ both sides have respectively zero and total mass. Finite measures are determined by these intervals. Since $\theta(K)$ is compact and its inverse image contains $K$, the identity gives positive length of $\theta(K)$.

*Excluding singular mass.* Suppose now that $\mu$ is not absolutely continuous. There is a Lebesgue-null Borel set $B\subset I$ of positive $\mu$-mass. The finite positive measure $\nu=\mu|_B$ is singular. The classical boundary divergence theorem for the Poisson integral of a singular measure (e.g. Pichler [10, Theorem 2.2.4, p. 17]) gives 

$$
\int \frac{1-r^2}{|1-re^{i(t-s)}|^2}\,d\nu(s)\longrightarrow+\infty
 \quad\text{for }\nu\text{-almost every }t.
$$

 Indeed, for almost every point of the singular measure the normalized mass ratio on shrinking centered arcs tends to infinity ([10, Theorem 2.1.11, p. 13]). If $I_h$ is the arc of normalized length $h=1-r$ centered at $e^{it}$, then $|e^{is}-r e^{it}|\le(\pi+1)h$ for $e^{is}\in I_h$, so the Poisson kernel is at least $1/((\pi+1)^2 h)$ there. Integrating over that arc proves the radial divergence. The nonnegative kernel and $\nu\le\mu$ imply the same radial divergence for $\mu$. For our argument it is enough to take $r_n=1-1/(n+2)\uparrow1$. Take a compact positive-$\nu$-mass subset $K$ of the full-$\nu$-measure divergence set in $I$ (using a measurable null superset of any exceptional set and inner regularity). It follows that $\mu(K)>0$ and $\Re F(r_ne^{it})\to+\infty$ for each $t\in K$.

Fix $t\in K$, put $\psi=e^{it}\varphi$ and $x_n=a(r_ne^{it})$. Thus $x_n=r_n\psi(x_n)$ and $|x_n|<r_n$. If $\psi$ has an interior fixed point $p$, it cannot be zero since $\psi(0)\ne0$, and $\psi'(p)\ne1$ by Schwarz's lemma with its equality case, after conjugating to the origin [6, §3.5]. The holomorphic map $z\mapsto z/\psi(z)$ has nonzero derivative $(1-\psi'(p))/p$ at $p$. Consequently it maps a neighborhood of $p$ onto a neighborhood of $1$, and local inversion gives fixed points $y_n=r_n\psi(y_n)$ tending to $p$. Uniqueness of the interior fixed point for $r_ne^{it}\varphi$ identifies these with $x_n$. Then $F(r_ne^{it})=(1-r_n\psi'(x_n))^{-1}$ has a finite limit, a contradiction.

Otherwise, the Denjoy–Wolff and Julia–Carathéodory theorems (see Bourdon–Shapiro [5, Introduction (b), §1, pp. 16--18]) give a boundary point $\eta$, $|\eta|=1$, at which $\psi$ has angular limit $\eta$ and $\psi'$ has angular limit $\kappa\in(0,1]$. The Julia inequality, after rotation by $\bar\eta$ and substitution of the fixed-point equation, is 

$$
|r_n-y_n|^2(1-|y_n|^2)
 \le\kappa |1-y_n|^2(r_n^2-|y_n|^2),\qquad y_n=\bar\eta x_n.
 \tag{2}
$$

 Since any interior cluster point of $(x_n)$ would be an interior fixed point, compactness of the closed disk gives $|x_n|\to1$. Dropping $\kappa\le1$ on the right of (2) and expanding gives 

$$
\Re y_n\ge\frac{|y_n|^2(1+r_n)}{r_n+|y_n|^2}\longrightarrow1.
$$

 As $|y_n|<1$, this proves $x_n\to\eta$. The polar representation and boundary limit of $\theta_r$ identify $\eta=e^{i\theta(t)}$.

If $\kappa<1$, (2) implies $|r_n-y_n|\le\sqrt\kappa\,|1-y_n|$; the triangle inequality gives 

$$
|1-y_n|\le \frac{1-r_n}{1-\sqrt\kappa}
          \le \frac{1-|y_n|}{1-\sqrt\kappa}.
$$

 Thus the sequence approaches $\eta$ inside a fixed nontangential cone, and $\psi'(x_n)\to\kappa<1$. Again $F(r_ne^{it})$ has a finite limit. We conclude that $\kappa=1$.

Returning to the original coordinates, at every point $e^{i\theta(t)}$, $t\in K$, we have the angular limits $e^{it}\varphi=\eta$ and $e^{it}\varphi'=1$. Therefore the holomorphic function 

$$
f(z)=z\varphi'(z)-\varphi(z)
$$

 has angular limit zero at all points of $e^{i\theta(K)}$. By (1) and the measure identity proved above, this boundary set has positive arc length (the two endpoints of a full turn are immaterial). The Lusin–Privalov angular uniqueness theorem [7, Chap. II, §14, pp. 159--162] now forces $f\equiv0$. It is important here to use angular, not merely radial, uniqueness for an arbitrary analytic function. This contradicts $f(0)=-c\ne0$, and proves $\mu\ll m$ (viewed in angular coordinates).

*The contact-set measure and the weak operator limit.* It remains to pass from the diagonal measure to all diagonals of the operator. By Fatou's theorem [4, Chap. 3, PDF p. 50], choose a measurable representative $h(t)=\varphi^*(e^{it})$, bounded everywhere by $1$ in modulus after an arbitrary modification on a null set. Let $v(t)=h(t)e^{-it}$, so $|v|\le1$, and put $E=\{t:|v(t)|=1\}$. Cauchy's coefficient identity [8, Eq. (9), preprint p. 8], followed by radial dominated convergence, gives 

$$
d_n=\int v(t)^n\,dm(t).
$$

 Use the canonical angle $\beta(t)\in[0,2\pi)$ of the conjugate of $v(t)$ on $E$, meaning $e^{-i\beta(t)}=v(t)$ there. Let $\tau=\beta_*(m|_E)$.

For $t\notin E$ the modulus of $v(t)$ is less than one. The harmonic probability based at $\overline{v(t)}$ has density 

$$
P_{\overline{v(t)}}(s)=\frac{1-|v(t)|^2}{|1-v(t)e^{is}|^2}
$$

 relative to $m(ds)$. Its moment against $e^{-ins}$ is $v(t)^n$, including total mass one at $n=0$, by the Poisson reproduction formula for harmonic monomials [14, §1]. Integrating these densities over $m|_{E^c}$ defines a finite positive measure $\xi\ll m$: nonnegativity, normalization and Tonelli justify this construction, and Fubini gives its $n$-th moment as $\int_{E^c}v(t)^n\,dm(t)$. The moment of $\tau$ is $\int_E v(t)^n\,dm(t)$. Consequently $\tau+\xi$ and $\mu$ have identical nonnegative Fourier moments; their negative moments agree by conjugation because the measures are positive. Fourier uniqueness on the circle, by uniform trigonometric approximation of continuous functions [12, Corollary 1.28 and Remark 1.31], shows $\mu=\tau+\xi$. The half-open coordinate interval prevents counting a point at both $0$ and $2\pi$; $\mu$ has no atom at either endpoint and $m$ has none. Hence $\tau\le\mu\ll m$. Pushing this relation forward by $s\mapsto e^{-is}$ proves the stated absolute continuity of the pushforward under $v$. The two choices of orientation of normalized arc length give the same measure, as seen by the reflection $s\mapsto2\pi-s$.

Finally fix $j,k\ge0$. The boundary coefficient formula gives 

$$
[z^{n+k}]\varphi(z)^{n+j}
   =\int v(t)^n h(t)^j e^{-ikt}\,dm(t).
$$

 On $E^c$ the integral tends to zero by dominated convergence. On $E$, split the bounded complex weight $h^j e^{-ikt}$ using the positive and negative parts of its real and imaginary parts (four nonnegative real weights). For each such weight $u\in[0,1]$, the pushforward of $u\,m|_E$ under $\beta$ is dominated by $\tau\ll m$, so its Fourier coefficients tend to zero by the Riemann–Lebesgue lemma [12, Theorem 2.13, p. 54]. Linearity gives decay of the complex weighted integral. Thus every fixed $j,k$ gives a coefficient tending to zero.

Under the Taylor-coefficient realization $H^2\simeq\ell^2(\mathbb N;\mathbb C)$, the matrix entries of $S^{*n}C_\varphi S^n$ between the basis monomials are exactly these coefficients (or their conjugates under the opposite inner-product convention). Littlewood's subordination principle [5, Introduction] gives a bounded $C_\varphi$, and $S$ is an isometry, so the sequence has a uniform operator-norm bound $\|C_\varphi\|$. Convergence of all matrix entries implies convergence on finite linear combinations of monomials, and density with the uniform bound extends it to all pairs of elements of $H^2$. This proves the claimed weak limit. ◻

## Related work and scope

The December 8, 2026 version of the manuscript curated by Ivanisvili [9, Theorems 4.5, 5.4 and A] establishes absolute continuity for all nonrotations by splitting the boundary according to the Julia quotient. On the locus of finite angular derivatives it uses relative differentiability on Lusin–Egorov compact sets and angular uniqueness; on the locus where the quotient is larger than one it uses a local Löwner lemma. Its Proposition 8.1 also gives the Clark-measure mixture and its equivalence with the contact-set absolute continuity. Indeed, the measure $\mu$ used here, interpreted on the circle, is precisely their Clark measure of $w\varphi'(a(w))$ at $1$. Their argument deduces its absolute continuity from Theorem A; the proof above instead excludes singular mass in that measure by the phase transport (1) before addressing the contact-set image.

The [December 23 revision (§8)](https://github.com/paatai/nazarov-problems/blob/2a26eb29d8eb980a2ba3b270095bf02a676d09ed/paper/wat-conjecture/main.tex) cites the first version of this note for that direct argument, explicitly noting that they did not check it. Therefore this note is an alternative proof, not the first solution of the conjecture or the contact-set absolute-continuity result. Here the latter is proved in the case $\varphi(0)\ne0$; no claim about strong or uniform convergence, higher-dimensional versions, or general decay rates is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8d7f60d32fa031c8a5355f93cd8c6ca4c9c5580a/results/analysis-and-dynamical-systems/nazarov-shapiro-wat-conjecture/lean) uses actual holomorphic disk maps, Taylor coefficients, positive measures in angular coordinates, radial boundary values and the square-summable Taylor-coefficient realization of $H^2$. It proves absolute continuity of the fixed-point Herglotz measure and of the contact-set image when $\varphi(0)\ne0$, convergence of every fixed diagonal, and weak operator convergence for every nonrotation. The complete proof has fourteen explicit established mathematical inputs; the original disk-map/nonrotation assumptions are separate. The inputs are:

1.  The holomorphic fixed-point and diagonal generating-function formula (Abi-Khuzam–Shayya, recorded in [1, §3, p. 1759]);

2.  the Schwarz–Pick derivative bound [6, §3.5];

3.  the order-$1/2$ starlike integral representation, including its Herglotz series and Poisson forms [2, §2, (2.2), (2.6), (2.7)];

4.  uniqueness of convergent power series on a disk [3, Theorem 13.2];

5.  the boundary Denjoy–Wolff theorem, Julia inequality and Julia–Carathéodory limits of the map and its derivative [5, Introduction (b), §1];

6.  at an interior fixed point of a nonidentity disk map the derivative is not $1$, by the Schwarz equality case after conjugation [6, §3.5];

7.  radial Poisson divergence at almost every point of a finite positive singular measure [10, Theorems 2.1.11, 2.2.4];

8.  the Lusin–Privalov angular uniqueness theorem for arbitrary holomorphic functions [7, Chap. II, §14];

9.  Fatou's radial boundary theorem and the Cauchy coefficient formula for the bounded powers of a disk map [4, Chap. 3] and [8, Eq. (9)];

10. the Poisson normalization and moment formula for harmonic monomials [14, §1];

11. Fourier uniqueness for finite positive measures on a half-open angular turn, by trigonometric approximation [12, Corollary 1.28];

12. Riemann–Lebesgue for absolutely continuous finite positive measures [12, Theorem 2.13];

13. the known origin-fixed case [8, Proposition 2.1]; and

14. the Hardy coefficient realization of the composition operator and unilateral shift, using Littlewood subordination [5, Introduction, §1] and [8, Eq. (9)].

The formal argument proves the intervening phase-limit and measure-transport identities, exclusion of singular mass, mixture, bounded complex weight decomposition, and the dense-span matrix argument, rather than assuming any of those conclusions. Thus verification is conditional only on the stated classical input theorems, not a fully internal proof of them. All 27 modules were independently replayed successfully; the 16 reported axiom checks in the author replay use only standard Lean axioms.

Related Lean results already establish the [Schwarz–Pick derivative bound](https://github.com/TauCetiProject/TauCeti/blob/6b75f1d1c6cf06a1031b635569ca5e8b5d8cc850/TauCeti/Analysis/Complex/Conformal/SchwarzPick/Derivative.lean#L42) and [positive-real Herglotz representation](https://github.com/TauCetiProject/TauCeti/blob/06a76d65603b0f1d9ffd184152dfa68feaa4d8c8/TauCeti/Analysis/Complex/Herglotz/Basic.lean#L279) (Tau Ceti), the [Denjoy–Wolff theorem](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Complex/AngularDerivative.lean#L1344) and [Julia–Carathéodory limits](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Complex/AngularDerivative.lean#L738) (PaperLib), and [Fatou radial limits](https://github.com/Deicyde/atlas-lean/blob/fdc9d00507ed7ace77f01f350ef1a4dc10fa8a90/MathlibExt/Analysis/Complex/FatouRadial.lean#L1028) (atlas-lean). Mathlib also has [Schwarz equality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Schwarz.lean#L289), [one-dimensional power-series uniqueness](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Uniqueness.lean#L113), [disk Poisson formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Harmonic/Poisson.lean#L91), [trigonometric density](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L245) and [Riemann–Lebesgue for integrable functions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/RiemannLebesgueLemma.lean#L208). These cover classical ingredients, not the complete direct argument here; the corresponding explicit input propositions are not discharged by importing these earlier results.

## AI Usage

OpenAI Dot developed the direct Herglotz-measure proof, revised the phase transport and mixture steps, and developed the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, and independently replayed the modules. This is not human peer review.

## Revision history

The earlier proof's phase-measure approximation is replaced by the explicit phase limit and transport identity, and the mixture and weak-operator reduction are made fully explicit. The mathematical conclusions remain unchanged. The earlier WAT solution and its relation to the direct proof are now credited, and the fourteen external inputs in the matched formalization are identified. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d692182e271a978579c272686bd2a015f2ec64f0/results/analysis-and-dynamical-systems/nazarov-shapiro-wat-conjecture/note.pdf).

## References

[1] Faruk F. Abi-Khuzam. Decay estimates for the arithmetic means of coefficients connected with composition operators. *Analysis and Mathematical Physics*, 9:1753–1760, 2019.  
[doi:10.1007/s13324-018-0272-2](https://doi.org/10.1007/s13324-018-0272-2)

[2] Dov Aharonov and Shmuel Friedland. On functions of bounded boundary rotation. *Annales Academiae Scientiarum Fennicae, Series A I, Mathematica*, (585):1–18, 1974.  
[doi:10.5186/aasfm.1975.585](https://doi.org/10.5186/aasfm.1975.585)

[3] David Altizio. [Math 542 Complex Variables I](https://davidaltizio.web.illinois.edu/math542-notes.pdf). Lecture notes, University of Illinois, 2020.

[4] Christopher Bishop. [Complex Analysis I](https://www.math.stonybrook.edu/~bishop/classes/math536.S24/Notes/chap3.pdf). MAT 536 lecture notes, Chapter 3, Stony Brook University, 2024.

[5] Paul S. Bourdon and Joel H. Shapiro. Cyclic phenomena for composition operators. *Memoirs of the American Mathematical Society*, 125(596):1–105, 1997.  
[doi:10.1090/memo/0596](https://doi.org/10.1090/memo/0596)

[6] Jiří Lebl. [Guide to Cultivating Complex Analysis: Working the Complex Field](https://math.okstate.edu/people/lebl/osu5283-s20/ca.pdf?r=1). Version 1.1, 2020.

[7] N. Lusin and J. Priwaloff. Sur l'unicité et la multiplicité des fonctions analytiques. *Annales scientifiques de l'École Normale Supérieure*, 42:143–191, 1925.  
[doi:10.24033/asens.763](https://doi.org/10.24033/asens.763)

[8] Fedor Nazarov and Joel H. Shapiro. On the Toeplitzness of composition operators. *Complex Variables and Elliptic Equations*, 52(2–3):193–210, 2007.  
[doi:10.1080/17476930601065342](https://doi.org/10.1080/17476930601065342)

[9] Paata Ivanisvili (curator). [The WAT conjecture for composition operators](https://github.com/paatai/nazarov-problems/blob/eff047bec2605bbbd9c85c1452fc3e662382a3ea/paper/wat-conjecture/main.pdf). Preprint, 2026.

[10] Monika Pichler. [Boundary behavior of singular integrals](https://repositum.tuwien.at/handle/20.500.12708/9506). Diploma thesis, Technische Universität Wien, 2013.

[11] Bassam Shayya. The WAT conjecture on the torus. *Proceedings of the American Mathematical Society*, 139(10):3633–3643, 2011.  
[doi:10.1090/S0002-9939-2011-10867-0](https://doi.org/10.1090/S0002-9939-2011-10867-0)

[12] Rajesh K. Srivastava. [Fourier Analysis: Fourier Series, Fourier Transform, and Distributions](https://fac.iitg.ac.in/rksri/MA746%20Fourier%20Analysis%20Lecture%20notes%202025.pdf). MA746 lecture notes, Indian Institute of Technology Guwahati, 2026.

[13] Željko Čučković and Trieu Le. Toeplitzness of composition operators in several variables. *Complex Variables and Elliptic Equations*, 59(10):1351–1362, 2014.  
[doi:10.1080/17476933.2013.836189](https://doi.org/10.1080/17476933.2013.836189) · [arXiv:1308.2214v1](https://arxiv.org/abs/1308.2214v1)

[14] Avi Zeff. [Lecture 7: the Poisson integral formula](https://math.berkeley.edu/~avizeff/complex_analysis_S26/lecture_7.html). Math 185 lecture notes, University of California, Berkeley, 2026.
