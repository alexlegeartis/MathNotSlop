# The conic-and-two-secants case of Lang–Vojta (2005)

**Alexey Kravatskiy**

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Abstract.** Let \(D\) in \(\mathbb P^2\) be a smooth conic and two distinct secants in general position, all defined as a divisor over a number field \(k\). The canonical exceptional locus in the complement consists geometrically of exactly ten lines, with four additional conics precisely when the two secants determine a paired harmonic quadruple on the conic. Every component is rational with two punctures and supports infinitely many integral points over some ring of \(S\)-integers. From effective truncated Vojta one can compute a height bound for all integral points outside this specific locus and enumerate the finite remainder over any given field and \(S\). More generally, an effective truncated height inequality with an explicit positive slope holds on this canonical open set for algebraic points of any prescribed bounded degree. The qualitative non-density alone already follows directly from OpenAI's strong integral-points theorem.

## 1. Context and precise theorem

Beukers, *Ternary Form Equations* (J. Number Theory 54 (1995), 113–133, [author PDF, p.6](https://webspace.science.uu.nl/~beuke106/ternaryforms.pdf#page=6), [DOI](https://doi.org/10.1006/jnth.1995.1105)), presented this type of quartic as a difficulty for arithmetic. Corvaja–Zannier, *Some cases of Vojta's Conjecture on integral points over function fields*, [v1, submitted December 3, 2005](https://arxiv.org/abs/math/0512074v1), [§1, revised text](https://arxiv.org/pdf/math/0512074v3#page=1), J. Algebraic Geom. 17 (2008), 295–333, [DOI](https://doi.org/10.1090/S1056-3911-07-00489-4), isolate the number-field setting and call it “the first crucial open case.” The boundary has exactly five ordinary double points: each line meets the conic transversally at two points and their mutual intersection is off the conic. The original arithmetic question is whether the \(S\)-integral points in this complement can be Zariski dense. Qualitative non-density follows from the general theorem of OpenAI. We use the geometry classified by Caporaso and Turchet (2025) to compute an arithmetic cutoff and a finite list off the exceptional locus.

Write \(X=\mathbb P^2_k\), \(U=X\setminus D\), \(H=\mathcal O_X(1)\), and let \(h_H\) be its absolute standard projective height. Over the algebraic closure, choose coordinates \([X:Y:Z]\) in which
\[
 D=\{XZ(Y^2- A X^2-BXZ-CZ^2)=0\},\qquad AC(B^2-4AC)\ne0.
\]
Use \(u=X/Z\), \(v=Y/Z\), \(f(u)=Au^2+Bu+C\) on \(Z\ne0\). Denote by \(\Sigma_D\) the union in \(\mathbb P^2\) of the closures of the following curves:
\[
\begin{array}{c|c|c}
\text{affine equation}&\text{parameters}&\text{number}\\ \hline
u=\rho& f(\rho)=0&2\\
v=au+c& a^2=A,\quad 2ac=B&2\\
v=au+c& a^2=A,\quad c^2=C&4\\
v=au+c& c^2=C,\quad 2ac=B&2\\
v=a u^2+c \quad(B=0)& c^2=C,\quad 2ac=A &2\\
v=a/u+c u\quad (B=0)&c^2=A,\quad 2ac=C&2.
\end{array}
\]
The final row is interpreted by clearing \(u\). In the line rows, \(v^2-f(u)\), respectively, is a nonzero constant, a nonzero constant times \(u\), or a nonzero constant times \(u^2\); the discriminant condition makes these constants nonzero.

**Theorem.** (i) The displayed union is independent of the chosen coordinates and defined over \(k\). Its components are exactly the curves not contained in \(D\) whose normalizations fail to be of log general type relative to the inverse image of \(D\). Each component in \(U_{\bar k}\) is isomorphic to \(\mathbb G_m\). The number of components is ten or fourteen as above.

(ii) Put \(M=2^{15}\cdot35\) (use the bound in Corvaja–Zannier, Theorem 1.1). Fix the primitive homogeneous-equation contact test for \(D\) in a projective embedding, excluding a fixed finite set of base places including the archimedean ones. For every integer \(r\ge1\) and rational \(0<c<1/M\), there is a computable constant \(C_*(k,D,r,c)\), also depending on that fixed test, such that
\[
 c\,h_H(P)\le d(F)+N^{(1)}(D,P)+C_*,
 \qquad F=k(P),\quad [F:k]\le r,\quad P\notin D\cup\Sigma_D.
\]
Here \(d(F)=\log|\operatorname{Disc}F|/[F:\mathbb Q]\), and a finite place contributes once to \(N^{(1)}\) if the reduction meets \(D\), regardless of multiplicity, with normalized residue-field log weight.

(iii) In particular, over any specified finite extension \(K/k\) and finite \(S\) of places of \(K\), the \(S\)-integral points of a specified finite-type separated model of \(U\) outside \(\Sigma_D\) form a computable finite list. With a fixed spread-out model, the term depending on a varying \(S\) is at most \([K:\mathbb Q]^{-1}\sum_{w\in S_{\rm fin}}\log\#\kappa(w)\) plus a fixed, computable model constant. There is one finite extension \(K_0/k\) and one finite \(S_0\) over which every component of \(\Sigma_D\) contains infinitely many \(S_0\)-integral points. Thus no strictly smaller closed subset of \(U\) can be used uniformly across extensions and sets \(S\).

## 2. Classification

The two line forms can be used as \(X,Z\). Their intersection is \([0:1:0]\) and not in the conic, so its \(Y^2\) coefficient is nonzero. After scaling the equation and translating \(Y\) by a linear form in \(X,Z\), complete the square. The conic is then as above: \(A,C\ne0\) because both secants are transverse, and \(B^2-4AC\ne0\) because the conic is smooth. This is the coordinate reduction of Corvaja–Zannier, Lemma 3.3, retaining coefficients over the finite splitting field rather than scaling \(A,C\) to \(1\).

Any projective curve \(\Gamma\not\subset D\) meets \(D\) (it meets a line). If its normalization minus the reduced inverse image of \(D\) is not of log general type, its normalization therefore has genus zero and one or two removed points. If only one, its affine normalization is \(\mathbb A^1\), on which the units \(u\) and \(w=v^2-f(u)\) are constant; then \(v^2\) and \(v\) are constant, a contradiction. Thus it has two punctures. Choose \(\mathbb P^1_t\) with these at \(0,\infty\). On the punctured normalization
\[
 u=\alpha t^m,\quad w=\beta t^n,\quad v\in\bar k[t,t^{-1}],
 \quad \alpha,\beta\ne0,\quad m,n\in\mathbb Z.
\]
If \(m=0\), \(v\) cannot be constant, so \(n\ne0\), and we can invert \(t\) to make \(n>0\). If \(f(\alpha)\ne0\), the binomial \(v^2=f(\alpha)+\beta t^n\) has simple nonzero roots, impossible. Otherwise \(u=\alpha\) is one of the two vertical lines listed.

Now orient \(m>0\) by inverting \(t\), and write
\[
 v^2=A\alpha^2 t^{2m}+B\alpha t^m+C+\beta t^n. \tag{1}
\]
Swapping \(X,Z\) geometrically gives \((u,v,w)\mapsto(1/u,v/u,w/u^2)\), interchanges \(A,C\), and after replacing \(t\) by \(1/t\) replaces \(n\) by \(2m-n\), with \(m\) unchanged. It is enough to examine \(n\ge m\).

* If \(m<n<2m\), (1) is a polynomial of degree \(2m\) with constant term \(C\ne0\). Hence \(v\) is a polynomial of degree \(m\), and its expansion below degree \(m\) is constant because that of its square is. Its square can then involve only \(0,m,2m\), contradiction.
* If \(n=m\) or \(n=2m\), the right side is a polynomial of degree at most \(2m\) with constant term \(C\ne0\), and no term of degree between 0 and \(m\). Thus again \(v\) is a polynomial of degree at most \(m\) with no intermediate term, including the case that the leading coefficient vanishes at \(n=2m\). Comparing the three coefficients gives respectively the \(w\propto u\) or \(w\propto u^2\) row. Swapping gives the \(n=0\), \(w\) constant row, including possible vanishing of the original constant coefficient there.
* If \(n>2m\), the \(t\)-adic expansion of \(v\) through degree \(n-1\) is the square root with the chosen constant term of \(C+B\alpha t^m+A\alpha^2t^{2m}\) modulo \(t^n\). It has coefficients only in degrees divisible by \(m\). Since \(\deg v=n/2<n\), write \(v=V(t^m)\). Its square now has the form
\[
 V(s)^2=C+B\alpha s+A\alpha^2s^2+\beta s^{2d},\quad d=\deg V>1.
\]
At infinity \(V(s)-\sqrt{\beta}s^d=O(s^{2-d})\) with the appropriate sign. If \(d>2\), this polynomial tends to \(0\) and hence is identically zero, contradicting \(C\ne0\). Thus \(d=2\). The coefficient at \(s^3\) forces the linear coefficient of \(V\) to vanish. Consequently \(B=0\), and writing \(v=a u^2+c\) gives \(c^2=C,\ 2ac=A\). The swapped case \(n<0\) gives the final listed row.

Conversely, on every nonvertical curve in the table \(u\) is an isomorphism to \(\mathbb G_m\) after deleting \(D\): \(v\) is its given Laurent polynomial and \(w\) a nonzero monomial. On a vertical line we instead use \(v\), since \(w=v^2\) and \(u\ne0\). The conics are nonsingular: their equations are \(YZ=aX^2+cZ^2\) or \(XY=cX^2+aZ^2\), with \(a\ne0\), for which the gradient does not vanish at any projective point of the equation. No line rows coincide because \(A,C\ne0\), and a coincidence across two nonvertical line rows would imply \(4AC=B^2\). The two conics in each row are distinct by the sign of the nonzero \(c\); across rows they are distinct since one is a polynomial in \(u\) and the other has a pole at \(u=0\). This proves the claimed exact count and also descent, since the classification is intrinsically Galois invariant.

For the harmonic test choose square roots \(a_0=\sqrt A,c_0=\sqrt C\). The slope parameter on the conic of the lines \(Y-c_0Z=tX\) takes values \(B/(2c_0),\infty\) at the two points over \(X=0\), and \(a_0,-a_0\) over \(Z=0\). (The first slope is that of the tangent.) Thus the paired cross ratio, up to inversion, is \((a_0-B/(2c_0))/(-a_0-B/(2c_0))\), and is \(-1\) exactly for \(B=0\). Pairing matters; no claim is made for an arbitrary permutation of the four marks.

## 3. Effective descent

Use OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, dated December 11, 2026, [effective Theorem A, pinned lines 221–281](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L281). It accepts a projective smooth integral variety, reduced geometrically normal-crossing divisor, big line bundle, rational tolerance, explicitly presented heights and a fixed projective contact test, and computes a proper closed exceptional set and a constant for all points of residue degree \(\le r\). This is a proof via the released arithmetic input; this result is not newly Lean-formalized.

Since \(K_X+D\simeq H\), give it the same height presentation as \(H\), and use Theorem A with tolerance \(1-c>0\). This proves the desired inequality away from the closed computable set \(Z_0\). Decompose \(Z_0\) geometrically, omit components inside \(D\cup\Sigma_D\), and place all its isolated points, all curve singularities and all intersections of distinct geometric curve components in a computable finite set \(W\). For each remaining geometric curve \(\Gamma_i\), compute its field of definition \(k_i\supset k\), unique smooth projective normalization \(\nu_i:C_i\to\Gamma_i\), and \(D_i=(\nu_i^{-1} D)_{\rm red}\). Polynomial factorization and finite extensions, normalizations of curves, finite-field-of-definition descent, Riemann–Roch spaces and zero-dimensional schemes are effective over number fields. In particular a field \(k_i\) is obtained from the normalized coefficients of the irreducible homogeneous equation of the geometric plane curve. If \(P\notin W\) lies on \(\Gamma_i\), it lies on a unique such component; the Galois group fixing \(F=k(P)\) stabilizes \(\Gamma_i\), so \(k_i\subseteq F\). The smooth point \(P\) has a unique \(F\)-rational lift \(Q\); since \(\nu_i\) is defined over \(k_i\), \(k_i(Q)=F\). Thus no compositum or discriminant loss is needed, and \([F:k_i]\le r\).

The smooth normalized curve \(C_i\) has \(L_i=K_{C_i}+D_i\) of degree \(\chi_i>0\) by §2. Apply Corvaja–Zannier, Theorem 1.1 to \(\Gamma_i\cap U\): in its notation \(\deg \Gamma_i\le M\max(1,\chi_i)=M\chi_i\). Put \(H_i=\nu_i^*H\) and choose rational \(c<a<1/M\). The divisor \(L_i-a H_i\) has strictly positive degree. Supply the actual height \(h_{H_i}=h_H\circ\nu_i\) to Theorem A using the pullbacks of the three homogeneous coordinate sections. Its line bundle is big on \(C_i\). Present \(L_i\) as a difference of two explicitly very ample line bundles. The degree computation yields an effective lower bound \(h_{L_i}(Q)-a\,h_{H_i}(Q)\ge-C_i'\), as detailed below.

Apply Theorem A to \(C_i,D_i,H_i\) with tolerance \(a-c\) and the degree bound \(r\). Off its finite exceptional set it gives
\[
 c\,h_H(P)\le d(F)+N^{(1)}(D_i,Q)+C_i+C_i'.
\]
Here the notation for the curve's contact test includes the model choice. Exclude finitely many additional \(k_i\)-places, determined by spreading \(\nu_i,D_i\) and the original model and inverting denominators of the equations expressing the equality of reduced supports. At every remaining place, reduction of \(Q\) in \(D_i\) is equivalent to reduction of \(P\) in \(D\). In particular the normalized curve contact sum is at most the original contact sum, because we can arrange the curve test to exclude every place above one already excluded by the surface test. The field \(F\) and its normalization divisor \([F:\mathbb Q]\) are the same in both sums. Finite exceptional image points and \(W\) have computably bounded heights, by factoring zero-dimensional schemes or bounding algebraic roots of elimination polynomials. Take the maximum of the finite set of constants.

**Effective height comparison.** Write \(a=p/q\), and choose very ample \(T\) so \(G=L_i+T\) is very ample. The fraction \(M'=q L_i-pH_i\) is an integral divisor of positive degree. Pick \(m\) so \(mM'\) is generated by its sections. The two presentations of \(mqG\), by products of the sections of \(G\) and by products of the sections of \(mqT,mpH_i,mM'\), differ by an effectively bounded amount. Both maps defined by those product systems are closed embeddings because their Segre factors include, respectively, the embedding by \(G\) and that by \(T\). On the affine chart where a section from one system has maximal local absolute value, the other system's ratios to that section are regular functions; solve for their polynomial expressions in the affine chart coordinates of the embedding, using the defining ideal. Those coordinates have absolute value at most one. Nonarchimedean coefficient maxima and archimedean sums provide computable local bounds, equal to one away from finitely many primes. Do this for both systems for a uniform effective comparison over all \(F\). The heights of product systems add exactly, by the product formula for the local max norm. Since the height of the generated bundle \(mM'\) in its projective presentation is nonnegative, the desired bound follows after division by \(mq\).

## 4. Integral points and minimality

For an \(S\)-integral point over \(K/k\), compute a finite set of bad places identifying the given model with the standard complement model on the common open base. There are no contacts outside \(S\) and those bad places. It is permissible to write the contact sum over \(K\) instead of \(F=k(P)\) provided the root-discriminant term is simultaneously replaced by \(d(K)\): for a contact at \(v\) of \(F\), the difference between the old and new normalized contact weights is \([K:\mathbb Q]^{-1}\sum_{w|v}(e_{w/v}-1)\log\#\kappa(w)\), bounded by the local different contribution to \(d(K)-d(F)\). Equivalently use the argument of OpenAI's Three Marks corollary; model agreement away from fixed bad base primes adds at most a fixed normalized prime-log constant. Therefore the height bound is effectively finite for given \(K,S\), with the asserted normalized prime-log dependence. Enumerate bounded-height algebraic coordinates of degree at most \([K:\mathbb Q]\) using integer minimal polynomial coefficient bounds, retain points in \(K\), and test the required open, curve avoidance and \(S\)-integrality at the finitely many relevant places. For an arbitrary given finite-type separated model, away from the common-model open this last test uses a finite affine cover: a local section exists exactly when some affine chart containing the generic point has all its finitely many coordinate functions integral there.

Conversely, pass to one finite field splitting all the listed constants and choose one finite \(S_0\) so all nonzero constants in the Laurent parametrizations are \(S_0\)-units and a rational prime \(p\) is an \(S_0\)-unit. Each of the listed parametrizations extends to \(\mathbb G_m\) over this ring after enlarging \(S_0\) further for a chosen model. The parameters \(p^j\) give infinitely many integral points on each component, hence are Zariski dense on it. If a closed locus misses some component, it intersects that component in only finitely many points. Thus the listed locus is universally minimal.

## Related Work

Caporaso and Turchet already obtained the underlying geometric classification in [*Hypertangency of plane curves and the algebraic exceptional set* (2025)](https://doi.org/10.1112/plms.70063), in particular [Proposition 3.2.1, Theorems 3.3.1–3.3.2 and §4.2](https://arxiv.org/pdf/2403.09886): exactly ten lines with the stated incidences, at most four additional conics, and an example attaining four. Their degree-two coefficient comparison also gives the harmonic criterion in suitable coordinates. The Laurent-polynomial table and argument here are an alternative presentation of the known geometry. The additional claims concern arithmetic minimality across extensions, the computable height bound, and finite enumeration off that locus over a specified field.

- Green's 1974 Picard theorem (Trans. AMS 195, 223–230, [DOI](https://doi.org/10.2307/1996727)), as stated in Noguchi–Winkelmann–Yamanoi §7, Theorem 7.1, already forces line/conic image for the harmonic complex configuration and finite-order maps. Green's own [1975 paper, §10](https://www.numdam.org/item/CM_1975__30_3_317_0/) explicitly discusses classifying rational curves with at most two punctures after degeneracy. Noguchi–Winkelmann–Yamanoi, [arXiv:math/0405492](https://arxiv.org/abs/math/0405492) / Forum Math. 20 (2008), 469–503, give further complex degeneracy results. These are antecedents; no claim that line/conic degeneracy in the harmonic geometry is new. The exact table above is proved directly over any algebraically closed characteristic-zero field.
- Corvaja–Zannier, §§1, 3, explicitly separate the split function-field theorem from the arithmetic problem, and give the coordinate reduction and degree bound used here. The cited \(2^a+3^b+1\) example is separately known (Leitner; see Ishii's 2019 Theorem A). It does not settle the general number-field surface.
- Guo–Nguyen–Sun–Wang, [arXiv:2106.15881](https://arxiv.org/abs/2106.15881) / Adv. Math. (2025), [publisher](https://www.sciencedirect.com/science/article/pii/S0001870825002567), give effective function-field exceptional sets and related complex results, not this arithmetic height bound. Capuano–Turchet also distinguish the unsolved arithmetic case in [their primary paper](https://doi.org/10.1007/s40879-021-00502-8). Corvaja–Zannier's 2006 Markov-pair work treats a particular integral locus, and is not the full surface.
- OpenAI Theorems B/C already imply the qualitative height/finiteness results on the abstract geometric open; their text expressly disclaims an algorithm for the canonical locus or effective finiteness. Our contribution is the effective arithmetic descent on the complement of that locus, with a uniform slope from the function-field estimate. Neither the bare implication nor the input itself should be marketed as new. Recent searches found no direct exact arithmetic table+effectivity duplicate; this is not a priority guarantee.

- [Y. Noda, *On the functional equation* …, Kodai Math. J. 16 (1993), 90–117, Theorem 3 and subsequent Remark, p. 91](https://www.jstage.jst.go.jp/article/kodaimath1978/16/1/16_1_90/_pdf#page=2) gives finite-order complex algebraic degeneracy in degree at most three for a conic and two lines whose intersection is off the conic. Noda's sharp cubic example uses \([1:e^z:(1+e^z)e^{z/2}]\) and the conic \(w_2^2-w_0w_1-2w_1^2=0\); the line \(w_1=0\) is tangent, so this is not in the two-transverse-secants regime. This clarifies why an unqualified degree-at-most-two claim is inappropriate. The canonical arithmetic locus proved here concerns only the five-node setting.

## Intrinsic description of the exceptional curves

The ten lines are the two tangents to the conic through the intersection of the secants (the vertical row), the four tangents at the four conic–secant marks (the constant/degree-two monomial rows), and the four connectors joining a mark on one secant to a mark on the other (the degree-one monomial row). In the harmonic case there is one more exceptional conic per mark: it has intersection multiplicity four with the boundary conic at that mark and is tangent, at the intersection of the secants, to the *other* secant. Indeed in the first conic row, \(w=a^2u^4\), and the only point at infinity is \([0:1:0]\), where \(Z=0\) meets \(YZ-aX^2-cZ^2=0\) doubly; the second row is obtained by interchanging \(X,Z\). This is a geometric reading of the displayed formulae, not a separate uniqueness assertion among all conics before checking the boundary.

## Further comparisons

Corvaja–Zannier, *Algebraic hyperbolicity of ramified covers of \(\mathbb G_m^2\) (and integral points on affine subsets of \(\mathbb P^2\))* (J. Differential Geom. 93 (2013), 355–377), [Theorem 1 and remarks, pp. 357–359](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/964-JDG-93-3-a01-cor.pdf#page=3), generalizes the geometric degree bound to pairwise-transverse plane boundaries of total degree at least four with at least three components. Its authors explicitly say their geometric bounds are effective and curves of given Euler characteristic can in principle be determined; they also point out finiteness of zero-Euler curves in the log-general-type case. This is prior geometric effectiveness, not the exact ten/fourteen table nor a number-field height/list theorem. Their opening specifically separates the arithmetic problem. 


- Dohyeong Kim's 2017 [arXiv:1702.00735v1](https://arxiv.org/abs/1702.00735v1) claimed arithmetic non-density for generic quartics, including a conic and two lines. [The author withdrew it in v2](https://arxiv.org/abs/1702.00735v2), explicitly citing an error in Proposition 2.3. The withdrawn argument is not used here.
- Amos Turchet [arXiv:1310.7871v1, §§1, 2.2, Theorem 1.2](https://arxiv.org/pdf/1310.7871v1#page=4) writes normal forms and paired cross-ratio for the boundary and bounds degrees in moving function-field families. The phrase “explicitly determine” there concerns equations of D, not exceptional arithmetic curves or integer-point enumeration. His work is the antecedent for the boundary coordinates and paired cross-ratio.


## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the proof and initial draft.

## AI Reviewers

A separate OpenAI Dot pass checked the exceptional curves, the residue-field descent, and the effective comparison of heights and contact counts. This note is not a Lean formalization.
