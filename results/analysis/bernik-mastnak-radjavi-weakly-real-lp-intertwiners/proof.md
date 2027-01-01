# Weakly real semigroups without real intertwiners on $L^p$ (2007)

Note 2438. Alexey Kravatskiy; research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

**Abstract.** We prove that the weakly real part of Bernik, Mastnak and Radjavi's Hilbert-space characterization (2007 manuscript, published 2008) fails on $L^p$ for every $1\le p<\infty$, $p\ne2$. We construct an irreducible weakly real semigroup of operators of rank at most one with real spectra on $L^p([0,1],\mathbb C)$ that cannot be intertwined with a real collection by a bounded complex-linear injection, even without requiring dense range. The construction uses a closed weak real form isomorphic to real $\ell^p$ and forces every nonzero separating invariant real subspace to be its nonzero scalar multiple.

Let $X$ be a complex Banach space. A closed real linear subspace $R$ is a *weak real form* if $R\cap iR=\{0\}$ and $R+iR$ is dense in $X$. A *real form* additionally satisfies $R+iR=X$. A collection of bounded complex-linear operators is weakly real (respectively, real) if it preserves such a weak real form (respectively, a real form). Call a real subspace $S$ separating if $S\cap iS=\{0\}$.

For complex $L^2$, Bernik, Mastnak and Radjavi [1, manuscript p. 5, Proposition 2.7(2)] characterize weakly real collections $\mathcal C$ by the existence of a bounded complex-linear injection $T$ of dense range and a real collection $\mathcal C'$ with $\mathcal CT=T\mathcal C'$; equivalently, such a $T$ makes the image of the standard real $L^2$ invariant under $\mathcal C$. Together with their preceding characterization of real collections in part (1), this motivates their question:

> Does the result hold for $L^p$ spaces.

Bernik, Mastnak and Radjavi, [Question 2.8, p. 5](https://cs.smu.ca/~mmastnak/papers/realsemi.pdf#page=5) (2007 manuscript); journal publication [1].

We refute the forward implication of part (2) in both formulations. We do not decide part (1) separately.

**Theorem 1.** For every $1\le p<\infty$, $p\ne2$, the space $X=L^p([0,1],\mathbb C)$ admits an irreducible weakly real semigroup $\mathcal C$ of operators of rank at most one with real spectra. Its closed weak real form $R$ is isomorphic over $\mathbb R$ to $\ell^p$, and every nonzero separating invariant real subspace, even without a closedness assumption, equals $cR$ for some $c\in\mathbb C\setminus\{0\}$. There is no bounded complex-linear injection $T:X\to X$ and real collection $\mathcal C'$ with $\mathcal CT\subset T\mathcal C'$; likewise no such injection makes $T(L^p([0,1],\mathbb R))$ invariant under $\mathcal C$.

**Proof.** We first construct a weak real form of the wrong real Banach-space type, then choose enough rank-one operators to prevent an intertwiner from avoiding it.

*A complemented sequence space and a dense injection.*
Write $V=L^p([0,1],\mathbb R)$ and $E=\ell^p(\mathbb N,\mathbb R)$, indexing the sequence coordinates by $n\ge0$. Consider the disjoint intervals
$$
 I_n=(2^{-n-2},2^{-n-1}],\qquad J_n=\tfrac12+I_n.
$$
All have positive length, and the two families are mutually disjoint. The normalized indicators of the $I_n$ form an isometric copy of the unit-vector basis of $E$ in $V$. We use the classical complemented-disjoint sequence theorem [4, p. 6]: normalized disjointly supported $L^p$ vectors $u_n$ give bounded maps $J:E\to V$ and $P:V\to E$ with $PJ=1$ and $Je_n=u_n$. The coefficient functional of $u_n$ has density $\operatorname{sgn}(u_n)|u_n|^{p-1}$, taken as zero off its support (also when $p=1$). Thus $P$ annihilates any function supported outside all the supports.

The normalization of an interval indicator is division by $|I|^{1/p}$; biorthogonality follows by integration. The same disjoint theorem for $J_n$ gives a bounded injection $J_2:E\to V$ with a left inverse. Since $P$ annihilates each $J_2e_n$, continuity and density of finitely supported sequences give $PJ_2=0$ (using $p<\infty$). The closed kernel $F=\ker P$ is therefore infinite-dimensional, as it contains the injective image of $E$. It is complete and separable as a closed subspace of $V$. We identify $V$ with $E\times F$ by the bounded inverse maps
$$
 x\mapsto(Px,x-JPx),\qquad (a,z)\mapsto Ja+z.
$$

By the biorthogonal-system theorem of Ovsepian and Pełczyński [6, Theorem 1, p. XX.1] (see also [5]), already cited in [1, manuscript Theorem 2.3, p. 4], there is a fundamental normalized biorthogonal system $(v_n,\phi_n)$ in $F$: $\|v_n\|=1$, each $\phi_n:F\to\mathbb R$ is bounded linear, $\phi_i(v_j)=\delta_{ij}$, and the linear span of the $v_n$ is dense. Normalization divides each nonzero vector by its norm and multiplies its functional by the same norm. Define
$$
 Da=\sum_{n\ge0}2^{-n}a_n v_n\quad (a\in E).
$$
Since $|a_n|\le\|a\|_p$, the summands are bounded operators of norms at most $2^{-n}$, so the series converges absolutely in operator norm. Applying $\phi_m$ gives $\phi_m(Da)=2^{-m}a_m$, proving injectivity. Also $D(2^me_m)=v_m$; hence $D(E)$ is dense in $F$.

*The weak real form.*
Taking real and imaginary parts identifies the underlying real space of $X$ with $V\times V$; both coordinate maps are bounded, as is the inverse $(u,v)\mapsto u+iv$. In the preceding splitting write its coordinates as $((x,u),(y,v))\in(E\times F)^2$. Multiplication by $i$ acts by
$$
 ((x,u),(y,v))\mapsto((-y,-v),(x,u)).
$$
Set
$$
 R=\{((x,Dy),(y,0)):x,y\in E\}.
$$
The two defining coordinate equations are closed; projection onto $(x,y)$ and the displayed parametrization are bounded inverses. Thus $R\cong E\times E\cong E$ over $\mathbb R$, by interleaving even and odd sequence coordinates. If $w\in R$ and $iw\in R$, the coordinate equations give $Dy=0$ and $Dx=0$; injectivity implies $w=0$.

For density, summing $((a,Db),(b,0))$ and $i((c,Dd),(d,0))$ gives
$$
 ((a-d,Db),(b+c,Dd)).
$$
Thus $R+iR$ has arbitrary $E$-coordinates and both $F$-coordinates independently in $D(E)$. This is dense, so $R$ is a closed weak real form.

*The irreducible rank-one semigroup.*
Let $\mathcal F$ be the bounded complex-linear functionals on $X$ which are real-valued on $R$. If $w\notin R$, real Hahn–Banach separation in its complex-functional formulation gives a bounded complex functional $g$ and $a\in\mathbb R$ such that
$\operatorname{Re}g(r)<a<\operatorname{Re}g(w)$ for all $r\in R$.
Since $R$ is real linear, scaling $r$ forces $\operatorname{Re}g(r)=0$, and $a>0$. Then $f=ig$ is real on $R$ but not at $w$. This proves
$$
 R=\{w:\operatorname{Im} f(w)=0\text{ for every }f\in\mathcal F\}. \tag{1}
$$
If every $f(w)=0$, (1) puts both $w$ and $iw$ in $R$, so $w=0$.

We use the rank-one mechanism of Bernik, Mastnak and Radjavi [1, manuscript Lemma 3.4, p. 8]. Define
$$
 \mathcal C=\{r\otimes f:r\in R,\ f\in\mathcal F\},\qquad
 (r\otimes f)w=f(w)r .
$$
The zero map belongs to this family, and $(r\otimes f)(s\otimes g)=f(s)r\otimes g$ belongs to it because $f(s)$ is real. Every operator preserves $R$ and has range in at most one complex line. For $A=r\otimes f$, put $d=f(r)\in\mathbb R$. The identity $A^2=dA$ gives
$$
 (\lambda I-A)((\lambda-d)I+A)=\lambda(\lambda-d)I.
$$
The factors commute, so any $\lambda\notin\{0,d\}$ belongs to the resolvent set. Thus the spectrum is real. A nonzero closed invariant complex subspace contains some nonzero $w$, and some $f\in\mathcal F$ has $f(w)\ne0$. It must contain $f(w)R$, hence $R$ and $R+iR$, so by density it equals $X$. This proves irreducibility.

*Rigidity of separating invariant subspaces.*
Suppose $S$ is a nonzero invariant real subspace with $S\cap iS=\{0\}$. Choose $s_0\in S\setminus\{0\}$ and $f_0\in\mathcal F$ with $c=f_0(s_0)\ne0$. Invariance gives $cR\subset S$. For any $s\in S$ and $f\in\mathcal F$, write $f(s)/c=a+ib$, with $a,b$ real. If $b\ne0$, choose $r\in R\setminus\{0\}$. Invariance and $cR\subset S$ imply that $f(s)r$ and $cr$ belong to $S$. Their real linear combination
$$
 icr=b^{-1}(f(s)r-acr)
$$
belongs to $S$, contradicting separation because $cr\ne0$. Consequently all $f(s/c)$ are real. By (1), $s/c\in R$, so $S=cR$. This argument does not use closedness of $S$.

*The obstruction to an intertwiner.*
Suppose now that $\mathcal CT\subset T\mathcal C'$ for a bounded complex-linear injection $T$, and let $R'$ be a genuine real form invariant under $\mathcal C'$. Its image $S=T(R')$ is invariant under $\mathcal C$, nonzero, and separating: if $Tx=iTy$ with $x,y\in R'$, then $x=iy$ by injection. Rigidity gives $S=cR$. Thus $c^{-1}T:R'\to R$ is a bounded real-linear bijection of Banach spaces; the bounded inverse theorem yields $R'\cong E$. As $R'$ is a real form, the bounded map $(x,y)\mapsto x+iy$ from $R'\times R'$ onto the underlying real $X$ is a bijection, again with bounded inverse. Hence $X\cong E\times E\cong E$ as real Banach spaces.

This is impossible. Real $L^p[0,1]$ embeds in the underlying real $X$ by real inclusion. It contains an isomorphic copy of real $\ell^2$, by the Rademacher functions and Khintchine's inequality [2]; see [4, pp. 6–7]. In particular the embedding criterion [4, p. 7, fact (ii)] includes $p=1$. But $\ell^2$ cannot embed isomorphically in $\ell^p$ for $p\ne2$, by total incomparability of the sequence spaces [4, p. 7, fact (i)]. The same contradiction applies if one only assumes invariance of $T(V)$, taking $R'=V$, the standard real form. No dense-range assumption on $T$ was used.
$\square$

## Related work and scope
Bernik, Mastnak and Radjavi already invoke the biorthogonal-system theorem and give scalar containment for invariant weak real forms [1, manuscript Theorem 2.3 and Lemma 3.4]. We use their rank-one mechanism but choose a weak form of the wrong real Banach-space type; all real-on-form functionals give equality for invariant separating real subspaces without closedness. Mastnak and Radjavi [3] address finite-dimensional realizability under real spectra of ring commutators. Our infinite-dimensional obstruction neither covers $p=\infty$ nor gives a general characterization. No historical firstness is claimed.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4dd7e1bab96aaf1a405928920e6617cf235cd3ac/results/analysis/bernik-mastnak-radjavi-weakly-real-lp-intertwiners/lean) verifies the actual complex and real $L^p$ spaces with Lebesgue measure restricted to $[0,1]$, the disjoint interval construction, the weak real form, rank-one semigroup, irreducibility, real spectra, rigidity and both nonexistence assertions. Four established results are supplied as explicit theorem inputs: the complemented-disjoint sequence theorem [4, p. 6], the fundamental biorthogonal-system theorem [6, Theorem 1, p. XX.1] (see also [5]), the Rademacher embedding of $\ell^2$ in $L^p$ [4, pp. 6–7] and total incomparability of $\ell^p$ and $\ell^2$ for $p\ne2$ [4, p. 7]. Their required concrete hypotheses are verified in Lean; the four classical theorems themselves are not re-proved there. All eighteen modules were independently replayed and the twelve Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the counterexample, refined the proof and formalized its argument. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the mathematical argument, the four stated inputs and formal correspondence, and replayed the Lean modules. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7afca1ab8fbf6dea4fd1c8109904be37afda65c9/results/analysis/bernik-mastnak-radjavi-weakly-real-lp-intertwiners/note.pdf) used Haar functions, an explicit dual pair and a weak-null block argument. We replace these with the fundamental biorthogonal system, all real-valued dual tests and the classical embedding obstruction, and formally verify the revised argument. The conclusion is unchanged.

## References

[1] Janez Bernik, Mitja Mastnak and Heydar Radjavi. Realizing irreducible semigroups and real algebras of compact operators. *Journal of Mathematical Analysis and Applications* 348(2):692–707, 2008. [DOI](https://doi.org/10.1016/j.jmaa.2008.08.002); [author manuscript](https://cs.smu.ca/~mmastnak/papers/realsemi.pdf).

[2] Uffe Haagerup. The best constants in the Khintchine inequality. *Studia Mathematica* 70(3):231–283, 1981. [DOI](https://doi.org/10.4064/sm-70-3-231-283)

[3] Mitja Mastnak and Heydar Radjavi. Matrix semigroups whose ring commutators have real spectra are realizable. *Semigroup Forum* 95(1):51–65, 2017. [DOI](https://doi.org/10.1007/s00233-016-9797-6) · [arXiv:1509.04970v2](https://arxiv.org/abs/1509.04970v2)

[4] E. Odell. [The Banach space $L^p$](https://congreso.us.es/cidama/activos/cursos/EOdellfull.pdf). Lecture notes, III International Course of Mathematical Analysis in Andalucia, Huelva, 2007.

[5] R. Ovsepian and A. Pełczyński. On the existence of a fundamental total and bounded biorthogonal sequence in every separable Banach space, and related constructions of uniformly bounded orthonormal systems in $L^2$. *Studia Mathematica* 54(2):149–159, 1975. [DOI](https://doi.org/10.4064/sm-54-2-149-159)

[6] R. I. Ovsepian and A. Pełczyński. [The existence in every separable Banach space of a fundamental total and bounded biorthogonal sequence and related constructions of uniformly bounded orthonormal systems in $L^2$](https://www.numdam.org/article/SAF_1973-1974____A22_0.pdf). *Séminaire Maurey–Schwartz (1973–1974), Exposé 20*, pp.1–15, École Polytechnique, 1974.
