# Three gcd inequalities of Yasufuku (2012)

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

In [§4, pp. 781–782 (2012)](https://www.cck.dendai.ac.jp/~yasufuku/vojtaP2.pdf#page=15), Yasufuku considers what happens to Theorem 1.1

> when we change the divisor from a triangle or when we remove the integrality condition.

We answer the three inequalities he states there: (4.2), (4.3), and the following inequality for integrality along two sides of a triangle.

Let \(K\) be a number field and \(S\) a finite set of its places containing all archimedean places. Write \(h\) for the absolute logarithmic Weil height. At each place \(w\) put \(v_w(t)=-n_w\log|t|_w\), where \(|\cdot|_w\) extends the usual rational absolute value at the underlying place and \(n_w=[K_w:\mathbb Q_w]/[K:\mathbb Q]\). At a finite prime \(\mathfrak p\) this is \(\operatorname{ord}_{\mathfrak p}(t)\log\#\kappa(\mathfrak p)/[K:\mathbb Q]\). Set \(v_w(0)=+\infty\) and, for \((u,v)\ne(0,0)\), write
\[
G(u,v)=\log\gcd^+(u,v)=\sum_w\max\{0,\min[v_w(u),v_w(v)]\}.
\]

## The three statements

**Theorem.** For each fixed \(K,S\) and \(\varepsilon>0\), the following hold outside a finite union of curves in the indicated plane coordinates. Equations for suitable curves are computable given \(K,S\) and a positive rational tolerance.

1. If \(x,y\in\mathcal O_{K,S}\) and \(xy-1\in\mathcal O_{K,S}^{\times}\), then \(G(x-1,y-2)<\varepsilon\max\{h(x),h(y)\}\).
2. If \(x,y,z\in\mathcal O_{K,S}\), \(z\ne0\), and \(y^2z-x(x-z)(x+z)=1\), then \(G(x/z-1,y/z-2)<\varepsilon\max\{h(x),h(y),h(z)\}\). The exceptional test is on the plane point \([x:y:z]\).
3. If \(x\in\mathcal O_{K,S}^{\times}\) and \(y\in\mathcal O_{K,S}\setminus\{0\}\), then
   \[
   G(x-1,y-1)<\varepsilon\max\{h(x),h(y)\}
      +\frac{1}{[K:\mathbb Q]}\sum_{\substack{\mathfrak p\notin S\\\operatorname{ord}_{\mathfrak p}(y)>0}}\log\#\kappa(\mathfrak p).
   \]
   Each prime contributes once. Yasufuku's proposed bound had its full multiplicity here. The case \(y=0\) lies in the excluded line \(Y=0\).

These are [§4, (4.2)–(4.3) and the unnumbered inequality following them](https://www.cck.dendai.ac.jp/~yasufuku/vojtaP2.pdf#page=15) in Yu Yasufuku, *Integral points and Vojta’s conjecture on rational surfaces*, Trans. Amer. Math. Soc. **364** (February 2012), 767–784. The additive constant in the source can be set to zero by allowing the exceptional curves to depend on that choice.

## Proof

Let \(D_0=(F=0)\) be a reduced geometric normal crossings cubic in the plane, with \(F\) over \(\mathcal O_{K,S}\). Let \([a:b:1]\notin D_0\), with \(a,b\in\mathbb Z\). Blow up this point. The graph model of the blowup \(W\) in \(\mathbb P^2\times\mathbb P^1\) is
\[
(X-aZ)V=(Y-bZ)U .
\]
It is proper also over \(\mathcal O_{K,S}\). Let \(E\) be the exceptional divisor, \(B\) the pullback of \(D_0\), \(H'\) the plane hyperplane pullback presented by \([X-aZ:Y-bZ:Z]\), and \(L\) the direction hyperplane pullback presented by \([U:V]\). Over \(K\), \(B\) and \(E\) are disjoint, so \(B+E\) is reduced with geometric normal crossings. A bad special fiber need not have normal crossings. The pencil of lines through the center gives \(E\sim H'-L\); the blowup formula and \(\deg F=3\) give \(K_W+B+E\sim 2E\).

For \(P=[x:y:1]\) off the center, the lift has \([U:V]=[x-a:y-b]\). Use the exact height presentation \(h_E=h_{H'}-h_L\). Its local summand is
\[
g_w(P)=n_w\log\frac{\max(1,|x-a|_w,|y-b|_w)}{\max(|x-a|_w,|y-b|_w)}
      =\max(0,\min[v_w(x-a),v_w(y-b)]) .
\]
Thus \(h_E=G(x-a,y-b)\). The log canonical height is \(2h_E\), presented by pairwise products of the sections. Use the ample bundle \(A=H'+L\) supplied by the graph embedding and Segre map, with height \(h_A=h_{H'}+h_L\). Placewise \(h_L\le h_{H'}\) by the first two coordinates in the same representative; hence \(h_A\le 2h(P)+2\log M\) for \(M=\max(1+|a|,1+|b|)\). In fact the shift and its inverse are integral isometries for the finite-place sup norm, and the archimedean operator norm of the shift is at most \(M\).

At a finite \(\mathfrak p\notin S\) take plane coordinates primitive in the local ring. Let \(T_F(P)\) be the sum of \(\log\#\kappa(\mathfrak p)/[K:\mathbb Q]\) over those primes at which this vector satisfies \(F=0\) after reduction. On the proper graph model take the union of the inverse image of \(F=0\) and the fiber over \([a:b:1]\) as the model support. A reduction in the first piece contributes to \(T_F\). In the second piece \(Z\) is a local unit and both \(x-a,y-b\) reduce to zero, so the contact costs at most \(g_{\mathfrak p}\). Even if both contacts occur in one fiber the truncated count only charges once. Consequently
\[
N_S^{(1)}(B+E,\widetilde P)\le T_F(P)+\sum_{w\notin S}g_w(P).
\]

Apply [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, 11 December 2026, pinned source lines 211–269](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L269) over \(K\), for points of degree one, with \(t=\eta/2\) for rational \(\eta>0\). In positive dimension it permits the integer additive constant to be prescribed. Take \(C=-|\operatorname{Disc}K|-\lceil 2tM\rceil-1\); this absorbs the fixed normalized log discriminant and the comparison cost \(2t\log M\). Off its computable exceptional subset we obtain \(2G\le N_S^{(1)}+\eta h(P)-1\), or
\[
G(x-a,y-b)+\sum_{w\in S}g_w(P)\le \eta h(P)+T_F(P)-1.
\]
Project the exceptional closed subset and adjoin the boundary, the center and infinity. The projection is proper and the image has dimension at most one; a nonzero homogeneous equation containing it can be computed by projective elimination.

To recover the literal original formulation with \(B+E\) and untruncated local heights, define \(\Delta_w(P)=v_w(F(\mathbf X))-3\min_i v_w(X_i)\) for any homogeneous representative \(\mathbf X\) of \(P\). The product formula gives \(\sum_w\Delta_w(P)=3h(P)\). Take \(h_{K_W}=-3h(P)+G\) and \(\lambda_{B+E,w}=\Delta_w+g_w\). Then
\[
h_{K_W}+\sum_{w\in S}\lambda_{B+E,w}
 =G+\sum_{w\in S}g_w-\sum_{w\notin S}\Delta_w\le\eta h(P)-1
\]
because the full sum outside \(S\) dominates \(T_F\).

For (1) use \(F=Z(XY-Z^2)\) and \((a,b)=(1,2)\). The smooth conic meets infinity transversely at \([1:0:0]\) and \([0:1:0]\), and the center is off the cubic. The locally primitive vector \((x,y,1)\) has \(F\)-value a unit, so \(T_F=0\).

For (2) use \(F=Y^2Z-X(X-Z)(X+Z)\) and the same center. The cubic is smooth because \(X^3-X\) has simple roots in characteristic zero and \(F_Z(0,1,0)=1\) at its unique point at infinity. The value of \(F\) at \((1,2,1)\) is \(4\). At any prime outside \(S\) the equation \(F=1\) itself makes the representative locally primitive and excludes \(F\)-contact. Neither principalizing ideals nor adjoining cube roots is necessary. More generally the proof works on the projective set defined by \(\Delta_{\mathfrak p}(P)=0\) for every \(\mathfrak p\notin S\), regardless of whether \(F=1\) can be achieved.

For (3) use \(F=XYZ\) and \((a,b)=(1,1)\). The center is off the coordinate triangle. On \((x,y,1)\) only \(y\) can contribute to contact at finite primes outside \(S\), since \(x\) is an \(S\)-unit. Thus \(T_F(P)\) is exactly the displayed truncated sum for \(y\).

All three actual boundaries are split simple normal crossings over the number field; no split condition is required for the general argument. The elementary bound \(h([z_0:z_1:z_2])\le h(z_0)+h(z_1)+h(z_2)\) and a rational \(0<\eta\le\varepsilon/3\) give the inequalities. The strict signs follow from the margin \(-1\).

## Related Work

- Yasufuku explicitly identified the blowup deductions conditional on Vojta's conjecture in 2012. His [May 2008 thesis, §5.2, p. 53](https://www.cck.dendai.ac.jp/~yasufuku/phd.pdf#page=60) gives the line–conic precursor at a different center, with \(G(y+1,z-1)\) instead. The proof above also applies there.
- [Silverman’s 2004 preprint](https://arxiv.org/abs/math/0407415) relates gcd heights to blowups. [MathNotSlop’s earlier coordinate-boundary note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/number-theory/silverman-near-units-sharp-gcd) uses the same point blowup over \(\mathbb Q\); its bound on \(h_E\) already yields the rational-field specialization of (3), up to the constant from shifting projective coordinates.
- [Wang–Yasufuku (2021)](https://doi.org/10.2140/ant.2021.15.287) and [Huang–Levin, v2, Theorems 1.5–1.10](https://arxiv.org/pdf/2207.14432v2#page=4) require integrality with respect to \(n+1\) divisors on an \(n\)-fold, with additional conditions on the divisors. The first two cubic boundaries above have only two and one components, and the third assertion has integrality along just two sides. [Yasufuku 2026, Theorem 1.2](https://doi.org/10.1112/blms.70349) gives a similar coordinate-boundary estimate with a fixed positive threshold on the height coefficient. [Noubissie 2026, Theorem 9](https://arxiv.org/pdf/2611.11341#page=7) gives quantitative results at almost-unit inputs, a different condition from the prescribed unit value of a cubic or from two-line integrality.

## AI Usage

OpenAI Dot (Astra 6.3 Max) developed this application of Theorem A and prepared the note. No Lean formalization is claimed.


## AI Reviewers

A separate OpenAI Dot review checked all three boundary models, height comparisons, and the exceptional set calculation. There is no Lean formalization.
