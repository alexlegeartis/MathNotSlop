# Polynomial bounds for integral points on genus-one curves (2016)

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

Let \(Y\) be a fixed hyperbolic genus-one curve over an open subscheme of \(\operatorname{Spec}\mathbb Z\), and let \(r\) be the rank of the Jacobian of its smooth projective completion. Von Känel and Matschke first state a polynomial bound for Mordell curves (Conjecture 2). For general genus-one curves they ask for \(|Y(\mathbb Z_S)|\le c_Y|S|^{c_r}\), specifying the dependence in [§11.11.3, p. 150 of their 2016 preprint](https://arxiv.org/pdf/1605.06079v1#page=151):

> constants \(c_Y\) and \(c_r\), depending only on \(Y\) and \(r\) respectively

The full conjecture is also stated in [von Känel’s 2025 survey, Conjecture 1](https://doi.org/10.1016/j.jnt.2024.07.005).

**Theorem.** Let \(X/K\) be a smooth projective geometrically connected genus-one curve over a number field, \(D\) a nonempty reduced divisor, and \(Y\) a fixed separated, finite-type integral model of \(X\setminus D\), defined over the integers or a localization. Separation makes each section uniquely determined by its generic point. Write \(r=\operatorname{rank}\operatorname{Pic}^0(X)(K)\). For every finite set \(S\) of finite places of \(K\), with \(s=|S|\),
\[
\#Y(\mathcal O_{K,S})\ll_{K,Y}
\begin{cases}
1,&r=0,\\
s+1,&r=1,\\
(s+1)\log(s+2),&r=2,\\
(s+1)^{r/2},&r\ge3 .
\end{cases}
\]
The fixed factor is computable from the field, curve, boundary and model. This gives the full 2016 conjecture, for example with any fixed \(c_2>1\) in rank two. It makes no claim about the optimal exponents or the separate question involving \(\log\max S\).

## Height from the actual primes of contact

Choose once a finite extension \(L/K\) splitting \(D\). Choose a mark \(b_0\) as origin and identify \(X_L\) with \(E=\operatorname{Pic}^0(X)_L\) by \(P\mapsto [P-b_0]=Q\). Thus the transported boundary contains \(O\). Use a short integral Weierstrass form \(y^2=x^3+Ax+B\) and \(H(Q)=\widehat h_E(Q)\) for the canonical height for \((O)\).

Outside a fixed finite set \(U\) of places of \(L\), including the archimedean places, the Weierstrass model is smooth, the transported boundary sections are disjoint, and the open model is isomorphic to the base change of \(Y\). This is achieved by clearing denominators of the fixed isomorphism and its inverse and omitting primes of bad reduction and of collisions of the marked sections. For \(P\in Y(\mathcal O_{K,S})\) all contacts of \(Q\) with these sections outside \(U\) are above \(S\). Let \(T(Q)\) be exactly these primes, \(w_\mathfrak q=\log\#\kappa(\mathfrak q)/[L:\mathbb Q]\), and \(N(Q)=\sum_{\mathfrak q\in T(Q)}w_\mathfrak q\). Each prime contributes once.

**Height lemma.** Off a fixed computable finite set of points, \(H(Q)\le2N(Q)+C\) with a computable \(C\ge1\).

For the height presentations, the functions \(y(Q-b)\) and \(x(Q-b)\) present \(3(b)\) and \(2(b)\), so their projective height difference presents \((b)\). The standard effective comparison for morphisms of \(\mathbb P^1\) gives
\[
|h(x^3+Ax+B)-3h(x)|\le C_f,\qquad |h(x(Q))-2H(Q)|\le C_x.
\]
The second bound follows by telescoping the degree-four duplication map, \(x(O)=\infty\). For both comparisons, use the coefficient norm for the upper bound and homogeneous Bézout identities expressing powers of the coordinates for the lower bound; the finite-place contributions are supported on a computable fixed finite set. As \(2h(y)=h(x^3+Ax+B)\), the height of \((b)\) differs from \(H(Q-b)\) by at most \((C_f+C_x)/2\). Sum the presentations by tensoring their generating tuples. Since \(K_E\) is trivial, this presents \(K_E+D\), of height at least \(H(Q)-|D|(C_f+C_x)/2\) using the summand at \(b=O\) and nonnegativity at the other marks.

Apply [OpenAI’s effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L269) over \(L\), with degree bound one, ample line bundle \(2(O)\) presented by \(h\circ x\), tolerance \(1/4\), and exclusions only \(U\). Then \(N(Q)\) is the theorem’s actual truncated count, not a count omitting the varying \(S\). The discriminant of \(L\) is fixed. The proper closed exceptional set on the curve is finite. Using \(h(x(Q))\le2H(Q)+C_x\) proves the lemma.

## Grouping and charging by prime

After quotienting by torsion, the points \(Q\) arising from \(X(K)\), if any, lie in an affine \(r\)-plane within \(E(L)\otimes\mathbb R\) with its canonical-height norm: \(Q-Q'=[P-P']\) belongs to \(\operatorname{Pic}^0(X)(K)\). Any class in this plane has at most \(\#J(K)_{\mathrm{tors}}\) representatives among these points. This proves rank zero without finding a \(K\)-point. The degree of \(L\) does not alter \(r\).

If \(R\ne O\) reduces to \(O\) at a good prime \(\mathfrak q\notin U\), then \(x(R)\) has negative valuation (integral \(x\) makes \(y\) integral and yields an affine reduction). Since \(x^3\) has uniquely lowest valuation among the three terms, \(2\operatorname{ord}_\mathfrak q y=3\operatorname{ord}_\mathfrak q x\), so \(\operatorname{ord}_\mathfrak q x\le-2\). Thus \(H(R)\ge w_\mathfrak q-C_x/2\).

If \(Q\) meets \(b\) at \(\mathfrak q\), then \(R=Q-b\) has this property, and \(H(Q-b)\le2H(Q)+2H(b)\). Therefore \(H(Q)\ge w_\mathfrak q/2-H(b)-C_x/4\). For \(H(Q)\ge1\), put \(D_1\ge1+\max_b H(b)+C_x/4\) and \(\beta=1/(4D_1)\). The inequality gives \(H(Q)\ge\beta w_\mathfrak q\) for \(w_\mathfrak q\ge4D_1\), and \(H(Q)\ge1\) gives it when \(w_\mathfrak q<4D_1\).

If \(Q,Q'\) meet the same \(b\) at the same \(\mathfrak q\), their difference reduces to \(O\). For distinct torsion classes it is nontorsion, hence
\[
H(Q-Q')\ge\max\{\mu,w_\mathfrak q-C_x/2\}\ge \gamma w_\mathfrak q,
\quad
\gamma=\min\{1/2,\mu/[2(1+C_x/2)]\}>0.
\]
Here \(\mu\) is a positive lower bound for nontorsion canonical heights on the fixed \(E(L)\).

Discard the fixed exceptional set and the points with \(H(Q)<\max(1,2C)\), whose number is effectively bounded by Northcott and the height comparison. For \(s=0\) there are no remaining points. For \(s\ge1\), there are at most \(es\) contact primes, where \(e=[L:K]\), and the height lemma gives \(N(Q)\ge H(Q)/4\). Contacts with \(w_\mathfrak q<H(Q)/(8es)\) cost together at most \(H(Q)/8\). Hence each remaining point contributes at least \(1\) to
\[
8\sum_{\substack{\mathfrak q\in T(Q)\\ H(Q)\le8esw_\mathfrak q}}\frac{w_\mathfrak q}{H(Q)}.
\]

For a fixed pair \((\mathfrak q,b)\) retained in this sum, put \(w=w_\mathfrak q\). Its points lie in shells \(2^j\beta w\le H(Q)<2^{j+1}\beta w\) for \(0\le j\le\lceil\log_2(8es/\beta)\rceil\). Distinct torsion classes are separated by \(\sqrt{\gamma w}\), while their shell fits into a ball of radius \(\sqrt{2^{j+1}\beta w}\) in the ambient Euclidean space. The intersection with the affine \(r\)-plane has no greater radius. Comparing the volumes of disjoint \(r\)-balls of radius \(\sqrt{\gamma w}/2\) gives \(O_{K,Y}(2^{jr/2})\) classes in the shell. The torsion multiplicity is bounded, and each point weighs at most \(2^{-j}/\beta\).

Thus a pair contributes \(O_{K,Y}(\sum_j2^{j(r/2-1)})\). This geometric sum is \(O_{K,Y}(1)\) for \(r=1\), \(O_{K,Y}(\log(s+2))\) for \(r=2\), and \(O_{K,Y}(s^{r/2-1})\) for \(r\ge3\). Multiply by at most \(es|D|\) pairs and restore the fixed initial points.

## Effective constants

To compute a bound for torsion, reduce at two good primes of distinct residue characteristics and use injectivity on prime-to-characteristic torsion. To compute \(\mu\), enumerate a finite superset of the points with \(h(x(Q))\le 2+C_x\), by the usual minimal-polynomial coefficient bound in terms of Mahler measure and degree. Lift the eligible roots to the curve, test and discard torsion, and use the duplication limit with its certified error to obtain a positive bound at each remaining point. Take the minimum of these bounds and \(1\). This also provides an effective count for any fixed height range. To compute the prefactor, no exact rank is needed: a computable upper bound comes from the \(2\)-Kummer map over \(L(E[2])\). Its image is unramified off the dyadic and bad primes by the smooth elliptic model and étale multiplication-by-two map. Since \(E[2]\) is constant there, the group embeds into a pair of squareclass spaces of even valuation away from that fixed set; their dimensions come from the localized unit group and class-group \(2\)-torsion. Use this rank upper bound in the packing constants, not in the statement of the sharper power of \(s\).

## Related Work

[Helfgott and Venkatesh, §3](https://arxiv.org/abs/math/0405180) give earlier annular packing arguments in the Mordell–Weil height metric. Here the separation is tied to a single good prime and mark and weighted by the truncated count. [Surroca’s 2004 Theorem 1](https://arxiv.org/pdf/math/0408168#page=3) gives a second route to the height lemma under effective number-field \(abc\), supplied by the three-marked-line corollary of OpenAI’s theorem. Use precisely the fixed bad places and the actual contact primes of the point as integrality exclusions. With the relative degree-one height \([L:\mathbb Q]H\) and tolerance \(|D|/2\) (Euler characteristic \(-|D|\)), her theorem gives \(H(Q)\le (2/|D|)N(Q)+O_{K,Y}(1)\). The affine embedding by a very ample multiple of \(D\) agrees with the open model off finitely many more fixed primes.

[Amoyal, Theorem B and Corollary 2](https://arxiv.org/pdf/2612.06352#page=3) and [Amoyal, Theorems 4.2 and 4.7](https://arxiv.org/pdf/2612.06353#page=10) give recent bounds with exponential dependence on \(|S|\). [Goel, Hexagon 2612.01636v1, Theorem 1.1 and Open Question 7.1](https://hexagonmath.org/pdf/2612.01636v1#page=25) reports a subexponential count uniform over elliptic curves and bounded-degree number fields under local minimality and asks about polynomial growth in that uniform setting. The result here instead keeps the curve and integral model fixed and allows the exponent to depend on the ground-field rank. It neither follows from that reported subexponential estimate nor resolves the uniform polynomial question.

## AI usage

Developed and drafted with OpenAI Dot (Astra 6.3 Max), using the effective truncated Vojta theorem as a separate input. No Lean formalization is claimed.


## AI Reviewers

A separate OpenAI Dot review checked the model and contact test, canonical height comparisons, torsor and rank argument, packing estimates and effectivity of the constants.
