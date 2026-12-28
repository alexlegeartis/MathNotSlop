# Radial Arc Images of the Cantor Fan (2021)

## Question and theorem

Charatonik and Michalik, [Mappings and spaces defined by the function epsilon](https://doi.org/10.1016/j.topol.2021.107741), Problem 4.23, ask whether a hereditarily unicoherent image of the Cantor fan under an \(M(\epsilon)\) surjection satisfies the radial arc identity \(K_X(y)=[w,y]\), where \(w\) is the image of the vertex.

For a metric continuum \(P\), write \(C(P)\) for its hyperspace of nonempty subcontinua with the Hausdorff metric. Define
\[
K_P(p)=\bigcap\{A\in C(P):p\in\operatorname{int}_P A\},\qquad
\epsilon_P(p)=\overline{\{A\in C(P):p\in\operatorname{int}_P A\}}^{C(P)}.
\]
A map \(f:P\to X\) belongs to \(M(\epsilon)\) if \(\{f(A):A\in\epsilon_P(p)\}=\epsilon_X(f(p))\) for all \(p\in P\).

**Theorem.** Let \(F\) be the Cantor fan with vertex \(v\), and let \(f:F\to X\) be a continuous \(M(\epsilon)\) surjection onto a hereditarily unicoherent metric continuum. Then \(X\) is a singleton or a dendroid smooth at \(w=f(v)\), and \(K_X(y)=[w,y]\) for all \(y\in X\), including \([w,w]=\{w\}\). Moreover every restriction to a radial initial arc \([v,x]\) is monotone onto \([w,f(x)]\).

## Proof

**1. Minimal subcontinua.** For hereditarily unicoherent \(P\), each finite intersection of continuum neighborhoods of \(p\) is a continuum neighborhood of \(p\); their filtered intersection \(K_P(p)\) is a nonempty subcontinuum. The established Observation 4.1 of Charatonik–Michalik asserts
\[
\epsilon_P(p)=\{B\in C(P):K_P(p)\subseteq B\}.
\]
Indeed, containment is preserved under Hausdorff limits. Conversely, if \(B\supseteq K_P(p)\), compactness gives a finite intersection \(J\) of continuum neighborhoods of \(p\) contained in the open \(\delta\)-neighborhood of \(K_P(p)\) for any \(\delta>0\). Then \(B\cup J\) is a continuum neighborhood of \(p\) within Hausdorff distance \(\delta\) from \(B\).

In particular \(K_P(p)\in\epsilon_P(p)\). For hereditarily unicoherent domain and range, membership in \(M(\epsilon)\) implies
\[
f(K_P(p))=K_X(f(p)).
\]
The image of \(K_P(p)\) belongs to the target family and hence contains its minimal member. Conversely commutation gives a member \(B\) of the source family with \(f(B)=K_X(f(p))\); since \(B\supseteq K_P(p)\), the reverse inclusion follows. This is the needed direction of Observation 4.3.

**2. Radial computation.** Write \(F\) as the cone over a perfect zero-dimensional Cantor set \(E\). Any subcontinuum not containing \(v\) is contained in one arm, by projection onto \(E\). Any subcontinuum containing \(v\) and a point \((e,t)\) of an arm contains its full initial segment. Otherwise if \((e,s)\), \(0<s<t\), were missing, compactness would give a clopen neighborhood \(U\) of \(e\) and small radial interval about \(s\) whose product misses the set; the portion above \(s\) on arms in \(U\) would be a nonempty clopen subset missing \(v\). Consequently all joining arcs are contained in every subcontinuum containing their endpoints, and \(F\) is hereditarily unicoherent.

Every continuum neighborhood of a nonvertex \(x\) meets another arm and contains \([v,x]\). Conversely initial segments with heights slightly greater than the height of \(x\) (height 1 at endpoints) on shrinking clopen collections of neighboring arms give continuum neighborhoods approximating \([v,x]\). At \(v\), truncated full fans give arbitrarily small continuum neighborhoods. Thus \(K_F(x)=[v,x]\), as in the source Proposition 4.5. We obtain
\[
K_X(f(x))=f([v,x]).
\tag{1}
\]
The radial segment map is continuous in the cone model, so the right-hand side of (1) is Hausdorff-continuous. Since the surjection \(f\) is a quotient map by compactness, \(K_X:X\to C(X)\) is continuous.

**3. Prefix-image argument.** Fix \(x\ne v\) and parameterize \([v,x]\) from \(v\) to \(x\) by \(\lambda:[0,1]\to[v,x]\). Put \(\gamma=f\circ\lambda\), \(P_t=\gamma([0,t])\). By (1), \(K_X(\gamma(t))=P_t\). For \(p\in P_1\), let \(a(p)=\min\{t:\gamma(t)=p\}\). Distinct points have distinct first hitting times. If \(a(p)<a(q)\) then
\[
K_X(p)=P_{a(p)}\subsetneq P_{a(q)}=K_X(q),
\]
strict because \(q\) is missing from the first set.

Choose a dense sequence \((z_i)\) of \(X\) and define
\[
W(A)=\sum_{i\ge1}2^{-i}\bigl(1-d_X(z_i,A)/(1+\operatorname{diam} X)\bigr).
\]
The Hausdorff Lipschitz bound for distance and uniform convergence give continuity, and if \(A\subsetneq B\) then \(W(A)<W(B)\) by choosing \(z_i\) sufficiently close to a point of \(B\setminus A\). Thus \(h(p)=W(K_X(p))\) is a continuous injection of \(P_1\) into \(\mathbb R\). Compactness and connectedness show \(h\) is a homeomorphism onto a compact interval or singleton. Since \(h(\gamma(t))=W(P_t)\) is nondecreasing, \(h(w)\) and \(h(f(x))\) are the minimum and maximum. If they coincide the image is \(\{w\}\); otherwise \(P_1\) is an arc with endpoints \(w,f(x)\), and \(\gamma\) is monotone since its fibers are those of the nondecreasing function \(h\circ\gamma\). Equation (1) identifies \(K_X(f(x))=P_1\). The vertex case gives \(K_X(w)=\{w\}\) directly.

**4. All targets.** Every point has an arc joining it to \(w\), allowing a singleton at \(w\). Two such arcs intersect in a connected common initial segment by hereditary unicoherence. Their tails after the common terminal point, or a subarc when one is contained in the other, give arcs between arbitrary distinct points. Hereditary unicoherence implies uniqueness, so \(X\) is a dendroid unless a singleton. The established identity becomes \(K_X(y)=[w,y]\); continuity of \(K_X\) is exactly smoothness at \(w\). This proves the theorem.

## Related Work and Scope

Observation 4.1, the necessary direction of Observation 4.3, Proposition 4.5, and the already established converse implication in Theorem 4.21 are credited to the original paper. The nested-prefix argument deduces the arc structure without assuming the target is already a dendroid. The earlier [Charatonik–Charatonik 1989 paper](https://doi.org/10.1016/S0166-8641(89)80005-7) classifies images under different mapping classes. Maćkowiak's 1973 Corollary 2.10, restated as Theorem B in [Charatonik 1984, p. 165](https://doi.org/10.4064/fm-124-2-163-168), concerns radial monotonicity for maps between dendroids. It does not derive the dendroid structure and \(K_X\)-identity from \(M(\epsilon)\) and hereditary unicoherence. No separate questions are claimed.

The proof, exact numbered question and accessible related literature were independently reviewed. The exact publisher indexed formulas are available; the full primary PDF was unavailable directly. Priority assessment is scoped to the sources checked.
