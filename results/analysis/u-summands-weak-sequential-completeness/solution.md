# The sharp weak sequential completeness bound for \(u\)-summands (2010)

**Alexey Kravatskiy**

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original question

O. F. K. Kalenda, H. Pfitzner, and J. Spurný, *On quantification of weak sequential completeness*, [arXiv:1011.6553v1, submitted 30 November 2010](https://arxiv.org/abs/1011.6553), J. Funct. Anal. 260 (2011), 2986–2996, [journal DOI](https://doi.org/10.1016/j.jfa.2011.02.006). At the end of §5, [p. 9 of the preprint](https://arxiv.org/pdf/1011.6553v1#page=9), they ask whether their inequality (1) holds for a Banach space \(X\) which has a projection \(P:X^{**}\to X\) with \(\|I-2P\|=1\). Their wording, after the definition of a \(u\)-summand, is:
> Does (1) hold for \(X\) for some \(C>0\)?

For a bounded sequence \((x_k)\) in \(X\), their \(\operatorname{clust}_{X^{**}}(x_k)\) is the set of its weak*-cluster points in the canonical bidual, equivalently the intersection of the weak*-closures of its tails. They write \(\delta(x_k)\) for its norm diameter and \(\widehat d(\operatorname{clust}_{X^{**}}(x_k),X)\) for the supremum of the distances to \(X\). The requested estimate is \(\widehat d\le C\delta\). They prove \(C=1/2\) under \(L\)-embeddedness in Theorem 1(6); here the same sharp constant holds for all the \(u\)-summands asked about.

## Theorem and proof

**Theorem.** Under the stated \(u\)-summand hypothesis, for every bounded \((x_k)\subset X\),
\[
 2\sup_{z\in\operatorname{clust}_{X^{**}}(x_k)} d(z,X)
 \le \operatorname{diam}\bigl(\operatorname{clust}_{X^{**}}(x_k)\bigr).
\]

Identify \(X\subset X^{**}\). Put \(J=2P-I\); this norm-one involution is an onto isometry, acts as identity on \(X\), and acts as minus identity on \(\ker P\). Fix \(z\) in the cluster set and put \(s=z-Pz\), \(y_k=x_k-Pz\). Then \(Js=-s\) and \(s\) is a weak*-cluster point of \((y_k)\), whose cluster diameter is still \(\delta=\delta(x_k)\). Since \(I-P=(I-J)/2\) is contractive, for every \(x\in X\) we have \(\|z-x\|\ge\|(I-P)(z-x)\|=\|s\|\); equality holds at \(x=Pz\). Thus \(d(z,X)=\|s\|\).

It remains to show that \(2\|s\|\le\delta\). Assume \(s\ne0\) and fix \(0<r<\|s\|\). In the weak*-compact unit ball \(B_{X^*}\), let
\[
 D_+=\{f:\operatorname{Re}s(f)>r\},\qquad D_-=\{f:\operatorname{Re}s(f)<-r\}.
\]
Both are nonempty (choose a scalar phase and use the norm of \(s\)). They have the same weak*-closure \(K\). Indeed, write \(\widehat f\in X^{***}\) for the canonical image of \(f\in D_+\). The unit-ball functional \(J^*\widehat f\) restricts to \(f\) on \(X\), because \(J\) fixes \(X\), and
\[
 (J^*\widehat f)(s)=\widehat f(Js)=-s(f).
\]
Goldstine for \(X^*\) gives a net in \(B_{X^*}\) converging to \(J^*\widehat f\) on all of \(X^{**}\). It is eventually in \(D_-\), since convergence tests \(s\), and it converges to \(f\) for \(\sigma(X^*,X)\), since the limiting functional restricts to \(f\) on \(X\). This proves \(D_+\subset\overline{D_-}^{w^*}\); the same argument with signs exchanged proves the reverse inclusion of the closures. Thus \(K\) is nonempty compact Hausdorff and both \(D_+\) and \(D_-\) are dense in \(K\). Neither set individually need be weak*-open.

For every \(f\in K\), the scalar tail oscillation of \(\operatorname{Re}f(y_k)\) is at most \(\delta\). In fact a subsequence realizing the scalar \(\limsup\) and one realizing the scalar \(\liminf\) each has a weak*-cluster point by Banach–Alaoglu; the two resulting evaluations differ by at most the norm distance of those points (times \(\|f\|\le1\)). This argument for real parts is also valid over the complex field. For \(\varepsilon>0\), the countably many sets
\[
 F_{m,q}=\{f\in K:\ q\le \operatorname{Re}f(y_k)\le q+\delta+\varepsilon
                         \ \text{for all }k\ge m\},\qquad m\in\mathbb N,\ q\in\mathbb Q,
\]
are closed in \(K\) and cover it: each scalar sequence is eventually in an interval of width less than \(\delta+\varepsilon\), which can be slightly translated/expanded to the indicated rational lower endpoint. Baire's theorem gives a nonempty relative open subset \(U\subset F_{m,q}\) for some \(m,q\). As \(s\) is a weak*-cluster point, \(\operatorname{Re}s(f)\) lies in \([q,q+\delta+\varepsilon]\) for every \(f\in U\). But \(U\) meets both \(D_+\) and \(D_-\), so \(2r\le\delta+\varepsilon\). Let \(r\uparrow\|s\|\) and \(\varepsilon\downarrow0\); then take the supremum over \(z\).

**Sharpness.** In \(\ell_1\), identify \(\ell_1^{**}=(\ell_\infty)^*\) with finitely additive bounded measures on \(\mathbb N\). The projection to the countably additive atomic part is an \(L\)-projection (measure norm splits additively between atomic and purely finitely additive parts); hence \(2P-I\) is isometric. For the standard unit sequence \(e_k\), free-ultrafilter cluster points are norm-one probability measures with no atoms at any integer, so each has distance \(1\) from \(\ell_1\). Distinct such clusters on disjoint infinite supports have mutual distance \(2\), and no mutual distance can exceed \(2\). Thus \(\widehat d=1,\ \delta=2\). This example and sharpness for the narrower \(L\)-embedded result are already recorded in KPS, Remark 2(c).

**Consequence for KPS Example 4.** Their concluding conjecture that their explicit norm-one-complemented example is not a \(u\)-summand follows from the theorem and Example 4. In fact it cannot be equivalently renormed to be such a summand: the property of admitting some finite constant in (1) is unchanged by equivalent norms (cluster sets are setwise unchanged and the two norm quantities are comparable). This is a consequence of the exact theorem, not a separate new counterexample.

## Related Work

* G. Godefroy, [*Parties admissibles d’un espace de Banach. Applications*](https://www.numdam.org/item/ASENS_1983_4_16_1_109_0/), Ann. Sci. Éc. Norm. Supér. (4) 16 (1983), 109–122, [Theorem 9 and Proposition 10, pp. 114–115](https://www.numdam.org/item/10.24033/asens.1442.pdf#page=7), already prove ordinary weak sequential completeness when an isometric reflection fixes exactly \(X\). Their admissible-set geometry is the qualitative predecessor. The counting of fixed-width tail intervals on the two-sided weak*-closure above gives a bound for arbitrary bounded sequences (not only the case \(\delta=0\)).
* T. A. Abrahamsen, [*Strict u-ideals and u-summands in Banach spaces*](https://tidsskrift.dk/math/article/view/17108), Math. Scand. 115 (2014), [Theorem 5.2](https://home.uia.no/trondaa/artikler/a2-gamma.pdf#page=8), recalls the qualitative implication using Godefroy and proves a qualitative equivalence under \(u\)-embeddedness. That theorem does not give the quantitative inequality or a constant. For the \(L\)-embedded factor \(1/2\), see KPS Theorem 1(6) and their citation of Godefroy–Kalton–Li for the earlier estimate.
* [Chen–Ruan, Banach J. Math. Anal. 20 (2026), article 3](https://doi.org/10.1007/s43037-025-00466-x), published online 2025, cites KPS and studies quantitative basis properties, not the general \(u\)-summand question. [Silber, Results Math. 81 (2026), 111](https://doi.org/10.1007/s00025-026-02671-y) derives qualitative weak sequential completeness from a super weak compactness condition, with a different hypothesis. [Braga–Gartland–Lancien–Motakis–Pernecká–Schlumprecht, arXiv:2610.08616v1](https://arxiv.org/abs/2610.08616) uses bidual geometry to test when Lipschitz-free spaces are \(L\)-embedded, not to give bounds for every \(u\)-summand. The present theorem does not assert \(u\)-summand status for any additional Lipschitz-free space.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the main proof. OpenAI Dot prepared this exposition.

## AI Reviewers

A separate OpenAI Dot pass checked the exact question, the reflection and Goldstine argument, and the Baire estimate. There is no Lean formalization.
