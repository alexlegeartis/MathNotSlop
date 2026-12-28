# Continuum Many Types of Anchored Hyperspaces (2018)

## Question and theorem

For a compact connected metric space \(X\) and \(p\in X\), let \(C(p,X)\) be the space of its nonempty compact connected subsets containing \(p\), with the Hausdorff topology. Set \(\mathcal K(X)=\{C(p,X):p\in X\}\), and identify two of its elements when they are homeomorphic.

[Question 4.2, p. 12, in the authors' 2019 manuscript](https://arxiv.org/pdf/1905.00564v1#page=12) of Corona-Vázquez, Quiñones-Estrella, Sánchez-Martínez and Villanueva's *Hyperspaces C(p,X) of finite graphs* ([journal publication 2018](https://doi.org/10.1016/j.topol.2018.08.007)) asks whether the number of these homeomorphism types can equal \(2^{\aleph_0}\).

For a space \(Z\) and \(A\in Z\) define the intrinsic invariant
\[
\kappa_Z(A)=\sup\{d\in\mathbb N_0:\text{every neighborhood of }A
 \text{ contains an embedded }[0,1]^d\}.
\]
In particular if one neighborhood embeds into \(\mathbb R^d\), while every neighborhood contains a \(d\)-cube, then this invariant equals \(d\), by invariance of dimension. In the proof it also equals the local covering dimension, \(\inf_{U\ni A}\dim U\), for open neighborhoods \(U\).

**Theorem.** There is a compact connected metric space \(X\) with distinct points \(p_b\), indexed by \(b\in\{0,1\}^{\mathbb N}\), such that the finite values of \(\kappa_{C(p_b,X)}\) are exactly
\[
 \left\{1+\sum_{i=1}^j(1+b_i):j=0,1,\ldots\right\}.
\]
Hence the anchored hyperspaces are pairwise nonhomeomorphic, and the number of types is exactly \(2^{\aleph_0}\).

## Construction

Let \(B=\{0,1\}^{\mathbb N}\) with its compact product topology and \(s_j=2^{-j}\) for \(j\ge1\). Take the planar comb \(T\) consisting of the trunk \([0,1]\times\{0\}\) and all teeth \(\{s_j\}\times[-s_j,s_j]\). Its teeth tend uniformly to \(o=(0,0)\), so it is compact. For \(b\in B\) let \(T_b\) have the whole trunk, all upward teeth, and the downward tooth at \(s_j\) precisely when \(b_j=1\).

The set \(Y=\{(b,z)\in B\times T:z\in T_b\}\) is closed: any missing point is strictly below the base of a tooth with the corresponding bit zero, and this condition persists in a product neighborhood. Collapse \(B\times\{o\}\) to one point \(v\), giving a compact metrizable quotient \(X_0\). Its copies of the \(T_b\) meet only at \(v\), and every point joins \(v\) within its own copy.

To \(X_0\) attach at \(v\) the compact null family of auxiliary arcs
\[
 H=\bigcup_{k\ge1}E_k,\qquad E_k=\{te_k:0\le t\le2^{-k}\}\subset\ell^2,
\]
by identifying \(0\) with \(v\). The resulting wedge \(X\) is compact, metrizable and path connected. Choose a compatible wedge metric with each \(E_k\) of length \(2^{-k}\). Let \(p_b\) correspond to the trunk endpoint \((b,(1,0))\).

## Finite local dimensions

Fix \(b\), and put \(Z_b=C(p_b,X)\). If \(A\in Z_b\) misses \(v\), then \(A\) lies in the copy of \(T_b\setminus\{o\}\): the two spaces \(X_0\setminus\{v\}\) and \(H\setminus\{0\}\) are relatively clopen in \(X\setminus\{v\}\), and projection on the first to the totally disconnected space \(B\) must send the connected \(A\) to \(\{b\}\).

In the comb, \(A\) consists of a trunk interval \([t,1]\times\{0\}\), with \(t>0\), and initial segments of those teeth based at \(s_i\ge t\). Indeed, removing any interior point on the unique polygonal connecting path separates its two endpoints in the comb. Connectedness gives every intermediate point and compactness gives the minimum \(t\). Conversely, all these choices describe anchored continua. Only finitely many teeth can occur because \(t>0\).

Set \(s_0=1\), and let \(s_{j+1}<t\le s_j\). Write \(D_j=1+\sum_{i=1}^j(1+b_i)\). Choose \(s_{j+1}<a<t\). Extend the first planar coordinate to a continuous function \(\chi:X\to[0,1]\) equal to zero on the apex and auxiliary arcs. The anchored continua wholly contained in \(\chi^{-1}((a,1])\) form an open neighborhood of \(A\).

The anchored continua in the fixed truncated comb \(\chi\ge a\) are parametrized by a compact subset \(P\subset\mathbb R^{D_j}\). Its coordinates are \(u\in[a,1]\) for the trunk starting point and lengths \(h_{i,\sigma}\in[0,s_i]\) for each present tooth with \(i\le j\), with \(h_{i,\sigma}=0\) when \(u>s_i\). These constraints are closed. The tuple represents the trunk \([u,1]\) together with the initial tooth segments of those lengths at \(s_i\ge u\); when \(u>s_i\) the tooth and base are entirely omitted.

This is Hausdorff-continuous. The only possible transition is \(u=s_i\); approaching with \(u'>s_i\) forces that tooth length to be zero, and the missing base is within \(|u'-s_i|\) of the approaching trunk. A positive limiting length requires \(u'\le s_i\) eventually. Since the number of teeth is finite and the compact planar comb's topology agrees with its topology in \(X\), this verifies continuity. The parametrization is bijective by the preceding characterization, hence a homeomorphism by compactness. The specified open neighborhood embeds into \(\mathbb R^{D_j}\), proving the upper bound on the local dimensions.

Conversely, an arbitrary neighborhood \(W\) of \(A\) contains a \(D_j\)-cube. Move the trunk endpoint slightly to the left of \(t\), keeping it above \(a\); for \(j\ge1\) it is then strictly below \(s_j\). Vary this endpoint over a small nondegenerate closed interval there, and vary each tooth length independently over a small nondegenerate closed interval near its value in \([0,s_i]\), one-sided at either endpoint. All the teeth are available throughout the product interval. By continuity the intervals may be chosen so small and close to the given coordinates that the entire product maps into \(W\). The parametrization embeds this product, a \(D_j\)-cube. The argument includes \(t=s_j\) and \(t=1\), the latter with no tooth coordinates.

Thus \(\kappa_{Z_b}(A)=D_j\), also the local covering dimension (compact cubes are closed in neighborhoods). All \(D_j\) occur, by taking a trunk interval with \(s_{j+1}<t\le s_j\).

## Infinite local dimensions

If \(v\in A\in Z_b\), take any neighborhood \(W\) and choose \(\varepsilon>0\) for which the Hausdorff \(\varepsilon\)-ball about \(A\) is contained in \(W\). For any \(N\ge1\), choose distinct auxiliary arcs \(E_{k_i}\), \(1\le i\le N\), with diameters below \(\varepsilon\). Collapse each chosen arc to \(v\) while taking the identity elsewhere. The resulting retraction \(r\) is continuous by finite closed-set pasting: the complement of the union of the chosen punctured arcs and the finitely many chosen closed arcs are closed and cover \(X\).

Vary \(0\le\ell_i\le2^{-k_i}\) independently and form
\[
 A_{\boldsymbol\ell}=r(A)\cup\bigcup_{i=1}^N\{te_{k_i}:0\le t\le\ell_i\}.
\]
These are anchored continua containing \(v\), unchanged from \(A\) off the selected arcs. Every removed or added point is within \(\varepsilon\) of \(v\), which belongs to both sets, so \(A_{\boldsymbol\ell}\in W\). The continuous map from the product of the length intervals is injective, since every selected length is recoverable from the resulting set. This embeds an \(N\)-cube into \(W\). Arbitrary \(N\) proves infinite local dimension in both senses at \(A\).

## Related Work

The increasing finite-dimension spectrum of \(Z_b\) is exactly \(D_0,D_1,\ldots\). Its consecutive gaps \(D_j-D_{j-1}=1+b_j\) determine every bit. Since a homeomorphism preserves the spectrum, \(Z_b\cong Z_c\) implies \(b=c\). There are continuum many binary sequences, and at most continuum many anchored hyperspaces of any compact metric space. This gives the desired equality.

[Pellicer-Covarrubias (2003)](https://topology.nipissingu.ca/tp/reprints/v27/tp27121.pdf) investigated anchored hyperspaces, and [Pellicer-Covarrubias (2007)](https://doi.org/10.1016/j.topol.2004.12.011) established the relation between cells in them and branching cores. The question's own authors used cells to distinguish finite-graph hyperspaces and already gave a comb with countably many types. The new feature here is the exact encoding of the unrestricted binary sequence by local-dimension gaps and the elimination of extra finite dimensions at sets meeting the apex.

OpenAI Dot developed the construction and proof. A separate OpenAI researcher independently checked the proof, exact author-manuscript scope and scoped priority. The 2018 publisher PDF was inaccessible, so the exact question is cited in the verified authors' 2019 manuscript. No exhaustive priority or kernel formalization is claimed.
