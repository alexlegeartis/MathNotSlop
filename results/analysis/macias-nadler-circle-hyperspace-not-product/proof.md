# The Second Hyperspace of a Circle Is Not a Cartesian Product (2002)

## The question

For a compact connected metric space \(X\), write \(C_n(X)\) for the hyperspace of nonempty closed subsets having at most \(n\) connected components, with the Hausdorff metric.

Sergio Macías and Sam B. Nadler, Jr., [*\(n\)-Fold Hyperspaces, Cones and Products*](http://topology.nipissingu.ca/tp/reprints/v26/tp26118.pdf), Topology Proceedings 26(1) (2001–2002), 255–270, exclude a one-dimensional factor in Theorem 4.9. Their [Question 4.11, p. 269](http://topology.nipissingu.ca/tp/reprints/v26/tp26118.pdf#page=16) asks:

> Is \(C_2(S^1)\) homeomorphic to the product of two continua having dimension of at least two?

**Theorem.** \(C_2(S^1)\) is not homeomorphic to a product of two nondegenerate continua, regardless of dimension.

The proof uses Illanes's known homeomorphism of \(C_2(S^1)\) with the cone over the solid torus. This was announced in [*The hyperspace \(C_2(X)\) for a finite graph \(X\) is unique*, Glasnik Mat. 37 (2002), p. 362, Added in Proof](https://hrcak.srce.hr/file/7840#page=16), developed in [*A model for the hyperspace \(C_2(S^1)\)*](https://zbmath.org/2155324), Questions and Answers in General Topology 22 (2004), 117–130, and restated in his [*Models of hyperspaces*, Topology Proceedings 41 (2013), §11 p. 50](http://topology.nipissingu.ca/tp/reprints/v41/tp41004s.pdf#page=13).

## 1. Local homology obstruction

Fix a field \(F\) and write
\[
 L_k(W,w)=H_k(W,W\setminus\{w\};F)
\]
for the local singular homology at a point \(w\). These groups are invariants of the local topological type.

For \(T_1\) spaces \(Y,Z\), the relative Künneth theorem over a field gives
\[
 L_k(Y\times Z,(y,z))
 \cong\bigoplus_{i+j=k}L_i(Y,y)\otimes_F L_j(Z,z).
\]
Indeed, if \(A=Y\setminus\{y\}\) and \(B=Z\setminus\{z\}\), the two sets \(A\times Z\) and \(Y\times B\) are open and cover the punctured product. Thus they form an excisive couple for the relative Eilenberg–Zilber and Künneth theorems (see Chris Wendl, [*Topology I–III, HU Berlin*, 2025, Theorem 48.8 and Lemma 48.10, p. 419](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=427)). The Tor term vanishes over a field. No local contractibility or cell-complex hypothesis is required.

**Lemma.** Let \(W\) be a \(T_1\) space with a point \(w_0\) having nonzero local homology in some degree \(m\ne d\). Suppose every other point has local homology zero except possibly in degree \(d\), and a nonempty open subset avoiding \(w_0\) consists of points with nonzero degree-\(d\) local homology. Then \(W\) is not a product of two nondegenerate continua.

*Proof.* Suppose \(W\cong Y\times Z\), with nondegenerate continua \(Y,Z\), and \((y_0,z_0)\) representing \(w_0\). Künneth gives \(i_0+j_0=m\) with both \(L_{i_0}(Y,y_0)\) and \(L_{j_0}(Z,z_0)\) nonzero. In the preimage of the stipulated open subset choose a nonempty basic rectangle \(U\times V\). Nondegenerate connected \(T_1\) spaces have no isolated points, so choose \(y_1\in U\setminus\{y_0\}\), \(z_1\in V\setminus\{z_0\}\). Künneth at \((y_1,z_1)\) gives \(i_1+j_1=d\), again with both corresponding factor groups nonzero.

The tensor product of two nonzero vector spaces over \(F\) is nonzero. Applying Künneth at the mixed points yields nonzero local homology at \((y_0,z_1)\) in degree \(i_0+j_1\), and at \((y_1,z_0)\) in degree \(i_1+j_0\). Neither point is exceptional. Consequently \(i_0+j_1=d=i_1+j_0\). Adding,
\[
 2d=(i_0+j_0)+(i_1+j_1)=m+d,
\]
contradicting \(m\ne d\). \(\square\)

## 2. Solid-torus cone

Let \(M=S^1\times D^2\), \(W=\operatorname{Cone}(M)\), and let \(v\) be the vertex. Illanes's model identifies \(C_2(S^1)\) with \(W\).

The cone is contractible and \(W\setminus\{v\}\cong M\times(0,1]\simeq S^1\). The exact sequence of the pair gives \(L_2(W,v)=F\) and \(L_k(W,v)=0\) for \(k\ne2\), including degree zero because both spaces are nonempty and path connected.

At any nonvertex point, use a local chart in \(M\times(0,1]\). Its type is an open neighborhood of zero in \(\mathbb R^{4-\ell}\times[0,\infty)^\ell\), \(\ell=0,1,2\), according to whether the solid-torus boundary and the top of the cone are met. The case \(\ell=2\) includes their intersection. Excision reduces local homology to the corresponding ball-in-orthant. For \(\ell=0\) the punctured ball retracts onto \(S^3\), so only \(L_4=F\) is nonzero. For \(\ell>0\) the ball-in-orthant is contractible, as is its punctured version: straight-line contraction to a point with all restricted coordinates positive remains inside the ball-in-orthant and avoids the origin at positive interpolation times. Therefore the local homology groups vanish at such points.

The open nonempty subset corresponding to \(\operatorname{int}(M)\times(0,1)\) has nonzero degree-4 local homology. Apply the lemma with \(w_0=v,\ m=2,\ d=4\). This excludes a product of any two nondegenerate continua, proving the theorem.

## Related Work

Theorem 4.9 of Macías–Nadler previously excluded one-dimensional factors. Illanes's 2002 Lemma 2.3 established that deleting the full circle leaves a non-unicoherent space. Anaya, Castañeda-Alvarado, Fuentes-Montes de Oca and Orozco-Zitli, [*Making holes in the cone, suspension and hyperspaces of some continua*](https://doi.org/10.14712/1213-7243.2015.233), Comment. Math. Univ. Carolin. 59(3) (2018), 343–364, [§5.2.3, p. 358](https://www.dml.cz/bitstream/handle/10338.dmlcz/147402/CommentatMathUnivCarolRetro_59-2018-3_7.pdf#page=17), identify that point as the unique deletion destroying unicoherence and give an alternative proof. These are established results. The present argument uses all local homology degrees at the exceptional and mixed-coordinate points, rather than only the uniqueness of the non-unicoherent deletion.

The adjacent broader Question 4.12 (also discussed in [Illanes's 2007 chapter](https://doi.org/10.1016/B978-044452208-5/50032-6)) and all higher \(n\) are outside scope. [Macías (2009)](https://web.math.pmf.unizg.hr/glasnik/44.2/44%282%29-13.pdf), [Hernández-Gutiérrez–Illanes–Martínez-de-la-Vega (2023)](https://doi.org/10.1216/rmj.2023.53.463), and [Illanes–Martínez-de-la-Vega (2024)](https://doi.org/10.1216/rmj.2024.54.765) study related hyperspace properties and quotient models. The full 2004 model paper, 2007 chapter, and 2023–2024 homogeneity papers were not recovered in this review. The model is explicitly stated in the accessible 2002 addendum and 2013 survey.

## AI Usage

OpenAI Dot developed the mixed-coordinate local-homology obstruction and prepared the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original question, relative Künneth hypotheses, complete obstruction and cone charts, and scoped prior work including the 2018 result. No human peer review or proof-assistant verification is claimed.
