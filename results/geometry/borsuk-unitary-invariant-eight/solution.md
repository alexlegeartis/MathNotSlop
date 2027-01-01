# Borsuk covers for unitary-invariant sets in eight dimensions (1933)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 6 December 2026; revised 1 January 2027.

We prove that every bounded subset of positive diameter of the real space of traceless Hermitian three-by-three matrices, invariant under unitary conjugation, has a partition into nine or fewer sets of strictly smaller diameter. For the complex projector plane, whose Borsuk number was already determined to be nine, we prove uniqueness of its diametrical completion. We give nine compact pieces of squared diameter at most \(2-1/3200\) covering this completion, and show that its Borsuk number is exactly nine. The same estimate gives a nine-piece smaller-diameter partition for every superset of the whole projector plane in this space with squared diameter at most \(2+1/10000\). These are restricted results for Borsuk's 1933 question.

## The restricted question and the earlier results

Karol Borsuk's partition question [1, p. 190] asks whether a bounded set of positive diameter in Euclidean \(d\)-space can be covered by \(d+1\) sets of smaller diameter. Covers and partitions give the same number \(b(S)\), since one can successively remove overlaps. In 2026 OpenAI [2, Theorem 1.1] exhibited a compact counterexample in dimension nine, using the rank-one real projectors on \(\mathbb R^4\). It does not settle the question in dimension eight.

Let \(V=\{A\in\mathbb C^{3\times3}:A=A^*,\operatorname{tr}A=0\}\) with Frobenius norm \(\|A\|^2=\sum_{i,j}|A_{ij}|^2\). Its real dimension is eight: two independent real diagonal coordinates and three independent complex off-diagonal entries. More explicitly, on the diagonal use the orthonormal directions \((1,-1,0)/\sqrt2\) and \((1,1,-2)/\sqrt6\), and use \(\sqrt2\) times the real and imaginary parts of the three upper-triangular entries as the remaining six coordinates. Put
\[
 P_u=uu^*,\quad X=\{P_u-I/3:\|u\|=1\},\qquad
 K=\{A\in V:\|A-B\|^2\le2\ \text{for all }B\in X\}.
\]
The inner product of rank-one projectors is \(\operatorname{tr}(P_uP_v)=|\langle u,v\rangle|^2\). Consequently,
\[
 \|(P_u-I/3)-(P_v-I/3)\|^2=2-2|\langle u,v\rangle|^2.
\]
Orthogonal unit vectors attain \(\sqrt2\), so \(\operatorname{diam}X=\sqrt2\).

Myeongjin Kang [9] reported the exact Borsuk number of the projector plane in October 2026, using a perturbation of the Hesse rays, with a matching lower bound. The separately archived remark R23 [3, Theorem 1, Proposition 2, Lemma 4 and Proposition 5] gives \(b(X)=9\), with an exact-integer certified nine-cap cover at overlap threshold \(21/40\). Alex Chengyu Li [4, Theorems 1.1–1.2 and Section 5] had also established \(b(X)=9\), using an analytic perturbation of a cyclic configuration at threshold \(20001/40000\), and proved the same upper bound for **each** nonscalar fixed-spectrum Hermitian orbit. His first paper and public [Lean code](https://github.com/crabsatellite/borsuk-number-complex-projective-plane/blob/df10a69de73d6096cea0226d450c7e512f9bdcf4/BorsukCP2Main.lean) preceded the first publication of this note. We accordingly do not claim firstness for a fixed orbit, the projector-plane Borsuk number, or existence of a cyclically biased nine-cap cover. We prove a single cover for any bounded union of orbits, with no restriction on the number of spectra, and the precise assertions about \(K\). Pullagurla's distinct 2026 result concerns orthogonal hyperplane projections of the real projector set in dimension nine [5]; it does not concern this completion or arbitrary unions of complex Hermitian orbits. Tolmachev proved the general estimate \(b(8)\le89\) [6, Theorem 2]; Tanaka [10, Theorem 1.1] subsequently obtained \(b(8)\le86\). These apply to unrestricted sets, unlike the nine-piece result here.

We first give a short algebraic existence proof for nine caps, with no numerical certificate. This qualitative proof uses a cubic product identity and compactness, rather than Li's explicit baseline-moment quantitative argument. For the larger explicit gap in the completion theorem we still use the \(21/40\) cap theorem of [3].

## An analytic nine-cap cover

**Lemma 1.** For some \(T>1/2\) and nine unit centers \(c_\ell\in\mathbb C^3\), the closed caps \(\{u\in\mathbb C^3:\|u\|=1,\ |\langle u,c_\ell\rangle|^2\ge T\}\) cover the complex unit sphere.

For \(z=x+iy\), \(R=|z|\), and the three cube roots of unity \(\omega_k\), write \(c_k=\operatorname{Re}(z\omega_k)\). The three values are \(x,(-x+\sqrt3y)/2,(-x-\sqrt3y)/2\). Direct multiplication, using \(R^2=x^2+y^2\), gives
\[
 \prod_{k=0}^2(R/2-c_k)=-\frac{R^3+\operatorname{Re}(z^3)}4\le0. \tag{1}
\]
Thus some \(c_k\ge R/2\). If all \(c_k\le R/2\), the left side is nonnegative, so \(\operatorname{Re}(z^3)=-R^3\). Since \(|z^3|=R^3\), this means \(z^3=-R^3\).

Take the nine unit centers
\[
 c_{jk}(r)=\frac{e_j+r\omega_k e_{j+1}}{\sqrt{1+r^2}},
 \qquad j,k\in\mathbb Z/3\mathbb Z.
\]
Here \(r>1\) will be chosen close to one. This plus-sign family is unitarily equivalent to the original note's phase-offset family: put \(\xi=-e^{i\pi/9}\), so \(\xi^3=e^{4\pi i/3}\) is a cube root of unity. The diagonal unitary with entries \(1,\xi,\xi^2\) sends the three banks to the banks with second-coordinate ratio \(r\xi\omega_k\), up to a common phase for each center and relabeling the cube roots by multiplication by \(\xi^{-3}\) in the wraparound bank. Thus either family has exactly the same cover thresholds. For a unit vector \(u\), put \(a_j=|u_j|\) and \(z_j=u_j\overline{u_{j+1}}\). The squared overlap multiplied by \(1+r^2\) equals
\[
 N_{jk}(r,u)=a_j^2+r^2a_{j+1}^2+2r\operatorname{Re}(z_j\omega_k).
\]
In each bank (the three centers with fixed \(j\)), (1) gives a \(k\) for which \(N_{jk}\ge a_j^2+r^2a_{j+1}^2+ra_ja_{j+1}\).

At \(r=1\), suppose every overlap is at most \(1/2\). As \(\sum_j a_j^2=1\), the bank bounds give \(a_ja_{j+1}\le a_{j+2}^2\) for all \(j\). If one amplitude is zero, the product of the other two is zero, so \(u\) is on a coordinate axis. If they are all positive, take the smallest amplitude \(a\) and the other two \(b,c\). Then \(a^2\le bc\le a^2\), forcing \(a=b=c\), hence all are \(1/\sqrt3\). The assumption on the overlaps now forces \(\operatorname{Re}(z_j\omega_k)\le |z_j|/2\) for all \(j,k\). By (1), every \(z_j^3=-|z_j|^3<0\), a real number. Their product is negative, but
\[
 z_0z_1z_2=|u_0u_1u_2|^2>0,
\]
a contradiction. The only possible exceptions at \(r=1\) are the coordinate axes.

We next show that they disappear under a small positive bias, uniformly in a neighborhood of each axis. Write \(A=a_i,\ x=a_{i-1},\ y=a_{i+1}\), and assume \(x+y<1/10\). Then \(A^2+x^2+y^2=1\) gives \(A>1/2\). For \(1<r\le2\), choose a center attaining at least the displayed lower bound in each of the incoming and outgoing banks. If both overlaps were at most \(1/2\), their numerators would sum to at most \(1+r^2\), but their sum is at least
\[
 (1+r^2)A^2+x^2+r^2y^2+rA(x+y).
\]
If \(x+y=0\), then \(A=1\) and the incoming bank alone has overlap \(r^2/(1+r^2)>1/2\). Otherwise \(x^2+y^2<(x+y)/10\), while \(rA\ge(1+r^2)/10\), because \(r\ge1,\ A\ge1/2,\ 1+r^2\le5\). Subtracting \(1+r^2\) from the displayed bound leaves a strictly positive quantity. This is again impossible.

Outside the three neighborhoods \(a_{i-1}+a_{i+1}<1/10\), use compactness. Consider all pairs \((r,u)\) with \(1\le r\le2\), \(u\) a unit vector outside those neighborhoods, and every \(N_{jk}(r,u)\le(1+r^2)/2\). This set is compact, and its projection to the \(r\)-axis is closed and does not contain \(1\), by the argument at \(r=1\). Choose \(r\in(1,2)\) sufficiently close to \(1\) outside that projection. The preceding near-axis argument excludes the remaining possible exceptions. Hence for this fixed \(r\) every unit vector has some overlap strictly larger than \(1/2\). The minimum over the compact unit sphere of the maximum of the nine continuous squared overlaps is therefore a number \(T>1/2\). The nine closed caps at threshold \(T\) cover the sphere and thus the space of complex lines.

For use below, if unit vectors \(u,v\) have squared overlaps at least \(T>1/2\) with the same unit center \(c\), decompose
\[
 u=\alpha c+u',\quad v=\beta c+v',\qquad u',v'\perp c.
\]
Then \(|\alpha\beta|\ge T\), \(\|u'\|\|v'\|\le1-T\) and the triangle and Cauchy–Schwarz inequalities give
\[
 |\langle u,v\rangle|\ge2T-1>0. \tag{2}
\]
In particular no cap contains orthogonal lines, and at threshold \(21/40\) the squared overlap of any two vectors in a cap is at least \(1/400\). This inequality is also the elementary cap lemma of [3, Lemma 4].

## Invariant sets

**Theorem 1.** If \(S\subset V\) is bounded, has positive diameter \(D\), and is invariant under unitary conjugation, then \(b(S)\le9\).

To show why the cap construction works across different spectra, we use an explicit trace inequality. Let \(A=\sum_i a_iP_{u_i}\) and \(B=\sum_j b_jP_{v_j}\), with \((u_i),(v_j)\) orthonormal bases and both spectra in decreasing order, indexed \(0,1,2\). Put \(w_{ij}=|\langle u_i,v_j\rangle|^2\). Parseval's identity on either basis makes this matrix doubly stochastic. The trace pairing and the distance satisfy
\[
 L=\operatorname{tr}(AB)=\sum_{ij}a_i b_j w_{ij},\quad
 \|A-B\|^2=\sum_i a_i^2+\sum_j b_j^2-2L.
\]
The reverse pairing is \(L_0=a_0b_2+a_1b_1+a_2b_0\). Using the row and column sums of \(w\), one has exactly
\[
\begin{split}
 L-L_0={}&(a_0-a_1)(b_0-b_1)w_{00}\\
 &+(a_0-a_1)(b_1-b_2)(w_{00}+w_{01})\\
 &+(a_1-a_2)(b_0-b_1)(w_{00}+w_{10})\\
 &+(a_1-a_2)(b_1-b_2)w_{22}.
\end{split} \tag{3}
\]
This follows by writing each spectrum as its minimum plus its two nonnegative prefix increments; the constant and single-increment contributions cancel against the reverse pairing. The equal-spectrum specialization is already in Li [4, Section 5]. All four terms are nonnegative. When equality holds, if \(a_0>a_1\) and \(b_0>b_2\), the first or second term forces \(w_{00}=0\). By symmetry the same conclusion holds if instead the top eigenvalue of \(B\) is simple and \(A\) is nonscalar. Negating and reversing both spectra gives the corresponding statement for bottom eigenlines, with \(w_{22}=0\). This proves the diameter-pair orthogonality that is needed without differentiating matrix orbits.

Write a traceless sorted spectrum as \((z+y,-2y,-z+y)\), where \(z\ge0\), \(3|y|\le z\). Its squared norm is \(2z^2+6y^2\). The largest squared distance between two complete orbits with parameters \((z,y)\), \((z',y')\) is attained at the reverse pairing, and equals
\[
 2(z+z')^2+6(y-y')^2. \tag{4}
\]
In particular the internal squared diameter of an orbit is \(8z^2\). These maxima are available in \(S\) because changing the orthonormal eigenbasis is unitary conjugation. We may replace \(S\) by its compact closure of the same diameter, which is invariant since each conjugation map is continuous. A diameter pair cannot involve the zero matrix: for every nonzero spectrum, \(2z^2+6y^2<8z^2\). Every such pair must also realize equality in (3), since the reversed pairing is available in \(S\).

At most one distinct spectrum can have internal squared diameter \(D^2\). Indeed, two such spectra have the same \(z\), and (4) would give a distance greater than \(D^2\) if their \(y\)'s differ. In a pair with both top eigenvalues repeated one has \(3y=-z,\ 3y'=-z'\). If \(z<z'\), (4) becomes \(\frac83(z^2+zz'+z'^2)<8z'^2\), so the pair cannot be diametral. The same reasoning with \(3y=z,\ 3y'=z'\) applies to a pair with both bottom eigenvalues repeated. Thus any diametral pair of the first kind has both endpoints in a single spectrum of internal diameter \(D\); the same is true of the second kind. The two kinds cannot occur simultaneously, since the spectrum with internal diameter \(D\) is unique and no nonzero traceless spectrum repeats both ends.

Choose top eigenlines if no diameter pair has both tops repeated; otherwise choose bottom eigenlines. Equation (3) and its reversed version show that for every diameter pair all selected lines at one endpoint are orthogonal to all selected lines at the other. For each of the nine analytic caps form the set of matrices admitting an orthonormal ordered spectral frame with its selected line in that cap. These sets cover the compact closure. They are compact: sorted eigenvalue triples are bounded by the squared matrix norm, unitary frames are compact, the cap and membership conditions on the frame and matrix are closed, and sending the spectral data to the matrix is continuous. No such piece contains a diameter pair by (2). The squared distance attains a maximum on the product of each nonempty compact piece with itself, so the maximum is strictly less than \(D^2\). Intersect with the original \(S\) and assign each point to the first piece containing it. This proves Theorem 1.

## The completion of the projector plane

A set is diametrically complete if it is maximal under inclusion among sets of its diameter.

**Theorem 2.** The set \(K\) has diameter \(\sqrt2\) and is the unique diametrically complete subset of \(V\) of that diameter containing \(X\). It has a cover by nine compact sets of squared diameter at most \(2-1/3200\), so \(b(K)=9\). Every \(S\) with \(X\subseteq S\subseteq V\) and \(\operatorname{diam}(S)^2\le 2+1/10000\) has \(b(S)\le9\).

For a sorted spectrum \(a=(a_0,a_1,a_2)\) with squared norm \(E=\sum_i a_i^2\), the maximum squared distance from \(A\) to \(X\) is \(E+2/3-2a_2\). Indeed in an eigenbasis of \(A\), the trace pairing with \(P_v-I/3\) is \(\sum_i a_i|\langle u_i,v\rangle|^2\), which is at least \(a_2\) with equality at \(v=u_2\). Consequently
\[
 A\in K\quad\Longleftrightarrow\quad F(a):=E-2a_2\le4/3. \tag{5}
\]
Because \(\sum_i a_i=0\) and \(a_i\ge a_2\), we have \(a_2\le0\) and \(E\le6a_2^2\); the latter follows by expanding \((a_0-a_2)(a_1-a_2)\ge0\). If \(E>2/3\), then \(a_2<-1/3\) and \(F(a)>4/3\), contrary to (5). Thus \(E\le2/3\) on \(K\).

The intersection defining \(K\) is closed and this norm bound makes it compact. A point of \(K\) is on the relative boundary in \(V\) if and only if \(F(a)=4/3\). If \(F(a)<4/3\), the maximum distance to compact \(X\) has a strict slack, which persists on a neighborhood by continuity (or the compact tube lemma). If \(F(a)=4/3\), then \(A\ne0\) and outward scaling by \(r>1\) increases \(F(ra)=r^2 E-2ra_2\); arbitrarily close larger multiples therefore lie outside \(K\). In particular zero is a relative interior point. For any nonzero \(A\in K\), this continuous scalar function of \(r\) eventually exceeds \(4/3\) and attains \(4/3\) for some \(r\ge1\). Hence every point of \(K\) is a multiple by \(t\in[0,1]\) of a boundary point with the same chosen spectral frame. At \(A=0\) use the boundary spectrum \((2/3,-1/3,-1/3)\) in any desired frame.

For any point of \(K\), write \(s=(2/3-E)/2\in[0,1/3]\). Equation (5) gives \(a_2\ge-1/3-s\), with equality exactly on the relative boundary. Thus the shifted matrix \(M=A+(1/3+s)I\) is positive semidefinite. For a boundary point it is singular. It has eigenvalues \(p=a_0+1/3+s\ge q=a_1+1/3+s\ge0\) and zero. The trace and the trace of the square give
\[
 p+q=1+3s,\qquad pq=3s(1+s),\qquad
 p\ge1/2,\qquad q\ge2s. \tag{6}
\]
For the last inequality, \(p\ge(1+3s)/2>2s\); also \((p-2s)(q-2s)=s+s^2\ge0\). When \(s=0\), these identities give \(p=1,q=0\), and \(A\in X\).

For two boundary points \(A,B\), use shifts \(s,s'\), matrices \(M,M'\), and their eigenbasis overlap weights \(w\) from (3). Expanding the shifts and using the trace-zero condition yields
\[
 \|A-B\|^2=2+6ss'-2\operatorname{tr}(MM'). \tag{7}
\]
Since \(w\) is doubly stochastic, the sum of its upper left two-by-two entries is \(1+w_{22}\ge1\). The four corresponding terms in \(\operatorname{tr}(MM')\) are each at least \(qq'\) times their weight, and all other terms are nonnegative. Thus \(\operatorname{tr}(MM')\ge qq'\ge4ss'\) by (6), and
\[
 \|A-B\|^2\le2-2ss'. \tag{8}
\]
This derivation avoids any assumptions about the rank or genericity of the shifted matrix.

For interior or boundary points scaled by \(t,r\in[0,1]\), convexity of squared distance in each scalar variable gives the explicit bound
\[
 \|tA-rB\|^2\le
 tr\|A-B\|^2+t(1-r)\|A\|^2+(1-t)r\|B\|^2.
\]
It follows from (8) and the norm bound \(2/3\) that the squared diameter of \(K\) is at most two, and that equality requires \(t=r=1\) and \(ss'=0\). As \(X\subseteq K\) has squared diameter two, the bound is sharp. Every diameter pair lies on the boundary and has an endpoint in \(X\). A boundary point \(A\notin X\) has \(s>0\), hence \(q>0\) and \(M\) has a one-dimensional kernel. A partner \(P_v-I/3\in X\) at distance \(\sqrt2\) must give equality in the minimum trace pairing used in (5). Since \(a_2<a_1\), all the overlap weight must be on the bottom eigenline. Therefore the partner is uniquely the projector onto the kernel of \(M\), translated by \(-I/3\). Conversely that projector attains equality. Any subset of \(V\) of diameter \(\sqrt2\) containing \(X\) is contained in \(K\) by its defining inequalities. The set \(K\) itself has that diameter and cannot be enlarged without increasing it, which proves uniqueness of its diametrical completion.

To bound the diameters of the nine covering pieces quantitatively, take the stronger caps from [3, Proposition 5] at threshold \(21/40\), and lift them along top eigenlines as in Theorem 1. The lifts are compact and cover \(K\). Two boundary points lying in a common lift have \(w_{00}\ge1/400\) by (2). Their shifted matrices have \(p,p'\ge1/2\), so the top term alone gives \(\operatorname{tr}(MM')\ge pp'w_{00}\ge1/1600\), in addition to the earlier bound \(4ss'\). Equation (7) now gives
\[
 2-\|A-B\|^2\ge \max\{1/800-6ss',2ss'\}\ge1/3200.
\]
Indeed if \(2ss'<1/3200\), then \(1/800-6ss'>1/3200\). Positive radial scaling preserves the chosen eigenline; at zero we can choose any spectral frame. The scalar convexity estimate extends this bound to the entire lift because the other corner values are at most \(2/3<2-1/3200\). Thus \(b(K)\le9\). The lower bound \(b(X)\ge9\) of [3, Proposition 2] supplies \(b(K)\ge9\), since \(X\) and \(K\) have the same diameter.

Finally, suppose \(S\) contains all of \(X\) and \(\operatorname{diam}(S)^2=2+\Delta\), \(0\le\Delta\le1/10000\). For every \(A\in S\), the maximum-distance formula gives \(F(a)\le4/3+\Delta\). Put \(r=1+3\Delta/4\). Since \(1/r\le1\) and \(E\ge0\),
\[
 F(a/r)=E/r^2-2a_2/r\le F(a)/r\le4/3.
\]
It follows that \(S\subseteq rK\). Scale the nine compact pieces above by \(r\); their squared diameters are at most
\[
 (1+3/40000)^2(2-1/3200)<2\le\operatorname{diam}(S)^2.
\]
Intersect with \(S\) and remove overlaps. This concludes Theorem 2. The result concerns supersets of the whole projector plane, not arbitrary subsets of \(K\) measured against their own possibly smaller diameter, nor arbitrary bounded sets in \(\mathbb R^8\).

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78bad7f45631456caa5da2db9a7271366550d377/results/geometry/borsuk-unitary-invariant-eight/lean) uses actual complex matrices and vectors. The formalization checks Theorems 1 and 2, including the boundary and partner statements, in the actual trace-zero Hermitian space. It checks the analytic nine-cap existence with the plus-sign cyclic centers unconditionally, not the optional diagonal equivalence with the first version's centers. The eight-dimensional coordinate identification is explained above. The formal theorem uses the classical spectral theorem for finite Hermitian matrices [7, Theorem 2.5.6, p. 135] and the orthonormal-list extension theorem [8, Theorem 6.36, p. 203] as explicit known inputs. The former applies to every Hermitian matrix, including repeated eigenvalues, and yields ordered real spectra by permuting a unitary eigenbasis; the trace-zero condition then makes the eigenvalue sum zero. The latter extends a unit vector to an orthonormal basis of \(\mathbb C^3\). For the quantitative \(21/40\) cap margin and the exact lower bound we also take the previously established R23 results [3, Proposition 5 and Proposition 2] as explicit inputs. In particular the analytic construction and the general invariant-set cover do not assume any numerical cap certificate. To apply the cap result, normalize each of R23's nine nonzero centers: its strict homogeneous inequality yields the closed threshold \(21/40\). Translation by \(-I/3\) transfers R23's lower bound on the trace-one projector plane without changing its distances. The numerical certificate was independently checked with exact integer arithmetic, not proved in Lean here. Li's earlier formal development verifies the projector-plane result and fixed-spectrum orbit theorems; it is not imported or replayed here. Kang reports supporting scalar and complex identities rather than a full geometric and topological Lean proof. The main formal scope includes the arbitrary bounded positive-diameter sets, all lower-dimensional spectra, repeated eigenvalues, and zero.

The two classical inputs are required for the general unitary-invariant theorem; the stronger cap input is needed for the explicit numerical gap and near-extension, and the lower-bound input only for the exact Borsuk numbers. No new mathematical assumption is made about \(S\).

## AI Usage

OpenAI Dot developed the original restricted covering arguments, the replacement proofs and their Lean formalization; Alexey Kravatskiy directed and curated the work.

## AI Reviewers

A separate OpenAI Dot review checked the matched mathematical proof, the four stated external inputs, including an independent exact-integer check of the quantitative cap bound, and independently replayed the sixteen Lean modules. This is AI review, not human peer review.

## Revision history

This revision replaces the commutator argument with a doubly stochastic overlap identity, the phase perturbation with a cubic product identity and compactness, and the completion argument with spectral weights and explicit scalar convexity. It adds earlier work and formalization credits, corrects the R23 proposition references, and makes the restricted scope and known inputs explicit. All principal constants and conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/borsuk-unitary-invariant-eight/note.pdf).

## References

[1] K. Borsuk. Drei Sätze über die n-dimensionale euklidische Sphäre. *Fundamenta Mathematicae* 20:177–190, 1933. [DOI](https://doi.org/10.4064/fm-20-1-177-190).

[2] OpenAI. [A nine-dimensional counterexample to Borsuk's covering assertion](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf). Preprint, 2026.

[3] acprk. [The complex projector set of CP² has Borsuk number nine](https://github.com/acprk/openai-math-remarks/blob/5d85bdd9e13f4ba837e72f295f78a9300c9e835b/remarks/R23-cp2-borsuk-nine/note.tex). Remark R23, 2026.

[4] A. C. Li. The Borsuk Number of the Complex Projective Plane Projector Set. Preprint, 2026. [DOI](https://doi.org/10.5281/zenodo.24791487).

[5] A. R. Pullagurla. A tetrahedrally symmetric 28-point set in ℝ³ with a triangle-free 4-chromatic diameter graph, and covers of the hyperplane projections of the real projector set in ℝ⁹ by nine sets of smaller diameter. Preprint, 2026. [DOI](https://doi.org/10.5281/zenodo.24864361).

[6] A. Tolmachev. Novel upper bounds for Borsuk numbers from contact points and spherical partitions. Preprint, 2026. [arXiv:2611.16775v1](https://arxiv.org/abs/2611.16775v1).

[7] R. A. Horn and C. R. Johnson. *Matrix Analysis*. Second edition, Cambridge University Press, 2013. [DOI](https://doi.org/10.1017/CBO9781139020411).

[8] S. Axler. *Linear Algebra Done Right*. Fourth edition, Springer, 2024. [DOI](https://doi.org/10.1007/978-3-031-41026-0).

[9] M. Kang. The Borsuk number of the complex projective plane is nine. Preprint, 2026. [DOI](https://doi.org/10.5281/zenodo.23432031).

[10] T. Tanaka. [An 86-Part Borsuk Cover in Eight Dimensions](https://hexagonmath.org/pdf/2612.00805v1). Preprint, 2026.
