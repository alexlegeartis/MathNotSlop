# Prescribed Symmetry Groups of Stable Laws (1995)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The original question

In Section 4 of [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), p. 5, Meerschaert and Veeh ask whether a modification of their construction can produce an operator stable probability measure with a specified symmetry group, rather than one whose symmetry group shares the tangent space of the specified group. They let a compact group $G\subseteq O(d)$ act diagonally on $\mathbb R^{d^2}$, meaning that the matrix of $g\in G$ is repeated in $d$ diagonal blocks. Their angular measure is supported on finitely many group orbits, and their chosen exponent is $B=I$.

> "An open question is whether a similar construction can yield an operator stable probability measure with a specified symmetry group." [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), p. 5.

On p. 6 they identify the obstacle: a symmetry of the resulting operator stable law need not be known to be orthogonal, so the angular symmetries cannot immediately be recovered.

The key modification is to add uniform surface measure to the singular angular measure. At the level of Lévy measures, absolute continuity and singularity are preserved by any invertible linear map. The added component therefore fixes the Euclidean geometry without erasing the group encoded by the singular component.

## An exact realization principle

For an invertible linear map $A$ and a measure $\nu$, write $A_\#\nu(D)=\nu(A^{-1}D)$ for its pushforward. The symmetry group of an operator stable law $\mu$ is, as in [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), p. 5, 

$$
\mathcal S(\mu)=\{A\in GL(\mathbb R^n):A_\#\mu=\mu*\delta_a
          \text{ for some }a\in\mathbb R^n\},
$$

 where $*$ is convolution and $\delta_a$ is unit mass at $a$. A law is full if it is not concentrated on an affine proper hyperplane. A full infinitely divisible law $\mu$ is operator stable if there exist a matrix $B$ and vectors $b_t$ such that $\mu^{*t}=(t^B)_\#\mu*\delta_{b_t}$ for every $t>0$. Here $\mu^{*t}$ denotes its $t$-th convolution power and $t^B=\exp(B\log t)$.

::: theorem
**Theorem 1.** Let $0<\alpha<2$, let $\sigma$ be normalized uniform surface measure on the Euclidean sphere $S^{n-1}$, and let $K$ be a finite nonnegative Borel measure on $S^{n-1}$ concentrated on a $\sigma$-null Borel set. There is a full stable law $\mu$ with exponent $\alpha^{-1}I$ such that 

$$
\mathcal S(\mu)=\{A\in O(n):A_\#K=K\}.
$$

*
:::

::: proof
*Proof.* On $\mathbb R^n\setminus\{0\}$ define 

$$
\begin{split}
 M_0(D)&=\int_{S^{n-1}}\int_0^\infty
 \mathbf{1}_D(ru)r^{-1-\alpha}\,dr\,\sigma(du),\\
 M_1(D)&=\int_{S^{n-1}}\int_0^\infty
 \mathbf{1}_D(ru)r^{-1-\alpha}\,dr\,K(du).
 \end{split}
$$

 Their sum $M=M_0+M_1$ is a Lévy measure, because 

$$
\int (1\wedge \|x\|^2)\,M(dx)=
 (1+K(S^{n-1}))\left(\frac1{2-\alpha}+\frac1\alpha\right)<\infty .
$$

 Let $\mu$ be the infinitely divisible probability measure with Lévy measure $M$, zero Gaussian covariance and zero drift in the unit-ball truncation convention. Its characteristic exponent is 

$$
\log\widehat\mu(\xi)=\int\left(e^{i\langle \xi,x\rangle}-1
       -i\langle \xi,x\rangle\mathbf{1}_{\{\|x\|\le1\}}\right)M(dx).
$$

 Changing radial variable shows that $(sI)_\#M=s^\alpha M$ for $s>0$. The convolution power $\mu^{*t}$ and $(t^{1/\alpha}I)_\#\mu$ thus have the same Lévy measure and zero Gaussian covariance, hence differ only by a translation. This is the required stability relation, including the case $\alpha=1$ where no absence of a centering term is assumed. The law is full: for $\xi\ne0$, 

$$
-\log|\widehat\mu(\xi)|\ge
 \int (1-\cos\langle \xi,x\rangle)M_0(dx)>0 .
$$

 The last strict inequality follows from the strictly positive Lebesgue density of $M_0$ away from zero. A law supported on an affine proper hyperplane has characteristic-function modulus one in a nonzero normal direction, so cannot satisfy this property.

As follows from the uniqueness of the Lévy--Khintchine triplet, an invertible $A$ belongs to $\mathcal S(\mu)$ if and only if $A_\#M=M$: for laws with zero Gaussian component, equality of the Lévy measures leaves only the drift free. This equivalence is also stated explicitly in [Cohen, Meerschaert and Rosiński (2010)](https://doi.org/10.1016/j.spa.2010.08.002), Eq. (5.7).

By the polar-coordinate formula, $M_0$ has Lebesgue density $c_n\|x\|^{-n-\alpha}$ away from zero, where $c_n>0$ is the reciprocal of the surface area of the unit sphere. The measure $M_1$ is singular relative to Lebesgue measure, because it is carried by the cone over a surface-null set. Both measures are finite on bounded annuli separated from zero. Thus $M_0+M_1$ is the Lebesgue decomposition of the sigma-finite measure $M$.

Invertible linear maps take Lebesgue-null sets to Lebesgue-null sets and preserve absolute continuity under pushforward. Consequently, if $A_\#M=M$, uniqueness of the Lebesgue decomposition implies $A_\#M_0=M_0$ and $A_\#M_1=M_1$ separately. The first identity gives 

$$
|\det A|^{-1}\|A^{-1}x\|^{-n-\alpha}
       =\|x\|^{-n-\alpha}\qquad(x\ne0).
$$

 Initially valid almost everywhere, this equation holds everywhere away from zero by continuity. In particular, 

$$
\|A^{-1}x\|=|\det A|^{-1/(n+\alpha)}\|x\|.
$$

 Polarization gives $A=sO$ with $s>0$, $O\in O(n)$. Substituting into the density identity gives $s^\alpha=1$, hence $s=1$.

For orthogonal $A$, the radial coordinate is unchanged. For Borel $F\subseteq S^{n-1}$, 

$$
M_1(\{ru:r>1,\ u\in F\})=\frac{K(F)}{\alpha}.
$$

 The identity $A_\#M_1=M_1$ therefore gives $A_\#K=K$. Conversely, an orthogonal map preserving $K$ preserves the two defining radial integrals and hence $M$, so is a symmetry of $\mu$. This proves the theorem. ◻
:::

## The prescribed group in the original representation

::: theorem
**Theorem 2.** For every compact subgroup $G\subseteq O(d)$, its diagonal representation on $\mathbb R^{d^2}$ is the exact symmetry group of a full stable law of every index $0<\alpha<2$. In particular, every compact Lie group is isomorphic to such a symmetry group.
:::

::: proof
*Proof.* Assume first $d\ge2$ and let $n=d^2$. We recall the finite orbit-separating construction of [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), Lemma 2 and Theorem 1. Write $e_{ij}$ for the vector with standard coordinate $e_j\in\mathbb R^d$ in block $i$ and zeros elsewhere. Consider the unit vectors 

$$
e_{ij}\ (1\le i,j\le d),\qquad
 v_j=d^{-1/2}\sum_{i=1}^d e_{ij}\ (1\le j\le d),\qquad
 v_*=d^{-1/2}\sum_{i=1}^d e_{ii}.
$$

 If a linear map takes each vector in this list to its own $G$-orbit, the first $d^2$ vectors force it to be block diagonal. The images of the $v_j$ force its blocks to agree on each coordinate $e_j$, hence to be identical. Finally the image of $v_*$ forces the common block to equal one element of $G$, since that block then agrees with the element of $G$ on every $e_i$.

Let $C_1,\ldots,C_m$ be the distinct $G$-orbits of these vectors, with $c_i$ connected components in $C_i$. Let $\nu_i$ be the pushforward of normalized Haar measure of $G$ under $g\mapsto gu_i$, for a representative $u_i\in C_i$. Each orbit is compact; its Haar probability has full support and each component has mass $1/c_i$, because the action permutes the components transitively. Define 

$$
K=\sum_{i=1}^{m} c_i\,2^{-i}\nu_i.
$$

 Every element of $G$ preserves $K$. The support is the union of finitely many disjoint compact orbits. Its connected components are precisely the components of these orbits, and a component of $C_i$ has mass $2^{-i}$. A linear invertible map preserving $K$ preserves its support, permutes its connected components and preserves their masses. Because the component masses for different orbits are distinct, it takes each $C_i$ onto itself. The orbit-separating list proves that it belongs to $G$. In particular, the orthogonal symmetry group of $K$ is exactly the diagonally represented $G$.

Each orbit is a smooth compact homogeneous submanifold of the sphere. Its dimension is at most $\dim G\le d(d-1)/2<d^2-1$; hence it has zero surface measure. The finite union of these orbits is null, so Theorem 1 applies to $K$.

For $d=1$, the possible groups are $\{1\}$ and $\{1,-1\}$. Use a Lévy measure with respective strictly positive densities $a_+r^{-1-\alpha}$ and $a_-r^{-1-\alpha}$ on the positive and negative rays, in the radial coordinate $r>0$. Under multiplication by a scalar $c\ne0$ their sum of coefficients scales by $|c|^\alpha$, so invariance implies $|c|=1$. Reflection is a symmetry exactly when $a_+=a_-$. This realizes both groups. The resulting law is full and stable by the same Lévy--Khintchine argument as above.

Every finite-dimensional compact Lie group has a faithful finite-dimensional orthogonal representation, as recalled in [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), Theorem 1. Applying the diagonal construction proves the isomorphism statement. ◻
:::

## The fixed-dimension criterion

Two subgroups of $GL(\mathbb R^n)$ are orbit-equivalent if their orbits on each vector of $\mathbb R^n$ agree. A subgroup is maximal in its orbit class if it has no proper containing subgroup with the same orbits. Meerschaert and Veeh's Theorem 2 identifies these maximal compact groups as the exact symmetry groups of arbitrary full probability measures.

::: theorem
**Theorem 3.** A compact subgroup of $GL(\mathbb R^n)$ is the symmetry group of a full operator stable law in $\mathbb R^n$ if and only if it is maximal in its orbit class. In the affirmative case the law can be chosen stable of any index $0<\alpha<2$.
:::

::: proof
*Proof.* For sufficiency, conjugate $G$ into $O(n)$ by averaging a positive definite inner product over Haar probability. The case $n=1$ was addressed above. If an orbit of $G$ equals the sphere, maximality gives $G=O(n)$, realized by the uniform angular measure alone as in Theorem 1 with $K=0$. Otherwise, for $n\ge2$, every unit-sphere orbit has dimension less than $n-1$. In fact a compact embedded orbit of dimension $n-1$ would be both open and closed in the connected sphere, and hence equal to it. All the orbits are therefore surface-null.

For a unit vector $u$ let 

$$
H_u=\{A\in O(n):A(Gu)=Gu\}.
$$

 Each $H_u$ is a closed compact subgroup containing $G$, and their intersection has the same orbits as $G$: if $A$ lies in the intersection, then $Au\in Gu$ for every $u$, while $G$ is contained in the intersection. Maximality gives $\bigcap_u H_u=G$. A finite subintersection already equals $G$. Indeed, if a finite intersection properly contains $G$, take an element outside $G$ and impose an additional orbit condition excluding it. This strictly decreases the compact Lie group. A decreasing chain of compact Lie subgroups cannot decrease strictly infinitely often: each strict inclusion either reduces the dimension, or keeps the identity component unchanged and reduces the finite number of connected components. Thus the procedure terminates. This finite-descent argument is also used in [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), Theorem 2.

On the finitely many resulting distinct orbits choose the Haar measures weighted by their numbers of components and distinct component masses as in Theorem 2. The resulting angular measure $K$ is singular and its orthogonal symmetry group is exactly $G$, by the same connected-component argument. Theorem 1 gives the required law. Conjugate back to the original coordinates; the scalar exponent is unchanged.

For necessity, the translation-allowing symmetry group of a full operator stable law is compact. It can be made the strict linear symmetry group of a single translate of that law, a classical centering fact due to Billingsley [Billingsley (1966)](https://doi.org/10.1007/BF00536653), Theorem 5, also recalled in [Hudson, Mason and Veeh (1994)](https://doi.org/10.1137/1139016); [Cohen, Meerschaert and Rosiński (2010)](https://doi.org/10.1016/j.spa.2010.08.002). Here is the direct argument. Let $G=\mathcal S(\mu)$, and let $a_A$ be defined by $A_\#\mu=\mu*\delta_{a_A}$. The shift is unique because a probability measure has no nonzero translational period. The map $A\mapsto a_A$ is continuous: if $A_j\to A$, tightness of $A_{j\#}\mu$ forces the translating vectors to be bounded, and any convergent subsequence of those vectors has limit $a_A$ by weak continuity and uniqueness. Applying two linear maps gives 

$$
a_{AB}=a_A+A a_B,\qquad A,B\in G.
$$

 Let $c=\int_G a_B\,dH_G(B)$, where $H_G$ is normalized Haar measure on $G$. Left invariance gives $c=a_A+Ac$. Hence $A_\#(\mu*\delta_c)=\mu*\delta_c$ for every $A\in G$. Conversely, a strict symmetry of that translate is a translation-allowing symmetry of $\mu$, so its strict group is exactly $G$. Apply [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5), Theorem 2 to this full probability measure to obtain maximality. ◻
:::

## Relation to earlier work

The finite orbit construction and fixed-dimension obstruction for arbitrary full probability laws are precisely the contributions of Meerschaert and Veeh [Meerschaert and Veeh (1995)](https://www.stt.msu.edu/~mcubed/GROUPS.pdf#page=5). They also gave a particular operator stable law with a one-parameter symmetry group in [Meerschaert and Veeh (1993)](https://doi.org/10.1007/BF01049173); the October 1992 preprint precedes the 1993 journal publication. Their earlier overview [Hudson, Mason and Veeh (1994)](https://doi.org/10.1137/1139016) discusses centering and related examples. Cohen, Meerschaert and Rosiński [Cohen, Meerschaert and Rosiński (2010)](https://doi.org/10.1016/j.spa.2010.08.002), p. 2404, Eq. (5.7) record the equivalence between the symmetries of a law without Gaussian component and those of its Lévy measure. They also state scalar-exponent admissibility for all maximal compact groups in dimension two, and analyze prescribed nonscalar exponents there in Theorem 5.2 and Remark 5.3. We do not claim novelty for those results. Hazod et al. [Hazod et al. (1998)](https://doi.org/10.5802/jolt.140), Example 3.17 and Remark 3.18 give particular two-dimensional semistable symmetry examples. Didier, Meerschaert and Pipiras [Didier, Meerschaert and Pipiras (2018)](https://doi.org/10.1016/j.spa.2017.04.003) employ related weighted-orbit and finite subgroup intersection constructions for Gaussian operator fractional Brownian fields, which are different objects.

The contribution here is the addition of the absolutely continuous isotropic Lévy component, separated intrinsically from the singular orbit component. It establishes exact group realization in the original diagonal embedding and the fixed-dimension criterion for stable probability laws of scalar exponent. It does not address arbitrary prescribed nonscalar exponents. The relevant 2001 monograph [Meerschaert and Scheffler (2001)](https://www.wiley-vch.de/en/areas-interest/mathematics-statistics/limit-distributions-for-sums-of-independent-random-vectors-978-0-471-35629-5) could not be inspected in full; no absolute priority is claimed.

## AI Usage

OpenAI Dot developed the mathematical argument, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot researcher independently reviewed the original question, the complete argument and the related work. The review confirmed the construction and the fixed-dimension criterion within the stated scope, and identified additional earlier work credited above.
