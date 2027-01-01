# A closed space curve with no three collinear or four concyclic points (1958)

Note 684

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We prove that an explicit analytic unknotted space curve can avoid both collinear triples and concyclic quadruples, answering Greenspan's 1958 question as recorded by Croft, Falconer and Guy. The exclusion of concyclic quadruples follows from classical Carathéodory moment-curve geometry; we determine the exact parameter range in which the projected curve also avoids collinear triples.

Given a simple closed curve in $\mathbb R^3$, must it contain either three distinct collinear points or four distinct points on an ordinary circle? Croft, Falconer and Guy record this question of Greenspan in Problem B2 of their book [3, p. 52], citing his Problem 4774 [4]. We answer the documented B2 formulation; the original 1958 page was not directly accessible. The parallelogram question is distinct.

The construction starts with the classical trigonometric moment curve. Carathéodory introduced its harmonic coordinates in 1907 and showed that a hyperplane meets it in at most $2n$ points in dimension $2n$ [1, §5, p. 111, Eq. (36)]. His 1911 treatment states the parametrization and hyperplane property explicitly [2, §§11–12(a), pp. 201–203, Eqs. (8)–(9)]; see also Nicholas J. Williams's [1907](https://nchlswllms.github.io/translations/cc1907.pdf#page=18) and [1911](https://denisevellachemla.eu/ref-Caratheodory-1911-en-anglais.pdf#page=9) translations.

Thus any four distinct points on the four-dimensional moment curve are affinely independent (extend a dependent four by a fifth). Scale the harmonic pairs to lie on the unit $3$-sphere. Inverse stereographic projection carries a circle into an affine $2$-plane, so exclusion of concyclic quadruples already follows. Lines, however, lift to circles through the pole, which is not on the curve. We determine when collinear triples are also excluded.

**Theorem 1.** For $0<b<1$ and $a=\sqrt{1-b^2}$, put 

$$
G_b(t)=\frac{(a\cos t,a\sin t,b\sin 2t)}{1-b\cos 2t},
\qquad t\in\mathbb R/2\pi\mathbb Z.
$$

 This is an analytic, regular, unknotted embedded circle in $\mathbb R^3$. It has no four distinct concyclic points for every such $b$; it has no three distinct collinear points if and only if $b\leq 1/3$. In particular $b=1/4$ answers the question negatively.

*Proof.* Identify $\mathbb R^3=\mathbb C\times\mathbb R$. Writing $z=e^{it}$ and 

$$
d(z)=1-b\operatorname{Re}(z^2),
\qquad
G(z)=\left(\frac{a}{d(z)}z,\frac{b\operatorname{Im}(z^2)}{d(z)}\right),
$$

 we obtain the displayed parametrization, which is stereographic projection of $(az,bz^2)$ from $(0,1)$, with the omitted fourth coordinate $\operatorname{Re}(bz^2)$. The denominator satisfies $1-b\leq d(z)\leq 1+b$, so is positive. Since $|z|=1$ and $a^2=1-b^2$, its squared Euclidean norm is 

$$
|G(z)|^2=\frac{a^2+b^2(\operatorname{Im}z^2)^2}{d(z)^2}
=\frac{1+b\operatorname{Re}(z^2)}{d(z)}.\tag{1}
$$

The two harmonics are useful because a hypothetical affine dependence among the projected points gives simple complex moments. Suppose $p_i=G(z_i)$, with distinct parameters $z_i$, satisfy an affine relation 

$$
\sum_i w_i=0,\qquad \sum_i w_i p_i=0
$$

 with real coefficients $w_i$ not all zero. Define $c_i=w_i/d(z_i)$ and $m_k=\sum_i c_i z_i^k$ for integer $k$. The planar and vertical parts of the second relation give $m_1=0$ and $\operatorname{Im}m_2=0$. The first relation gives $m_0=b\operatorname{Re}m_2$. Since $c_i$ are real and $|z_i|=1$, also $m_{-1}=\overline{m_1}=0$. Thus 

$$
m_{-1}=m_1=0,\qquad m_0=bm_2.\tag{2}
$$

 Not all $c_i$ can be zero.

We first recover the classical exclusion of concyclic quadruples. If four distinct points lie on one circle, they are coplanar and equidistant from its center $o$. Coplanarity supplies a nontrivial affine relation. Expanding $|p_i-o|^2$ and using that relation gives $\sum_i w_i|p_i|^2=0$, so (1) gives $m_0+b\operatorname{Re}m_2=0$. Combining with (2) yields $m_0=m_2=0$ since $b>0$. Thus $m_{-1},m_0,m_1,m_2$ all vanish. The ordinary Vandermonde matrix at the four distinct complex numbers $z_i$ annihilates $(c_i/z_i)_i$; invertibility forces every $c_i=0$, a contradiction.

If three distinct points are collinear, a nontrivial affine relation again exists. By (2), $m_{-1}=m_1=0$. If $m_0=0$, the three-by-three Vandermonde matrix at the $z_i$ similarly forces every $c_i=0$. Therefore $m_0\ne0$. Let $e_j$ be the elementary symmetric functions of the three parameters $z_i$. Each root satisfies 

$$
z_i^2-e_1z_i+e_2-e_3/z_i=0.
$$

 Multiplying by $c_i$ and summing gives $m_2-e_1m_1+e_2m_0-e_3m_{-1}=0$. By (2) this reads $(1+be_2)m_0=0$, so $e_2=-1/b$. But 

$$
e_2=z_1z_2+z_2z_3+z_3z_1
$$

 is a sum of three unit complex numbers, at least two of which are distinct. Its modulus is strictly less than $3$, by the equality condition in the triangle inequality. Hence $1/b<3$, ruling out collinearity for $b\leq 1/3$.

The inequality is sharp in this family. If $1/3<b<1$, put 

$$
c=\frac{1-b}{2b}\in(0,1),\qquad s=\sqrt{1-c^2}>0.
$$

 The distinct unit complex numbers $s+ic,-s+ic,i$ have 

$$
d(s+ic)=d(-s+ic)=c(1+b),\qquad d(i)=1+b.
$$

 Indeed $1-b+2bc^2=c(1+b)$ by the definition of $c$. The first and third real coordinates of the two off-axis images cancel; their second coordinate is the same as that of $G(i)$. Thus $G(s+ic)+G(-s+ic)=2G(i)$, giving a collinear triple.

It remains to check the geometric nature of the curve. Its planar radius is $a/d(e^{it})>0$, so the direction of its planar projection recovers $e^{it}$. The curve is continuous and injective on the compact unit circle, hence an embedding. Its real coordinate functions are analytic because the denominator is positive. If $r(t)=a/(1-b\cos 2t)$, its planar derivative has coordinates 

$$
r'(t)\cos t-r(t)\sin t,\qquad
r'(t)\sin t+r(t)\cos t.
$$

 Their linear combination with coefficients $-\sin t,\cos t$ is $r(t)>0$, so the parametrization is regular.

For an explicit ambient isotopy to the standard circle, put $u(w)=w/|w|$ for $w\ne0$ and $u(0)=0$. Extend $d$ by the same formula to the closed unit disk, and define 

$$
\begin{split}
k(w)&=\frac{d(u(w))}{a},\\\
h(w)&=\frac{b}{a}|w|\operatorname{Im}(u(w)^2),\\\
\kappa_\tau(w)&=1-\tau+\tau k(w),\qquad 0\leq\tau\leq1.
\end{split}
$$

 Since $|u(w)|\leq1$, the function $k$ lies between $(1-b)/a$ and $(1+b)/a$, and $\kappa_\tau$ lies between the positive constants $\min(1,(1-b)/a)$ and $\max(1,(1+b)/a)$. Also $k$ is unchanged by multiplying $w$ by a positive scalar. Consequently 

$$
R_\tau(w)=\kappa_\tau(w)w,\qquad
S_\tau(w)=\kappa_\tau(w)^{-1}w
$$

 are mutually inverse. They are jointly continuous in $(\tau,w)$: away from $w=0$ this follows from the formulas, while at $w=0$ their moduli are bounded by fixed constants times $|w|$. Likewise $h$ is continuous, since $|h(w)|\leq (b/a)|w|$. The maps 

$$
\begin{split}
F_\tau(w,v)&=(R_\tau(w),\,v-\tau h(w)),\\
F_\tau^{-1}(w,v)&=(S_\tau(w),\,v+\tau h(S_\tau(w)))
\end{split}
$$

 are therefore jointly continuous and mutually inverse, and $F_0$ is the identity. On the curve $w=(a/d(z))z$ we have $u(w)=z$, $R_1(w)=z$, and $h(w)=b\operatorname{Im}(z^2)/d(z)$. Thus $F_1(G(z))=(z,0)$, the standard planar unit circle, proving the unknot assertion. ◻

## Related work

Lin and Swanepoel study ordinary hypersphere incidences of finite point sets using the geometry of spherical degree and stereographic projection [5, §2]. Purdy and Smith study related general-position conditions for finite sets [6]. These incidence counts do not address our simultaneous exclusions along a closed curve.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9c8828c8a4126744487c5e261ff95531ff8808dc/results/geometry/greenspan-no-concyclic-quadruple/lean) verifies the full theorem, including analytic regular embedding, a jointly continuous ambient isotopy and its inverse, the arbitrary-point exclusions and sharp threshold at $b=1/3$, without additional theorem hypotheses. It uses real affine geometry, Euclidean squared norm and the ambient product topology. The [Vandermonde invertibility lemma](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Vandermonde.lean#L258) is already in Mathlib and is used in the proof. All fourteen modules were independently replayed successfully; seven axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the moment proof, sharp triple, revised isotopy and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, and independently replayed the modules. This is not human peer review.

## Revision history

Direct affine moments replace the inverse-plane calculation. The new ambient isotopy reaches the standard unit circle and regularity is proved explicitly. The conclusion is unchanged; Carathéodory's antecedent is credited. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b4b65e271484645b935283778c0f7aefc63e776f/results/geometry/greenspan-no-concyclic-quadruple/note.pdf).

## References

[1] Constantin Carathéodory. Über den Variabilitätsbereich der Koeffizienten von Potenzreihen, die gegebene Werte nicht annehmen. *Mathematische Annalen*, 64:95–115, 1907.  
[doi:10.1007/BF01449883](https://doi.org/10.1007/BF01449883)

[2] Constantin Carathéodory. Über den Variabilitätsbereich der Fourier'schen Konstanten von positiven harmonischen Funktionen. *Rendiconti del Circolo Matematico di Palermo*, 32:193–217, 1911.  
[doi:10.1007/BF03014795](https://doi.org/10.1007/BF03014795)

[3] Hallard T. Croft, Kenneth J. Falconer, and Richard K. Guy. *Unsolved Problems in Geometry*. Problem Books in Mathematics. Springer, 1991.  
[doi:10.1007/978-1-4612-0963-8](https://doi.org/10.1007/978-1-4612-0963-8)

[4] Donald Greenspan. Problem 4774, in Problems for Solution: 4773–4777. *The American Mathematical Monthly*, 65(2):125, 1958.  
[doi:10.2307/2308900](https://doi.org/10.2307/2308900)

[5] Aaron Lin and Konrad Swanepoel. Ordinary hyperspheres and spherical curves. *Advances in Geometry*, 21(1):15–22, 2021.  
[doi:10.1515/advgeom-2020-0031](https://doi.org/10.1515/advgeom-2020-0031) · [arXiv:1905.09639v2](https://arxiv.org/abs/1905.09639v2)

[6] George B. Purdy and Justin W. Smith. Lines, circles, planes and spheres. *Discrete & Computational Geometry*, 44(4):860–882, 2010.  
[doi:10.1007/s00454-010-9270-3](https://doi.org/10.1007/s00454-010-9270-3) · [arXiv:0907.0724v1](https://arxiv.org/abs/0907.0724v1)
