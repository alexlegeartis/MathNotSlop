# The unique worst body for inscribed mean-width approximation (2023)

Note 1163. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

For compact convex bodies with interior in dimensions $d\ge3$, the Euclidean ball uniquely maximizes the optimal relative mean-width error of inscribed polytopes with at most $N$ vertices, for every $N\ge3$, answering Steven Hoehner's question (2023). The extremal inequality is classical; its equality case follows from rotational averaging and a fixed-angle rigidity argument for support points. For $N=2$, the equality class consists instead of all bodies of constant width.

Write $S=S^{d-1}$, let $\sigma$ be normalized spherical measure, and for a compact convex body $K\subset\mathbb R^d$ with nonempty interior define

$$
h_K(u)=\max_{x\in K}\langle x,u\rangle,\qquad H(K)=\int_S h_K(u)\,d\sigma(u).
$$

Thus $H$ is half the mean width. For an integer $N\ge2$, set

$$
M_N(K)=\max_{a_1,\ldots,a_N\in K}\int_S\max_i\langle a_i,u\rangle\,d\sigma(u).
$$

Allowing repetitions makes this precisely the largest half mean width among inscribed polytopes with at most $N$ vertices. The formula is continuous in the tuple: the absolute difference between the two pointwise maxima is at most $\max_i\|a_i-b_i\|$, independently of $u$; hence the maximum exists on the compact Cartesian product. Similarly, if $\|x\|\le C$ throughout $K$, then $|h_K(u)-h_K(v)|\le C\|u-v\|$. Translation adds a linear function to a support function, whose spherical mean is zero by antipodal symmetry. A body with interior contains a positive-radius ball, so $H(K)>0$.

Steven Hoehner [4, Theorem 5.1 and the paragraph following (34), p. 36] asks whether balls are the only maximizers of the relative mean-width difference for $d\ge3$ and $N\ge d+1$. The question already appears in the [2023 version, Theorem 6.1 and paragraph following (41), p. 30](https://arxiv.org/pdf/2301.12619v1#page=30). In our notation the quantity maximized is $1-M_N(K)/H(K)$. We prove uniqueness for $N\ge3$.

**Theorem 1.** For $d\ge3$ and $N\ge3$,

$$
\frac{M_N(K)}{H(K)}\ge M_N(B),
$$

where $B$ is the Euclidean unit ball. Equality holds if and only if $K$ is a positive-radius translated ball. For $N=2$, the same inequality holds and equality holds exactly for bodies of constant width.

**Proof.** *Rotational averaging and its equality case.* For a tuple $a=(a_i)_{i=1}^N$, partition $S$ by a maximizing index of $\langle a_i,u\rangle$, assigning ties to the smallest index. Call the resulting measurable cells $C_i(a)$, with moments $b_i(a)=\int_{C_i(a)}u\,d\sigma(u)$. For a second tuple $y$, set

$$
L(a,y)=\sum_i\langle y_i,b_i(a)\rangle.
$$

Integrating the cell-wise inequality gives $L(a,y)\le H(\operatorname{conv}\{y_i\})$, with equality when $y=a$. No assumption about the measure of ties is needed.

Choose an optimal tuple for the unit ball by compactness. Each vertex may be replaced by the unit vector in the direction of its cell moment (choose an arbitrary unit vector if the moment is zero). The new tuple $a'$ then satisfies

$$
H(\operatorname{conv}\{a_i'\})\ge L(a,a')=\sum_i\|b_i(a)\|\ge L(a,a)=M_N(B).
$$

It is still optimal, and all its vertices are on the sphere. Its vertices must be distinct: if two coincide, replace one duplicate by a new point $u\in S$ not in the tuple. The support function never decreases, since the duplicated point remains, and at $u$ its value becomes one, strictly larger than all the old scores. By continuity, this is a strict increase on a nonempty open spherical set, which has positive spherical measure. This contradicts optimality. Fix such a distinct unit tuple $a$; write $m=M_N(B)$.

Use a measurable support point selection $X:S\to K$ with $\langle X(u),u\rangle=h_K(u)$. Its existence follows from the measurable maximum theorem [1, Theorem 18.19] applied to the constant compact-valued correspondence $u\mapsto K$ and continuous payoff $(u,x)\mapsto\langle x,u\rangle$: the argmax is nonempty compact and admits a Borel measurable selector. This selection is bounded since $K$ is compact.

Here there is also a direct selection argument. For $\epsilon>0$, the continuous strictly concave function $x\mapsto\langle u,x\rangle-\epsilon\|x\|^2$ has a unique maximizer $x_\epsilon(u)$ on $K$. Compactness and uniqueness imply continuity in $u$: any convergent subsequence of maximizers along $u_j\to u$ has the unique maximizer at $u$ as limit. Fix $u$ and let $z$ be any maximizer of the unregularized support problem. Optimality gives

$$
 \langle u,z\rangle-\langle u,x_\epsilon(u)\rangle+\epsilon\|x_\epsilon(u)\|^2\le\epsilon\|z\|^2.
$$

The first term on the left is nonnegative. Hence every cluster point as $\epsilon\downarrow0$ lies in the support face and has minimum norm there. That point is unique by strict convexity of the squared norm; therefore the pointwise limit of $x_{1/n}$ exists and is Borel measurable.

Use normalized Haar probability $\rho$ on the full orthogonal group $O(d)$ [6, Theorem 1.4]. It is invariant under both translations; the image of $R\mapsto Ru$ for any unit $u$ is uniform spherical measure by transitivity and invariance. The Haar measure has positive mass on every nonempty open set (finitely many translates of an open set cover the compact group), and the spherical law has the same full-support property by continuity and transitivity of the action. The orthogonal group is compact in operator norm (equivalently the Euclidean matrix topology); its action and inverse action are continuous.

For each $R$, put $y_i(R)=R^{-1}X(Ra_i)$. Rotation invariance preserves mean width, so

$$
L(a,y(R))\le H(\operatorname{conv}\{y_i(R)\})\le M_N(K).
$$

The Haar mean of $y_i(R)$ is in the line $\mathbb R a_i$. Indeed, right multiplication of $R$ by any orthogonal map fixing $a_i$ leaves the Haar integral unchanged and acts on $y_i$ by its inverse. In particular use the reflection fixing the line $\mathbb R a_i$, whose fixed vectors lie in that line. The component along $a_i$ averages to $\int_S h_K\,d\sigma=H(K)$. Thus $\mathbb E_\rho y_i=H(K)a_i$, and

$$
M_N(K)\ge\int L(a,y(R))\,d\rho(R)=H(K)L(a,a)=H(K)M_N(B).
$$

Suppose equality holds. The nonnegative integrable difference $M_N(K)-L(a,y(R))$ has mean zero, so for almost every $R$ both inequalities above are equalities. Fix one such $R$. If $u\in S$ has $a_i$ as the strict maximizing vertex, it must also have $y_i(R)$ maximizing its tuple. Otherwise the pointwise fixed-cell support gap is strictly positive on a neighborhood that still has $i$ as strict winner, contradicting zero integral and full support. This establishes that all strict normal-cell winners are retained.

Pick a distinct pair $a_i,a_j$ with largest mutual inner product $\delta$. Since at least three unit vertices are distinct, $-1<\delta<1$ (otherwise all distinct pairs would be antipodal, impossible for three). Put $a=a_i,b=a_j,D=a-b,m_0=a+b$. At $m_0$ their common score is $1+\delta$; every other score is at most $2\delta<1+\delta$. For any $z$ with $\langle D,z\rangle>0$, and all sufficiently small $t>0$, the nonzero vector $m_0+tz$ has $a$ as the strict winner, even after normalization to the sphere. The corresponding support inequality gives

$$
\langle y_i-y_j,m_0+tz\rangle\ge0.
$$

Using $z=D$ and the analogous opposite perturbation $z=-D$, and passing to $t=0$, yields $\langle y_i-y_j,m_0\rangle=0$. Therefore $\langle y_i-y_j,z\rangle\ge0$ whenever $\langle D,z\rangle>0$. For any $w\perp D$, apply this to $z=w+tD$ and $z=-w+tD$, then let $t\downarrow0$. Both signs imply $\langle y_i-y_j,w\rangle=0$; consequently $y_i-y_j\in\mathbb R D$. This proves, for the fixed pair and Haar-almost every $R$,

$$
R^{-1}X(Ra)-R^{-1}X(Rb)\in\mathbb R(a-b).\tag{1}
$$

The two perturbation halfspaces supply the entire orthogonal complement, so this conclusion does not depend on a generic-position or tie assumption.

*Rigidity of the fixed-angle condition.*

Restrict $\rho$ to a measurable neighborhood of identity of positive mass, and normalize to a probability $\nu$. It is absolutely continuous with respect to $\rho$. Define the bounded averaged point map

$$
Y(u)=\int R^{-1}X(Ru)\,d\nu(R).
$$

Every pair $u,v\in S$ with $\langle u,v\rangle=\delta$ is the image of $(a,b)$ under an orthogonal $Q$ (same Gram matrix; one can use two reflections). Right invariance carries (1) to $R^{-1}X(Ru)-R^{-1}X(Rv)\in\mathbb R(u-v)$ Haar-almost everywhere, hence $\nu$-almost everywhere. Integrating preserves the line condition because it is a closed linear subspace; equivalently the reflection fixing that line commutes with the bounded vector integral. We obtain, for every such pair,

$$
Y(u)-Y(v)\in\mathbb R(u-v).\tag{2}
$$

We show that (2) forces parallel chords even for nearby directions. Let $u,v$ be distinct and sufficiently close; put $p=(u+v)/2$ and $M=\langle p,p\rangle=1-\|u-v\|^2/4$. Then $\langle p,u\rangle=\langle p,v\rangle=M$. Choose a unit vector $e$ perpendicular to both $u,v$, possible for $d\ge3$. For sufficiently small $\|u-v\|$, we have $M>\max(\delta,\delta^2)$; this bound holds uniformly, for example when the distance is smaller than $\min(1,1-\delta,1-\delta^2)$. Put

$$
s=\sqrt{1-\delta^2/M},\qquad w_\pm=(\delta/M)p\pm se .
$$

The two vectors are unit, and both have inner product $\delta$ with $u$ and $v$. By (2), for some real $A,B,C,D'$,

$$
Y(u)-Y(v)=A(u-w_+)-B(v-w_+)=C(u-w_-)-D'(v-w_-).
$$

Taking inner products with $p$ and with $e$, respectively, gives

$$
(M-\delta)(A-B)=(M-\delta)(C-D'),\qquad -s(A-B)=s(C-D').
$$

Since $M-\delta>0$ and $s>0$, it follows that $A=B$, proving $Y(u)-Y(v)\in\mathbb R(u-v)$.

For each direction choose a sufficiently small spherical neighborhood in which every chord has this property. Any three distinct points of the sphere are noncollinear, since a line meets the sphere at at most two points. Adding the three chord equations therefore shows that all three scalar coefficients agree. Choosing two distinct points in the neighborhood now determines the same affine expression $ru+t$ for all points of that neighborhood. On overlapping open neighborhoods the coefficients agree, because an open spherical set contains two distinct points. This locally constant pair of coefficients is globally constant by connectedness of the sphere. Thus $Y(u)=ru+t$ for all $u$. This argument does not require the continuity or differentiability of $Y$.

Finally choose $\nu$ to be the normalized Haar restriction to the operator-norm ball $\|R-I\|<\eta$, whose probability is positive. Then $\langle Y(u),u\rangle=\int h_K(Ru)\,d\nu$, and the support-function Lipschitz bound gives

$$
|h_K(u)-(r+\langle t,u\rangle)|\le C\eta
$$

uniformly on the sphere. The affine expressions $u\mapsto r+\langle t,u\rangle$ form a finite-dimensional closed linear subspace of the real continuous functions on the sphere (also of all real functions in the product topology). Taking $\eta\downarrow0$ gives $h_K(u)=r+\langle t,u\rangle$ for every $u$. Its spherical mean is $r=H(K)>0$. The right-hand side is the support function of the ball centered at $t$ of radius $r$; closed convex sets with equal support functions agree by separation. The converse follows by scaling and translation: the half mean width and its optimal inscribed-polytope value are both multiplied by $r$. This proves the claimed uniqueness.

*The two-vertex exception.*

The half mean width of a segment $[x,y]$ is

$$
\frac12\int_S|\langle x-y,u\rangle|\,d\sigma(u)=c_d\|x-y\|,
\qquad c_d=\frac12\int_S|\langle e,u\rangle|\,d\sigma(u)>0
$$

for any fixed unit $e$, by the identity $\max(s,t)=(s+t+|s-t|)/2$, antipodal symmetry, and rotation invariance. Compactness gives a pair attaining the diameter, so $M_2(K)=c_d\operatorname{diam}(K)$; for $B$ this is $2c_d$. The directional width $w_K(u)=h_K(u)+h_K(-u)$ is at most $\operatorname{diam}(K)$ and reaches it in the direction of a diametral chord. Its mean is $2H(K)$. Hence $M_2(K)/H(K)\ge2c_d$, with equality precisely when the average width equals the diameter. By continuity and full support, this implies every directional width equals the diameter, and conversely constant width (necessarily the diameter) gives equality.
$\square$

## Related work and scope
The extremal inequality is classical. Hoehner [4, p. 36] records planar uniqueness, citing Schneider [7] and the tangent-equation result of Florian and Prachar [3]. The general concave-functional theorem of Bucur, Fragalà and Lamboley [2, Theorem 2.1] gives the maximizing-ball bound, with uniqueness under a separate strictness condition. Our equality proof needs neither smoothness nor such strictness.

A different preprint of Hoehner seeks common asymptotically best volume and mean-width approximation in its [first version, Theorem 1.1](https://arxiv.org/abs/2602.18547v1) and simultaneous asymptotically optimal random sampling for distinct intrinsic-volume objectives in its second version [5, Theorem 2.2]. Both concern smooth positively curved bodies rather than this fixed-budget equality question. We do not assert rigidity in free or circumscribed variants. For $N=1$ the optimum is zero for every body, so every body gives the same relative error; this trivial case is outside the formalization.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b5e1c9dc034b3a9dc3735c3d7cbaea249f5ee88c/results/convex-geometry-and-geometric-probability/hoehner-inscribed-mean-width-unique-ball/lean) verifies the compact convex-body and inscribed-hull model, the optimum ratio, both equality implications for $d,N\ge3$, and the two-vertex classification. It takes two established facts as explicit theorem inputs: Haar probability with its elementary invariance, measurability and positivity consequences [6, Theorem 1.4], and bounded Borel support-point selection [1, Theorem 18.19]. The two-vertex theorem needs only the Haar input. The direct selection argument above is not formalized. Mathlib already provides generic [Haar measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L521) and [uniqueness](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L699); not the bundled orthogonal-group input used here. All 22 modules were independently replayed and the 14 Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the averaging argument, refined the equality analysis and formalized it. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked the argument, source scope, related results and formal correspondence, and replayed the Lean modules. This is AI verification, not human peer review.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/68f163c7635feca8754d1f462ea0cde82ad0ea0c/results/convex-geometry-and-geometric-probability/hoehner-inscribed-mean-width-unique-ball/note.pdf) used gradient selections and differential smoothing. We give a disjoint cell partition and a direct geometric rigidity proof using two common neighbors of a pair and local affine gluing, and add formal verification of the revised argument. The classification is unchanged.

## References

[1] Charalambos D. Aliprantis and Kim C. Border. *Infinite Dimensional Analysis: A Hitchhiker's Guide*. Springer, third edition, 2006. [doi:10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9)

[2] Dorin Bucur, Ilaria Fragalà and Jimmy Lamboley. Optimal convex shapes for concave functionals. *ESAIM: Control, Optimisation and Calculus of Variations*, 18(3):693–711, 2012. [doi:10.1051/cocv/2011167](https://doi.org/10.1051/cocv/2011167)

[3] A. Florian and K. Prachar. On the Diophantine equation $\tan(k\pi/m)=k\tan(\pi/m)$. *Monatshefte für Mathematik*, 102:263–266, 1986. [doi:10.1007/BF01304299](https://doi.org/10.1007/BF01304299)

[4] Steven Hoehner. On Minkowski symmetrizations of $\alpha$-concave functions and related applications, 2026. [arXiv:2301.12619v5](https://arxiv.org/abs/2301.12619v5)

[5] Steven Hoehner. Simultaneous random polytope approximation characterizes the Euclidean ball, 2026. [arXiv:2602.18547v2](https://arxiv.org/abs/2602.18547v2)

[6] Elizabeth S. Meckes. *The Random Matrix Theory of the Classical Compact Groups*, volume 218 of Cambridge Tracts in Mathematics. Cambridge University Press, 2019. [doi:10.1017/9781108303453](https://doi.org/10.1017/9781108303453)

[7] Rolf Schneider. Zwei Extremalaufgaben für konvexe Bereiche. *Acta Mathematica Academiae Scientiarum Hungaricae*, 22:379–383, 1971. [doi:10.1007/BF01896433](https://doi.org/10.1007/BF01896433)
