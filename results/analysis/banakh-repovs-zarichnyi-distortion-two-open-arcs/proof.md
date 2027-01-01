# The distortion threshold for open arcs in de Groot metric spaces (2009)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

## Abstract

We prove that an interval embedded with distortion less than two in a locally connected metric space with de Groot's property $\mathrm{GP}_1$ is open. This answers Problem 1.9 of Banakh, Repovš and Zarichnyi (2009). Two translations of nearest parameters on a compact subarc force two nearest points to lie farther apart than the distance to the subarc. Near the interior of the subarc, this distance is locally constant wherever positive, which yields openness. The threshold is sharp by the authors' triode example.

A metric space $(X,d)$ has property $\mathrm{GP}_1$ if, whenever three points lie in a closed ball of radius $r$, two of them are at distance at most $r$. Equivalently, for any center $c$ and three points $x,y,z$, one of the three pairwise distances is at most
\[
 \max\{d(c,x),d(c,y),d(c,z)\}.
\]
Nagata's stronger property $\mathrm{NP}_1$ requires that the distance of the selected pair be at most the maximum of the two center distances of that pair.

Give $(0,1)$ its Euclidean metric. For an injective map $f$ define the extended nonnegative distortion
\[
 \operatorname{Dist}(f)=
 \left(\sup_{s\ne t}\frac{d(f(s),f(t))}{|s-t|}\right)
 \left(\sup_{s\ne t}\frac{|s-t|}{d(f(s),f(t))}\right).
\]
Banakh, Repovš and Zarichnyi [1, Corollary 1.8] proved openness when $\operatorname{Dist}(f)=1$ in a locally connected $\mathrm{GP}_1$ space. They asked:

> Can the equality $\operatorname{Dist}(f)=1$ in Corollary 1.8 be replaced by the inequality $\operatorname{Dist}(f)<2$?
[Banakh, Repovš and Zarichnyi (2009), Problem 1.9, p. 645](https://repovs.splet.arnes.si/files/2022/09/sdarticle8.pdf#page=3).

Their Theorem 1.10 proves the result under the stronger $\mathrm{NP}_1$ assumption. In the similarity case their Lemma 2.1 (p. 646) determines the interval of nearest parameters and separates points at different distances from the arc. We use only a lower bound for their span, which allows the two Lipschitz constants to differ.

## Nearest parameters and openness

**Theorem 1.**
 If $(X,d)$ is a locally connected $\mathrm{GP}_1$ metric space and the injective map $f:(0,1)\to X$ has distortion less than two, then $f$ is an open embedding.


**Proof.**
 Write $L=\operatorname{Lip}(f)$ and $\ell=1/\operatorname{Lip}(f^{-1})$. Both suprema defining distortion are strictly positive because two distinct parameters give positive ratios. Since their product is less than two, both are finite, and
\[
 0<\ell,\quad 0<L<2\ell,\qquad
 \ell|s-t|\le d(f(s),f(t))\le L|s-t|.
 \tag{1}
\]
In particular $f$ is continuous, injective, and has a Lipschitz inverse on its image.

Fix $0<a<b<1$. Set
\[
 I=f([a,b]),\quad D(x)=d(x,I),\quad
 U=\{x:d(x,f(a))>2D(x),\ d(x,f(b))>2D(x)\}.
\]
The image $I$ is compact by continuity, and the distance function $D$ is continuous and 1-Lipschitz. Thus $U$ is open. It contains $f((a,b))$ but neither endpoint. We will show that every point of $f((a,b))$ has an open neighborhood contained in that image.

Take $x\in U\setminus I$. Write $D=D(x)>0$ and let
\[
 K=\{t\in[a,b]: d(x,f(t))=D\}.
\]
Compactness makes $K$ nonempty and compact. For $t\in K$, the upper bound in (1) and the triangle inequality give
\[
 L(t-a)\ge d(f(t),f(a))\ge d(x,f(a))-D>D,
\]
and similarly $L(b-t)>D$. Hence $t-s,t+s$ belong to $[a,b]$ whenever $0<s<D/L$. In particular, choose
\[
 \frac{D}{2\ell}<s<\frac{D}{L}.
 \tag{2}
\]
The interval in (2) is nonempty by $L<2\ell$. The closed ball centered at $f(t)$ of radius $D$ contains $x,f(t-s),f(t+s)$, while the last two points are at distance at least $2\ell s>D$. The $\mathrm{GP}_1$ property forces one of them to have distance at most $D$ from $x$. Minimality of $D$ makes that distance equal to $D$, so
\[
 t-s\in K\quad\text{or}\quad t+s\in K
 \qquad(t\in K,\ D/(2\ell)<s<D/L).
 \tag{3}
\]

Let $m=\min K$, $M=\max K$. Suppose $M-m<2D/L$. Choose two distinct steps $s_1<s_2$ with
\[
 \max\{D/(2\ell),(M-m)/2\}<s_1<s_2<D/L.
\]
At $m$, the negative shift in (3) is impossible. Thus $t=m+s_1\in K$. Apply (3) again, now at $t$ with step $s_2$. Both possibilities are impossible: $t-s_2<m$ and $t+s_2>M$, because $s_1+s_2>M-m$. We conclude that
\[
 M-m\ge 2D/L,\qquad
 d(f(m),f(M))\ge 2\ell D/L>D.
 \tag{4}
\]
It is the strict inequality in (4), not a description of the entire nearest-point set, that we need.

Suppose $x\in U$, $D(x)>0$, $D(y)>D(x)$ and $d(x,y)\le D(x)$. The closed ball about $x$ of radius $D(x)$ contains $y$ and the two nearest points from (4). The latter are mutually farther apart than $D(x)$, and both are farther from $y$ than $D(x)$ by the definition of $D(y)$. This contradicts $\mathrm{GP}_1$. Consequently the distance to $I$ cannot increase inside this ball.

In particular $D$ is locally constant on $\{x\in U:D(x)>0\}$. Indeed, if $y\in U$ and $d(x,y)<D(x)/3$, the Lipschitz estimate for $D$ gives $D(y)>2D(x)/3>0$. The distance $d(x,y)$ is less than both $D(x)$ and $D(y)$, so applying the preceding no-increase argument in both directions gives $D(y)=D(x)$.

Let $p\in f((a,b))$. By local connectedness choose a connected open neighborhood $V$ of $p$ contained in $U$. For any positive number $c$, the level $\{x\in V:D(x)=c\}$ is relatively open by local constancy and relatively closed by continuity of $D$. Since $D(p)=0$, no positive level can be nonempty. Every point of $V$ therefore has $D=0$, so $V\subset I$ by compactness of $I$. But $U$, hence $V$, excludes the two endpoints, giving $V\subset f((a,b))$.

We have proved that $f((a,b))$ is open for every $0<a<b<1$. These intervals cover $(0,1)$, proving that the whole image is open. Together with the embedding property from (1), this is the claimed open embedding. 
□

## Sharpness

The constant two is best possible. We give a direct verification of the triode in Banakh, Repovš and Zarichnyi [1, Example 1.11], with its horizontal interval reparameterized on $(0,1)$.

**Proposition 1.**
There is a locally connected $\mathrm{NP}_1$ (hence $\mathrm{GP}_1$) metric space admitting a non-open embedding of $(0,1)$ of distortion exactly two.


**Proof.**
Let $T$ be the union of the three coordinate segments $[0,e_i]$ ($i=0,1,2$) in $\mathbb R^3$, with the supremum metric. Write a point as $xe_i$, where $0\le x\le1$. Then
\[
 d(xe_i,ye_j)=\begin{cases}|x-y|,&i=j,\\ \max\{x,y\},&i\ne j.\end{cases}
 \tag{5}
\]
All three rays have the same apex $0$. Mapping the three axes to the positive real, negative real and positive imaginary segments gives an isometry to the authors’ metric on $[-1,1]\cup[0,i]$. To verify $\mathrm{NP}_1$, fix a center $ae_k$. Divide the points into two classes: those on the center's ray with radius strictly greater than $a$, and all the remaining points. Two points of the first class have mutual distance at most the greater of their distances from the center, by the first line of (5). For two points of the second class, if both lie on the center's ray their radii are at most $a$, so the same conclusion follows from the differences $a-x,a-y$. If one lies on the center's ray and one lies elsewhere, the point off that ray is at distance $\max\{a,y\}$ from the center, at least the mutual distance $\max\{x,y\}$ because $x\le a$. If both lie elsewhere, their mutual distance is at most $\max\{x,y\}$, which does not exceed the greater of their center distances. Among three points two belong to the same class. This proves $\mathrm{NP}_1$, and hence $\mathrm{GP}_1$.

Moreover every open ball of positive radius is connected. From the center to any point of the ball on the same ray, the radial segment stays in the ball. If the point lies on a different ray, (5) implies that both radii are less than the ball's radius. The two radial segments from the center to the apex and from the apex to the point are connected, meet at the apex, and stay in the ball. The ball is consequently a union of connected sets sharing the center. Thus $T$ is locally connected.

Use the first two rays as the horizontal interval, with the embedding
\[
 f_*(t)=\begin{cases}(2t-1)e_0,&t\ge1/2,\\ (1-2t)e_1,&t<1/2.\end{cases}
\]
On one side of $1/2$ the image distance is exactly $2|s-t|$. On opposite sides it is the larger of the two radii, whose sum is $2|s-t|$. Thus for all $s,t$,
\[
 |s-t|\le d(f_*(s),f_*(t))\le2|s-t|.
\]
The upper bound is attained by $s=1/2,t=2/3$, and the lower bound by $s=1/3,t=2/3$. The forward Lipschitz constant is therefore two and the inverse Lipschitz constant is one. The map is an embedding of distortion exactly two. Its image contains the apex but no positive point of the third ray, and such points lie arbitrarily close to the apex. The image is not open. This proves sharpness even under $\mathrm{NP}_1$.
□

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6863191e4bf1494f65f86d6886c5417756e60c3f/results/analysis/banakh-repovs-zarichnyi-distortion-two-open-arcs/lean) verifies the theorem for arbitrary locally connected metric spaces, with the original four-point predicate, the extended ratio-product distortion and the actual open-embedding conclusion. It also verifies the reparameterized triode example, including its metric, Nagata property, local connectedness, exact distortion and non-openness. No additional mathematical assumptions are used. Ten modules were independently replayed; twelve axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the nearest-parameter argument, revised proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal coverage, independently replaying ten modules. This is not human peer review.

## Revision history

This revision replaces the midpoint and rescaling argument by a direct two-step contradiction with both original Lipschitz constants. It also derives those constants from finite distortion and verifies the reparameterized sharpness example. The main theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/afd9e7084e08c0d84fb12b09bfb97b565366d521/results/analysis/banakh-repovs-zarichnyi-distortion-two-open-arcs/note.pdf).

## References

[1] Taras Banakh, Dušan Repovš and Ihor Zarichnyi. On metric spaces with the properties of de Groot and Nagata in dimension one. *Topology and its Applications*, 157(3):643–650, 2010. [doi:10.1016/j.topol.2009.11.005](https://doi.org/10.1016/j.topol.2009.11.005). [arXiv:0908.2227v3](https://arxiv.org/abs/0908.2227v3).
