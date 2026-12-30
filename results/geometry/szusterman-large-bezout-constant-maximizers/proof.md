# Maximizers of the Large Mixed-Volume Bézout Constant (2024)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $b(K)$ be the large affine-invariant constant in the mixed-volume Bézout inequality for a convex body $K\subset\mathbb R^n$. The bound $b(K)\le n$ is known, as is equality for cylinders over arbitrary convex bases. We prove that these affine prisms are the only maximizers. The argument reduces equality to the relative inradius of a segment, and then to constancy of the parallel chord length. This completes the characterization asked for by Szusterman in 2024. The planar conclusion also follows from her earlier characterization for the smaller Bézout constant; the remaining classification is in dimensions $n\ge3$.

## Original question

For $n\ge2$, let $K\subset\mathbb R^n$ be a compact convex body with nonempty interior. Write $V(A_1,\ldots,A_n)$ for mixed volume, normalized so that $V(K[n])=|K|$, the $n$-dimensional volume. Repeated arguments are abbreviated by $K[j]$. Define $b(K)$ as the least constant $b\ge1$ such that
$$
 |K| V(A_1,\ldots,A_n)
 \le b\,V(A_1,K[n-1])V(K,A_2,\ldots,A_n)
 \tag{1}
$$
for all nonempty compact convex sets $A_1,\ldots,A_n$, including those of lower dimension. Equivalently, it is the supremum of the ratios in (1) with positive denominator. Requiring all test sets to have interior gives the same supremum by replacing each $A_i$ by $A_i+\varepsilon B$ and taking $\varepsilon\downarrow0$, where $B$ is the Euclidean unit ball. The ratio is invariant under invertible affine transformations.

The bound $b(K)\le n$ and its sharpness for cylinders are established in work of [Xiao (2019)](https://arxiv.org/abs/1704.00883) and [Saroglou–Soprunov–Zvavitch (2019), Section 6](https://arxiv.org/pdf/1801.02675v1#page=17). [Szusterman (2024; 2023 preprint), Proposition 2 and Question 1](https://arxiv.org/pdf/2304.00366v1) asks whether the cube is the unique maximizer modulo affine transformations. The earlier cylinder result already answers that existence question negatively for $n\ge3$.

Szusterman subsequently asks for the complete classification. Her [abstract](https://www.mathematics.uni-bonn.de/him/video-recordings/tp_2024_01_ws_1_video) for the Hausdorff Institute workshop of 19–23 February 2024 singles out the larger of the two affine-invariant Bézout constants and states:
> finding all the maximizers remains open.
>
> — [Szusterman, *Extremizers in Fenchel and Bezout-type inequalities*, workshop abstract, p. 5, February 2024](https://www.mathematics.uni-bonn.de/him/assets/2024/abstracts_ws-feb_asymptotics_him_5.pdf/%40%40download/file/abstracts_WS-FEB_Asymptotics_HIM_5.pdf#page=5)

The same question appears in her [Oberwolfach Report 51/2023 contribution (published 2024), p. 2920](https://publications.mfo.de/bitstream/handle/mfo/4100/OWR_2023_51.pdf?sequence=4#page=18) on the Oberwolfach workshop held from 29 October to 3 November 2023, published on 23 July 2024. The February abstract is the first verified public statement of this complete question. Here we address that characterization, not the earlier existence of a non-cube maximizer.

**Theorem.**

For every $n\ge2$, the equality $b(K)=n$ holds if and only if $K$ is an invertible affine image of $P\times[0,1]$ for an $(n-1)$-dimensional convex body $P$.

In particular, in the plane the maximizers are precisely parallelograms.

## Relative inradius and its equality cases

For a nonempty compact convex set $L$ of positive diameter, let
$$
 r(K,L)=\max\{t\ge0:\;x+tL\subset K\text{ for some }x\in\mathbb R^n\}.
$$
It is positive and finite by the interior of $K$ and the positive diameter of $L$, and compactness ensures that the maximum is attained. Put $W_K(L)=V(L,K[n-1])$. This is strictly positive by monotonicity, since $L$ contains a nonzero segment and $K$ contains a ball.

**Lemma.**

For every such $L$,
$$
 r(K,L)W_K(L)\ge |K|/n.
 \tag{2}
$$
Equality holds precisely if $L$ is a segment and the fibers of $K$ parallel to $L$ all have the same length, in which case $K$ is an affine prism.

The weak inradius bound is classical, and the stronger earlier inequality of [Saorín Gómez (2013), Corollary 3.1, equation (3.3)](https://user.math.uni-bremen.de/esaoring/BSineq%20rev.pdf) already provides a strict second mixed-volume correction for full-dimensional $L$. We give the equality argument directly, allowing degenerate $L$, which are essential in the application.

Translate $L$ so $0\in L$, put $r=r(K,L)$ and $K_t=K\ominus tL=\{x:x+tL\subset K\}$ for $0\le t\le r$. The sets are nonempty, nested and satisfy $K_t+tL\subset K$. If $z\in K_r$ and $x_0+\rho B\subset K$ with $\rho>0$, convexity gives
$$
 (1-t/r)(x_0+\rho B)+(t/r)z\subset K_t.
$$
Thus $K_t$ has interior for $t<r$, whereas $K_r$ cannot have interior (otherwise a small translate of $\delta L$ would fit in $K_r$ and contradict maximality of $r$). Consequently $|K_r|=0$.

For $0\le t<s<r$, mixing $x\in K_t$ with $z\in K_r$ in proportion $\lambda=(s-t)/(r-t)$ gives $(1-\lambda)x+\lambda z\in K_s$. Hence
$$
 d_H(K_t,K_s)\le \frac{s-t}{r-t}\operatorname{diam}K .
$$
This proves local Hausdorff Lipschitz continuity below $r$. The volume is locally Lipschitz there as well, by the inclusion $K_s\subset K_t\subset K_s+d_H(K_t,K_s)B$ and the Steiner volume polynomial, whose coefficients are bounded by monotonicity. At $r$ the Hausdorff convergence follows from nestedness and compactness, with $\bigcap_{t<r}K_t=K_r$.

For a continuous function $g$ on the unit sphere write $[g]=\{x:\langle x,u\rangle\le g(u)\text{ for every }u\in S^{n-1}\}$. With $h_Q$ the support function of $Q$, the identity
$$
 K_{t+h}=(K\ominus tL)\ominus hL=[h_{K_t}-h h_L]
$$
holds for $h>0$ whenever $t+h\le r$. Aleksandrov's first variation of volume for Wulff shapes [Schneider (2014), Lemma 7.5.3](https://doi.org/10.1017/CBO9781139003858), applied with the continuous function $-h_L$ to the full-dimensional body $K_t$, gives
$$
 \frac{d^+}{dt}|K_t|=-\int_{S^{n-1}} h_L\,dS_{K_t}
                    =-nV(L,K_t[n-1]),
 \qquad t<r,
$$
where $S_{K_t}$ is its surface area measure. Local absolute continuity and the endpoint volume zero now imply
$$
 |K|=n\int_0^r V(L,K_t[n-1])\,dt .
 \tag{3}
$$
This integral identity for inner parallel bodies is also recorded in [Saorín Gómez (2013), equation (2.3)](https://user.math.uni-bremen.de/esaoring/BSineq%20rev.pdf) and in [Langharst–Wang (2026), Proposition 2.2 and Lemma 2.3](https://arxiv.org/pdf/2609.20380v1) for full-dimensional gauges. The derivation above covers a lower-dimensional $L$ without an additional regularity assumption.

Monotonicity and $K_t\subset K$ give (2). If $\dim L\ge2$, then for each $0<t<r$ the inclusion $K_t+tL\subset K$ yields
$$
\begin{aligned}
 W_K(L)&\ge V(L,(K_t+tL)[n-1])\\
       &\ge V(L,K_t[n-1])+(n-1)t\,V(L[2],K_t[n-2])\\
       &> V(L,K_t[n-1]).
\end{aligned}
$$
For the strict inequality, choose two nonparallel segments in $L$ and $n-2$ segments in an inscribed ball of $K_t$, with directions completing a basis. Monotonicity bounds the last mixed volume below by the absolute determinant of these $n$ displacement vectors divided by $n!$, which is positive. For $n=2$ the two segments alone suffice. Equation (3) therefore gives strict inequality in (2) whenever $\dim L\ge2$.

Now suppose $L=[0,\ell u]$ with unit $u$ and $\ell>0$. Let $H=u^\perp$, and $P$ be the orthogonal projection of $K$ onto $H$. Write the fibers of $K$ as
$$
 K\cap(y+\mathbb Ru)=\{y+tu:a(y)\le t\le b(y)\},
 \qquad y\in P.
$$
Here $a$ is convex and $b$ concave, and both are continuous in the interior of $P$ relative to $H$. Let $m=\max_{y\in P}(b(y)-a(y))$, which is attained by compactness of $K$. We have $r=m/\ell$. Adding $tL$ lengthens every fiber by $t\ell$, so
$$
 |K+tL|=|K|+t\ell |P|_{n-1},
 \qquad nW_K(L)=\ell |P|_{n-1}.
$$
By Fubini, $|K|=\int_P(b-a)\le m |P|_{n-1}$. Equality in (2) thus holds precisely when this integral equals $m |P|_{n-1}$. In that case continuity gives $b-a=m$ throughout the relative interior of $P$. It follows that $a=b-m$ is both convex and concave there, hence affine. Extend it affinely to $H$ and set
$$
 K'=\{y+tu:y\in P,\ a(y)\le t\le a(y)+m\}.
$$
The two closed convex sets $K,K'$ agree over the relative interior of $P$. Every point of $K$ is the limit of such points by taking convex combinations with an interior point of $K$; conversely every point of $K'$ is the limit of points of $K'$ over the relative interior of $P$ by the affine formula. Hence $K=K'$, an affine prism. The same fiber formula proves the converse equality in (2) for a prism and a segment parallel to its sweep direction. This completes the proof of the lemma.

## Necessity and compactness

Following the normalization in [Szusterman (2024; 2023 preprint), Proposition 2](https://arxiv.org/pdf/2304.00366v1), for any $A_1=L$ of positive diameter, monotonicity and the inclusion of a translate of $r(K,L)L$ into $K$ give
$$
 r(K,L)V(L,A_2,\ldots,A_n)\le V(K,A_2,\ldots,A_n).
$$
In particular a zero denominator in (1) implies zero numerator; the same holds when $A_1$ is a point. The quotient for a positive denominator is at most
$$
 Q_K(L)=\frac{|K|}{r(K,L)W_K(L)} .
$$
Combining with (2) gives
$$
 b(K)\le \sup_{\operatorname{diam} L>0}Q_K(L)\le n.
 \tag{4}
$$

It is important that the middle supremum is attained, since no attainment of the original mixed-volume quotient is assumed. The product $r(K,L)W_K(L)$ is invariant under translations and positive rescalings of $L$. Normalize $0\in L$ and $\operatorname{diam}L=1$, so $L\subset B$. These convex sets form a compact family in the Hausdorff metric by Blaschke's selection theorem. The function $W_K$ is positive and continuous there.

To verify continuity of $r(K,L)$ on this family, fix $z_0+\rho B\subset K$ with $\rho>0$. For normalized $L$, $\rho\le r(K,L)\le\operatorname{diam}K$. If $L_j\to L$, take centers $x_j\in K$ with $x_j+r(K,L_j)L_j\subset K$. Along a subsequence realizing the upper limit, compactness permits taking a limit of the centers and radii, giving $\limsup_j r(K,L_j)\le r(K,L)$. Conversely for $x+rL\subset K$ and $0<\theta<1$, convexity gives
$$
 (1-\theta)x+\theta z_0+(1-\theta)rL+\theta\rho B\subset K.
$$
Since $L_j\subset L+\delta_j B$ with $\delta_j=d_H(L_j,L)\to0$, this same translate contains $(1-\theta)rL_j$ for large $j$. Thus $\liminf_j r(K,L_j)\ge(1-\theta)r$; let $\theta\downarrow0$. This proves continuity. The middle supremum in (4) is accordingly a maximum.

If $b(K)=n$, some nontrivial $L$ must satisfy $Q_K(L)=n$. the lemma makes $K$ an affine prism, proving necessity in the theorem.

## Sufficiency

For completeness, we recall the cylinder construction of Saroglou, Soprunov and Zvavitch [Saroglou–Soprunov–Zvavitch (2019), equations (6.1)–(6.2) and the following paragraph](https://arxiv.org/pdf/1801.02675v1#page=17). By affine invariance let $K=P+L$ with $P$ in an $(n-1)$-dimensional hyperplane $H$ and $L=[0,u]$ for a unit vector $u\perp H$. Choose $A_1=L$ and $A_2,\ldots,A_n$ independent segments in $H$. Then
$$
 V(K,A_2,\ldots,A_n)=V(L,A_2,\ldots,A_n)>0,
$$
since all entries of $V(P,A_2,\ldots,A_n)$ are contained in parallel translates of $H$. The identity $K+tL=P+(1+t)L$ gives
$$
 nV(L,K[n-1])=|K|
$$
by differentiation of the volume. The ratio in (1) is therefore $n$, and (4) proves $b(K)=n$. This completes the proof.

## Related work

The inradius argument extends the strictness already implicit in the Bonnesen-style inequality of [Saorín Gómez (2013), Corollary 3.1, equation (3.3)](https://user.math.uni-bremen.de/esaoring/BSineq%20rev.pdf). In our notation, for a full-dimensional gauge $E$, with $r=r(K,E)$, that result gives
$$
 |K|\le n r V(E,K[n-1])
 -n\sum_{j=2}^{n}\frac{r^j V(E[j],K[n-j])}{j(j-1)} .
$$
In particular its $j=2$ term, followed by $E=L+\varepsilon B$ and the continuity of $r$ (apply the preceding normalization to the approximating sets), also yields strictness for every $L$ of dimension at least two. The normalization in (4) is the one used for the known upper bound in Szusterman's Proposition 2. The above proof combines this relative-inradius control, compactness of normalized test sets, and the elementary segment equality characterization to obtain the complete classification of $K$. Neither the inequality nor the cylinder sufficiency result is claimed as new.

In dimension two $b=b_2$, where
$$
 b_2(K)=\sup_{A,C}
 \frac{|K|V(A,C,K[n-2])}
 {V(A,K[n-1])V(C,K[n-1])}
$$
over positive denominators. [Szusterman (2024; 2023 preprint), p. 11, after Lemma 3 and equation (19)](https://arxiv.org/pdf/2304.00366v1) already characterizes equality $b_2(K)=2$ by a projection identity for two segments. In dimension two this identity says that $K$ has the area of its circumscribed parallelogram with the corresponding two directions, hence $K$ is that parallelogram. Thus the planar case is already implied by her 2023 work, while the necessity in dimensions $n\ge3$ supplies the remaining all-maximizer classification.

[Ndiaye (2025)](https://doi.org/10.1007/s00454-024-00694-2) develops further Bézout inequalities involving mixed discriminants and Minkowski sums. [Langharst–Wang (2026)](https://arxiv.org/pdf/2609.20380v1) characterize the minimizers of the smaller constant $b_2$ as simplices. [Hug (2026), Section 9](https://arxiv.org/pdf/2612.43109v1) obtains sharp reverse Alexandrov–Fenchel inequalities and determines related constants for ellipsoids. These are different extremal questions. The theorem concerns only the maximizers of the large constant $b$; it asserts neither a characterization of the higher-dimensional maximizers of $b_2$ nor a quantitative stability theorem.

## AI Usage
OpenAI Dot developed the equality argument, searched the related literature, and prepared this note.

## AI Reviewers
Two separate OpenAI Dot reviewers independently checked the original question, the relative-inradius argument, the compactness and equality steps, and the related literature. The second review was blind to the first review's verdict. This is AI review, not human peer review or formal verification.
