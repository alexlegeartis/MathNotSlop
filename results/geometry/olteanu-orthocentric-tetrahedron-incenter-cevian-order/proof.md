# Ordering incenter distances and cevians in orthocentric tetrahedra (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

29 December 2026

## Abstract

In an orthocentric tetrahedron whose orthocenter is interior, the vertex-to-incenter distances and the lengths of the four complete incenter cevians are both oppositely ordered to the areas of the corresponding opposite faces, including all equality cases. This proves both inequalities and their converses in Olteanu's 2010 open problem. The key step is a positive algebraic expression in the barycentric coordinates of the orthocenter.

## The question

Let $ABCD$ be an orthocentric tetrahedron (its four altitudes meet at an orthocenter $H$) with $H$ in its interior. Write $I$ for the incenter, $S_A$ for the area of $BCD$, and $I_A$ for the intersection of the ray $AI$ with $BCD$; use analogous notation at the other vertices. Olteanu [1, p. 29] poses the following open problem (paraphrase translated from Romanian).

> Prove that the chains $AI\le BI\le CI\le DI$ and $AI_A\le BI_B\le CI_C\le DI_D$ hold if and only if $S_A\ge S_B\ge S_C\ge S_D$.

**Theorem.** Let $v_1,\ldots,v_4$ be the vertices of a nondegenerate orthocentric tetrahedron with interior orthocenter. For each $i$, let $S_i$ be the area of the opposite face and $W_i$ the intersection of the ray $v_iI$ with that face. For arbitrary indices $i,j$,

$$S_i\ge S_j\ \Longleftrightarrow\ |v_i-I|\le |v_j-I|\ \Longleftrightarrow\ |v_i-W_i|\le |v_j-W_j|.$$

Equality in any one comparison is equivalent to equality in both others.

## Barycentric coordinates

Place the origin at $H$ and let $x_i>0$ denote its barycentric coordinate at $v_i$, so $\sum_i x_i=1$ and $\sum_i x_iv_i=0$. Each $v_i$ is normal to the opposite face, and symmetry of the inner product shows that the distinct-vertex inner products have a common value $-c$. Taking the inner product of $\sum_i x_iv_i=0$ with $v_i$ gives $x_i|v_i|^2=c(1-x_i)$. Thus $c>0$ and $|v_i|^2=c(1/x_i-1)$. For any real $t_i$ with $\sum_i t_i=0$,

$$\left|\sum_i t_i v_i\right|^2=c\sum_i\frac{t_i^2}{x_i}.\tag{1}$$

This coordinate description is classical [2, Theorems 3.1 and 3.3] and is also used in a recent account [4, Lemma 2.1].

The opposite face has equation $v_i\cdot z=-c$. The altitude from $v_i$ therefore has length $\sqrt{c}/\sqrt{x_i(1-x_i)}$. If $V$ is the volume, put

$$a_i=\sqrt{x_i(1-x_i)},\qquad Z=\sum_{i=1}^{4}a_i.$$

Then $S_i=3Va_i/\sqrt{c}$. The barycentric coordinates of the incenter are proportional to the face areas [3, §2, Eq. (3)], hence $p_i=a_i/Z$ and $I=\sum_i p_i v_i$.

If $x_i>x_j$, then $a_i^2-a_j^2=(x_i-x_j)(1-x_i-x_j)>0$. It follows that the $x_i,a_i,p_i,S_i$ have the same ordering and equality cases. The function $f(t)=\sqrt{t(1-t)}$ is strictly concave on $[0,1]$ with $f(0)=0$, so $f(r)+f(s)>f(r+s)$ for positive $r,s$ with $r+s<1$. Applying this twice to the coordinates other than $x_i$ shows that $\sum_{j\ne i}a_j>f(1-x_i)=a_i$. Thus $p_i<1/2$ for every $i$.

## Distances to the incenter

Applying (1) to $v_i-I$ gives

$$\frac{|v_i-I|^2}{c}=\frac{1-2p_i}{x_i}+\sum_j\frac{p_j^2}{x_j}=\frac{1-2p_i}{x_i}+\frac3{Z^2}.$$

Because $1-2p_i>0$, increasing $x_i$ among the four coordinates strictly decreases the first term: if $x_i>x_j$, then $p_i>p_j$ and both positive factors $1-2p_i$ and $1/x_i$ are smaller. Equal coordinates give equal distances. This proves the first reverse ordering.

## Lengths of the complete cevians

The intersection $W_i$ is in the interior of the opposite face, since

$$I=p_i v_i+(1-p_i)W_i,\qquad W_i=\sum_{j\ne i}\frac{a_j}{Z-a_i}v_j.$$

Using (1) and $\sum_{j\ne i}(1-x_j)=2+x_i$ yields

$$\frac{|v_i-W_i|^2}{c}=\frac1{x_i}+\frac{2+x_i}{(Z-a_i)^2}.\tag{2}$$

The first term decreases with $x_i$, but the second increases; the following estimate shows that the decrease dominates.

Suppose $x=x_i>y=x_j$, and define

$$\begin{gathered}
a=\sqrt{x(1-x)},\ b=\sqrt{y(1-y)},\\
s=x+y,\quad u=1-s,\quad p=xy,\quad r=\sqrt{su},\\
R=\sum_{k\ne i,j}a_k.
\end{gathered}$$

Here $a>b>0$, $0<s,u<1$, $4p\le s^2$, and the same concavity argument gives $R\ge r$. The difference of the second terms in (2) equals

$$F(R)=\frac{2+x}{(b+R)^2}-\frac{2+y}{(a+R)^2}.$$

It is positive and strictly decreasing for $R\ge0$, as is seen by differentiating. The difference of the first terms equals $-(x-y)/p$. It therefore suffices to show

$$\begin{split}
p\big[(2+x)(a+r)^2-(2+y)(b+r)^2\big]\\
<(x-y)(a+r)^2(b+r)^2.
\end{split}\tag{3}$$

Set $A=a+b$, $q=\sqrt p$ and $k=\sqrt{p+u}$. Directly,

$$ab=qk,\qquad A^2=2p+su+2qk,\qquad\frac{a-b}{x-y}=\frac uA.$$

The right side of (3) minus the left, divided by $x-y$, is

$$\begin{split}
D={}&(qk+su+rA)^2\\
&-p\left[p+2u+2su+r\left(A+\frac{(4+s)u}{A}\right)\right].
\end{split}\tag{4}$$

For the second line use

$$\frac{x a^2-y b^2}{x-y}=su+p,\qquad
\frac{2[(2+x)a-(2+y)b]}{x-y}=A+\frac{(4+s)u}{A}.$$

Expanding (4) and substituting the identities above gives

$$\begin{split}
D&=-pu+4qk\,su+2s^2u^2+\frac rA Q,\\
Q&=(2qk+2su-p)A^2-p(4+s)u .
\end{split}\tag{5}$$

We show both contributions to $D$ are positive. As $qk\ge p$, for $s\ge1/4$,

$$-pu+4qk\,su+2s^2u^2\ge pu(4s-1)+2s^2u^2>0.$$

For $s<1/4$, use $u>3/4$ and $p\le s^2/4$ to get the lower bound $s^2u(2u-1/4)>0$.

For $Q$, note that $A^2\ge4p+su$ and $2qk+2su-p\ge p+2su>0$. Hence

$$\begin{aligned}
Q&\ge(p+2su)(4p+su)-p(4+s)u\\
 &=4p^2+(8s-4)pu+2s^2u^2.
\end{aligned}$$

If $s\ge1/2$, the right side is positive. If $s<1/2$, omit $8s\,pu$ and use $4p\le s^2$ to obtain

$$Q\ge4p^2-s^2u+2s^2u^2=4p^2+s^2u(2u-1)>0.$$

Consequently $D>0$, proving (3). This establishes that (2) is strictly smaller at $i$ than at $j$ when $x_i>x_j$. If $x_i=x_j$, equality follows directly from (2). Together with the first distance formula and the face-area ordering, this completes the proof.

## Related Work

The coordinate identities and area-weighted incenter formula used above are known. Edmonds, Hajja and Martini [2, 3] develop these identities for orthocentric simplices; their earlier article, §5, Eq. (20), also expresses general cevian lengths in barycentric coordinates. Dong Zhang [4, Lemma 2.1] gives equivalent coordinates for orthocentric tetrahedra. The contribution here is the strict pairwise order comparison, particularly the sign of (5); the coordinate representation itself is not new.

Olteanu [1, pp. 16–19] establishes analogous orders for medians, altitudes, and orthocenter distances and bounds aggregate incenter distances. The relation attributed on p. 28 to his 2006 work concerns other centers, not the incenter; the earlier publication was not available in full for this comparison. The general-simplex Steiner–Lehmus question discussed by Edmonds, Hajja and Martini [3] and Hajja [5] is distinct. A December 2026 preprint by He [6] concerns incidence of the incenter on the Euler line, rather than the two orders treated here. We make no assertion about tetrahedra with exterior orthocenter or general simplices.

## AI Usage

OpenAI Dot developed the proof, searched the primary source and related literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical derivation, exact historical statement, scoped priority and exposition. The review confirmed both inequalities, their converses and equality cases, and supplied additional related-work references. No formal verification is claimed.

## References

1. Marius Olteanu. [Asupra unor inegalități geometrice în tetraedre ortocentrice și oarecare](https://ssmr.ro/gazeta/gma/2010/gma1-2-2010-continut.pdf). *Gazeta Matematică*, Seria A, nos. 1–2 (2010), 15–29.
2. Allan L. Edmonds, Mowaffaq Hajja, and Horst Martini. Orthocentric simplices and their centers. *Results in Mathematics* 47 (2005), 266–295. [arXiv:math/0508080](https://arxiv.org/abs/math/0508080).
3. Allan L. Edmonds, Mowaffaq Hajja, and Horst Martini. Coincidences of simplex centers and related facial structures. *Beiträge zur Algebra und Geometrie* 46 (2005), 491–512. [arXiv:math/0411093v1](https://arxiv.org/abs/math/0411093v1).
4. Dong Zhang. [Five Theorems on the Orthocentric Tetrahedron](https://dongxiv.org/pdf/2610.0002.pdf). Preprint, 2026.
5. Mowaffaq Hajja. [A Short Trigonometric Proof of the Steiner–Lehmus Theorem](https://www.researchgate.net/publication/238114438_A_Short_Trigonometric_Proof_of_the_Steiner-Lehmus_Theorem). *Forum Geometricorum* 8 (2008), 39–42.
6. Zixuan He. A two-coordinate criterion for simplex Euler-line incidence. Preprint, 10 December 2026. [doi:10.5281/zenodo.25037002](https://doi.org/10.5281/zenodo.25037002).
