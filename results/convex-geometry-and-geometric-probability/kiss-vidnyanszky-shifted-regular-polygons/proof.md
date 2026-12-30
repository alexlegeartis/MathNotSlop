# An arithmetic criterion for shifted regular polygon unions (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For $k$ radially shifted copies of a unit regular $n$-gon, the perimeter-to-area ratio exceeds that of a single polygon precisely when $k>1$ and $k\equiv1\pmod n$, provided the shift is sufficiently small. This answers the question of Kiss and Vidnyánszky from 2014. In the coprime case the perimeter is constant and the area is an explicit quadratic in the shift throughout the admissible boundary-pattern-preserving regime. For repeated orientations, the ratio strictly decreases near the concentric configuration.

## Question and result
Kiss and Vidnyánszky ([Kiss–Vidnyánszky 2014](https://arxiv.org/abs/1402.5452); [Kiss–Vidnyánszky 2015](https://doi.org/10.1007/s00454-015-9688-8)) asked in Question 4.2 of their first preprint (February 2014):

> Is it true that a shifted $(k,n)$-setup yields a counterexample iff $k>1$ and $k\equiv 1\pmod n$?

Here a counterexample means a union with strictly larger perimeter-to-area ratio than one regular unit-side polygon. Conjecture 4.1 is the special case $k=n+1$. The June 2014 revision restricts Conjectures 4.1 and 4.2 to the pattern-preserving construction of Definitions 2.1–2.3, where $k,n$ are coprime.

Write $u(\theta)=(\cos\theta,\sin\theta)$, $R=1/(2\sin(\pi/n))$ and $a=R\cos(\pi/n)$. For integers $n\ge3$, $k\ge1$, let $P_l$ have vertices $R u(2\pi l/k+2\pi h/n)$, $0\le h<n$, and put
$$
 U_t=\bigcup_{l=0}^{k-1} (P_l+t u(2\pi l/k)).
$$
Up to overall rotation, this is the construction of the first preprint: the radial farthest vertex condition forces the positive radial vertex, because the centered vertices sum to zero. The revised definition uses $t=\varepsilon R$ and a regular $k$-gon of marked radial vertices. Denote the area and perimeter by $A(t),L(t)$; the single-polygon ratio is $2/a$.

**Theorem.**
For every $k,n$ as above and all sufficiently small $t>0$,
$$
 \frac{L(t)}{A(t)}>\frac2a
 \quad\Longleftrightarrow\quad k>1,\quad k\equiv1\pmod n.
$$
If $k>1$ is coprime to $n$, put $M=kn$, $\delta=2\pi/M$, $\alpha=2\pi/n$, $\gamma=\alpha-\delta$, and let $b$ be the inverse of $k$ modulo $n$, in $\{1,\ldots,n-1\}$. Throughout the admissible pattern-preserving regime,
$$
\begin{aligned}
 L(t)&=L(0)=2Ma\big[\tan(\alpha/2)-\tan(\gamma/2)\big],\\
 A(0)&=aL(0)/2,\\
 A(t)&=A(0)-\frac{Mt^2}{2\sin\gamma}
 \left[\cos\frac{2\pi(b-1)}n-\cos\gamma\right].
\end{aligned}
$$
For $k>1$ not congruent to $1$ modulo $n$ the ratio is strictly smaller in the stated regimes. For $k=1$ it is constant.


## The concentric boundary
Suppose first that $\gcd(k,n)=1$ and $k>1$. The polar angles of the $M$ distinct vertices are $\theta_j=j\delta$, since $(l,h)\mapsto nl+kh\pmod M$ is bijective. Along a ray at angular distance $s\in[0,\alpha/2]$ from the nearest vertex of a particular polygon its radial length is $a/\cos(\alpha/2-s)$, decreasing strictly in $s$. Thus the union chooses the polygon with the nearest vertex of the full regular $M$-gon. Between $\theta_j-\delta/2$ and $\theta_j+\delta/2$ its boundary follows the two edges meeting there, switching polygons on the intervening bisector. All exposed pieces have positive length, and at a switch only the two closest-vertex polygons are active. The ordered outward unit normals near vertex $j$ are
$$
 \nu_j^- =u(\theta_j-\alpha/2),\qquad
 \nu_j^+ =u(\theta_j+\alpha/2).
$$
The successive signed turns are $\alpha$ at a vertex and $-\gamma$ between polygons. Both are nonzero and of magnitude less than $\pi$.

The strict comparisons and transverse intersections persist under sufficiently small shifts. More generally, under the continuous pattern-preserving translations in Definition 2.2, the vertex count and boundary incidences are preserved and no vertex lies on another polygon's side. The active edge identities cannot change without a vertex-on-side event or a disappearing boundary piece. Consequently the same cyclic sequence of edge-line normals and turns applies throughout the admitted regime.

## Area and perimeter in line coordinates
Label the $2M$ boundary pieces cyclically by $i$. Use their outward normals $\nu_i$, signed line offsets $h_i$, and signed turns $\varphi_i$ from $\nu_i$ to $\nu_{i+1}$. On line $i$, relative to $h_i\nu_i$, the coordinate of the next junction in the positively rotated direction $J\nu_i$ is $(h_{i+1}-h_i\cos\varphi_i)/\sin\varphi_i$. Subtracting the previous junction's coordinate gives the positive oriented length
$$
 \ell_i=\frac{h_{i-1}-h_i\cos\varphi_{i-1}}{\sin\varphi_{i-1}}
 +\frac{h_{i+1}-h_i\cos\varphi_i}{\sin\varphi_i}.
$$
In particular the sine of a concave turn is *not* replaced by its absolute value. Summing and using that every piece meets one convex and one concave turn yields
$$
 L=\big[\tan(\alpha/2)-\tan(\gamma/2)\big]\sum_i h_i.
$$
Green's theorem gives the signed polygon area $A=\frac12\sum_i h_i\ell_i$, so
$$
 A(h)=\sum_i
 \frac{2h_i h_{i+1}-\cos\varphi_i(h_i^2+h_{i+1}^2)}
 {2\sin\varphi_i}.
\tag{1}
$$
This holds also without assuming the origin is interior.

Write $h_i=a+s_i$. Each outward normal of each polygon appears twice, once near either endpoint of its side. Their sum within that polygon is zero, so $\sum_i s_i=0$. Hence $L$ is constant with the stated value, and $A(0)=aL(0)/2$. The linear term of (1) is $a[\tan(\alpha/2)-\tan(\gamma/2)]\sum_i s_i=0$. The change in area is therefore the homogeneous quadratic (1) evaluated at $s$.

## Evaluation using a modular inverse
From $j=nl+kh\pmod M$ we have $h\equiv bj\pmod n$. Put $z_j=2\pi bj/n$ modulo $2\pi$. The shifted line offsets at vertex $j$ are
$$
 s_j^-=t\cos(z_j-\alpha/2),\qquad
 s_j^+=t\cos(z_j+\alpha/2).
$$
There are $M$ convex corners from $s_j^-$ to $s_j^+$ and $M$ concave corners from $s_j^+$ to $s_{j+1}^-$. As $j$ varies, the phases $z_j$ visit each $n$th-root angle exactly $k$ times. Since $n\ge3$ and $b$ is a unit, $\sum_j e^{2iz_j}=0$. Consequently
$$
 \sum_j\cos^2(z_j+c)=M/2,\qquad
 \sum_j\cos(z_j+c)\cos(z_j+d)=\frac M2\cos(c-d).
$$
The sum of the numerators in (1) at convex corners is $Mt^2\cos\alpha-Mt^2\cos\alpha=0$. At concave corners, $z_{j+1}=z_j+2\pi b/n$, giving the numerator sum $Mt^2[\cos(2\pi(b-1)/n)-\cos\gamma]$ and denominator $-2\sin\gamma$. This proves the claimed area formula.

Now $0<\gamma<2\pi/n\le2\pi/3$. For $b=1$ the bracket is positive. Otherwise the folded angular distance of $2\pi(b-1)/n$ from zero modulo $2\pi$ is at least $2\pi/n$, so the bracket is strictly negative. The area and perimeter are positive and $A(0)=aL(0)/2$. Thus the ratio strictly increases exactly when $b=1$, equivalently $k\equiv1\pmod n$.

## Repeated orientations in the first formulation
Let $g=\gcd(k,n)>1$, $m=k/g$. The concentric polygons form $m$ distinct orientation groups, each of $g$ identical copies: $P_l=P_{l'}$ exactly when $l-l'$ is divisible by $m$. The shift vectors $v$ within a group are the $g$ equally spaced unit vectors and sum to zero. The $mn$ distinct vertices of the unshifted union again form a regular polygon, with positive-length exposed edges by the nearest-vertex argument (also when $m=1$).

Except for finitely many vertex and junction ray directions, there is a strictly unique active orientation group and active outward side normal $\nu$ of the concentric union. Fix such a ray of angle $\theta$. For sufficiently small $t$, strict inequalities preserve the active group and its active side in each translated copy. The union selects the largest radial length
$$
 r_t(\theta)=\frac{a+tq_\nu}{\cos(\theta-\arg\nu)},
 \qquad q_\nu=\max_{v\text{ in group}}v\cdot\nu\ge0.
$$
At least one exposed edge has $q_\nu>0$: if every exposed edge of one group had $q_\nu=0$, all products $v\cdot\nu$ would be nonpositive and their average zero; hence they would all vanish. The group's regular outward normals span $\mathbb R^2$, contradicting $|v|=1$.

For $0<t<a/2$, every translated polygon contains the ball of radius $a-t$, and the union lies in the disk of radius $R+t$. Its radial boundary is a continuous piecewise-smooth parameterization of the star-shaped polygon boundary. For almost every $\theta$ let $h_t$ and $\nu_t$ be the active edge-line offset and normal, and put $w_t=h_t/\cos^2(\theta-\arg\nu_t)$. Differentiation along a straight piece gives the arclength density $w_t$, and $r_t^2=h_tw_t$. Thus
$$
 L(t)=\int_0^{2\pi}w_t\,d\theta,\qquad
 A(t)-\frac a2 L(t)=\frac12\int_0^{2\pi}(h_t-a)w_t\,d\theta.
$$
Here $|h_t-a|\le t$ and $\cos(\theta-\arg\nu_t)=h_t/r_t\ge(a-t)/(R+t)$, so $w_t$ is uniformly bounded. For each generic ray, $(h_t-a)/t=q_\nu$ eventually and $w_t\to w_0>0$. Dominated convergence gives
$$
 \lim_{t\downarrow0}\frac{A(t)-aL(t)/2}{t}
 =\frac12\int_0^{2\pi}q_\nu w_0\,d\theta>0,
$$
because an exposed edge with $q_\nu>0$ has a positive angular interval. Therefore $L(t)/A(t)<2/a$ for sufficiently small positive $t$. As $k\equiv1\pmod n$ entails coprimality, the broad first formulation follows. The single-copy case is translation invariance.

## Related results and scope
Gyenes ([Gyenes 2005](https://domotorp.web.elte.hu/z.pdf)) already established nonincrease for unions of translates of one regular polygon orientation or that orientation and its rotation by $\pi/n$ (Corollaries 6.10 and 6.11, pp. 21–22). In particular these cover nonincrease for the repeated-orientation construction with $m=1$ or $2$. His Proposition 8.2 and Theorem 8.1 give concentric square equality and the underlying radial-normal area identity. His later article ([Gyenes 2011](https://doi.org/10.1007/s00454-010-9321-9)) also proves boundedness for fixed polygons (Proposition 4.1). 

The original Kiss–Vidnyánszky paper ([Kiss–Vidnyánszky 2014](https://arxiv.org/abs/1402.5452)) already gives the concentric equality and constant-perimeter lemma (Lemmas 2.5 and 2.6 of v2), and proves counterexamples with five squares (Theorem 2.4) and four equilateral triangles (Theorem 2.8), the latter obtained by translating two of the triangles. These special results are not new here. Humke, Marcott, Mellem and Stiegler ([Humke et al. 2015a](https://arxiv.org/abs/1507.08536); [Humke et al. 2015b](https://doi.org/10.2140/involve.2015.8.875)) study bounds and perimeter/area derivative formulas specifically for squares. The signed line-coordinate identity itself is elementary; the additional content is its full quadratic evaluation for arbitrary coprime radial shifts, the modular-inverse sign criterion, and strict decrease for repeated orientations near zero.

This is one linked question family, since Conjecture 4.1 is included in Question/Conjecture 4.2. The broader noncoprime first formulation is answered locally, as stipulated by its small regular $k$-gon. No global optimum, minimum number of copies, higher-dimensional extension, or answer to the separate stadium-union Question 4.8 is claimed.

## AI Usage
OpenAI Dot developed the proof and exposition.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
