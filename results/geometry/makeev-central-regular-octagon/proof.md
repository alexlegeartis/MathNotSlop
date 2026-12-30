# A centrally symmetric convex body without an inscribed regular octagon in any central section (2016)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

There is a centrally symmetric convex body in three-dimensional Euclidean space, with analytic positively curved boundary, such that no plane through its center contains a regular octagon with all vertices on its boundary. The body can be taken arbitrarily close to a ball. A planar centering lemma reduces the inscription question to equal values of an even homogeneous polynomial on eight equally spaced points of a great circle. Two incompatible discrete Fourier coefficients give the obstruction. This refutes the central-octagon proposition posed by Makeev in 2016.

## Original question

In 2016 Makeev posed separately two inscription questions. The second asks whether the center of every centrally symmetric three-dimensional convex body lies in a plane section with an inscribed regular octagon. Inscription means that all vertices belong to the boundary; a convex body is compact and has nonempty interior. The English abstract states the second proposition as follows:

> … through the center of 3-dimensional centrally-symmetric convex body comes planar section with inscribed regular octagon?
>
> [Makeev (2016), p. 626](https://dspace.spbu.ru/server/api/core/bitstreams/4d0829ba-dd62-4f45-b281-6baa671b7655/content#page=3).

The original question is on p. 624 of [Planar sections of 3-dimensional cylinders](https://dspace.spbu.ru/server/api/core/bitstreams/4d0829ba-dd62-4f45-b281-6baa671b7655/content#page=1), Russian original [DOI 10.21638/11701/spbu01.2016.411](https://doi.org/10.21638/11701/spbu01.2016.411); see also the [English translation](https://doi.org/10.3103/S1063454116040099), pp. 359–360. Theorem 2, original p. 625, establishes the proposition for right cylinders with centrally symmetric bases of diameter $d$ and height at least $d\sqrt2$. We refute the unrestricted proposition.

## Main theorem

Write $X=(x,y,z)\in\mathbb R^3$, $w=x+iy$, $s=\|X\|$. Let $B$ be the Euclidean unit ball and put
$$
 \delta=10^{-4},\qquad \varepsilon=10^{-6},\qquad
 P(X)=s^4z^2+\delta\operatorname{Re}(w^6)
                 +\delta s^2z\operatorname{Im}(w^3).
$$
The centrally symmetric convex body
$$
 K=\{X\in 2B:\ \|X\|^2+\varepsilon P(X)\le1\}
$$
has analytic boundary and strictly positive principal curvatures, and no plane through $0$ cuts it in a figure with an inscribed regular octagon.

The obstruction is an even homogeneous polynomial of degree six. Homogeneity and the centering lemma let us work exactly on the unit sphere.

## Proof

### 1. Convexity, smoothness and central symmetry

In real-coordinate monomials the sum of absolute coefficients of $P$ is at most $9+\delta(32+12)<10$. For the first term this follows by expanding $(x^2+y^2+z^2)^2z^2$; for the real sixth power the absolute coefficient sum is $1+15+15+1=32$; for the last term the sum is at most $3(3+1)=12$. Every coordinate on $2B$ has absolute value at most $2$. Since all monomials have total degree six,
$$
 |P|\le 10\cdot 2^6=640,\qquad
 |\partial_i\partial_jP|\le 10\cdot6\cdot5\cdot2^4=4800.
$$
The symmetric Hessian has operator norm at most its maximum absolute row sum $14400$. For $F(X)=s^2+\varepsilon P(X)$, its Hessian on $2B$ is bounded below by $(2-14400\varepsilon)I>0$. Also $F(0)=0$, $F>1$ on the radius-two sphere, and $F$ is even. The sublevel set $K$ is thus a centrally symmetric compact convex body containing $0$ in its interior, lying in the interior of $2B$. Because $F$ is strictly convex, its only critical point is its minimum at $0$, and hence its boundary is the analytic regular level $F=1$. Its second fundamental form is positive definite with respect to the outward normal, by the Hessian bound. Replacing $\varepsilon$ by any smaller positive value preserves all arguments and gives convergence to the unit ball.

### 2. A planar center lemma

Let $C$ be any centrally symmetric planar convex body centered at $0$. Every regular octagon inscribed (in the vertices-on-boundary sense) in $C$ has center $0$.

Indeed write its vertices $p_j=c+r e_j$, $r>0$, where the $e_j$ are the eight equally spaced unit vectors of the plane. Suppose $c\ne0$. Choose $e_j$ within angle $\pi/8$ of $-c/\|c\|$. At the boundary point $p_j$, there exists a planar outward supporting unit normal $n$ to $C$. It also supports the inscribed polygon at $p_j$; every such normal lies within angle $\pi/8$ of $e_j$, since the normal cone of a regular octagon at a vertex is the angular interval between the two adjacent side normals. Thus the angle between $n$ and $-c$ is at most $\pi/4$, so $n\cdot c<0$.

Central symmetry of $C$ and the occurrence of $c-r e_j$ as the opposite octagon vertex imply $-c+r e_j\in C$. But
$$
 n\cdot((-c+r e_j)-(c+r e_j))=-2n\cdot c>0,
$$
contradicting support at $p_j$. Therefore $c=0$. Strict convexity is not needed for this lemma; its scope is a centrally symmetric planar body, not an arbitrary offset section of a centrally symmetric 3-body.

Now take any linear plane $L$ through $0$. Its section $K\cap L$ is a centrally symmetric planar convex body centered at $0$, with nonempty relative interior. If an inscribed regular octagon exists there, the lemma shows that its vertices are $r e_j$, and they lie on $\partial K$: the relative boundary of a section through an interior point agrees with the intersection with the ambient boundary (or directly, $F<1$ would give a relative neighborhood inside the section). Consequently
$$
 1=F(r e_j)=r^2+\varepsilon r^6 P(e_j).
$$
Since $r>0$, all eight values $P(e_j)$ must be equal. It remains to rule out equality for any eight equally spaced points on any great circle.

### 3. Exact spherical obstruction

Orient a normal of $L$ as $(t\cos\phi,t\sin\phi,h)$, with $t,h\ge0$, $t^2+h^2=1$. At $t=0$, choose any $\phi$. An orthonormal basis of the plane is
$$
 (h\cos\phi,h\sin\phi,-t),\quad(-\sin\phi,\cos\phi,0).
$$
Write $a=(1+h)/2$, $b=(h-1)/2$, so $a+|b|=1$ and $a|b|=t^2/4$. A unit vector of angle $\psi$ in that basis has
$$
 z=-t\cos\psi,\qquad
 w=e^{i\phi}(a e^{i\psi}+b e^{-i\psi}).
$$
The sample angles are $\psi_j=\theta+j\pi/4$, $j=0,\ldots,7$. On the unit sphere, $P=z^2+\delta\operatorname{Re}(w^6)+\delta z\operatorname{Im}(w^3)$. Set
$$
 V_k(g)=\frac18\sum_{j=0}^7g(\psi_j)e^{-ikj\pi/4}.
$$
If all samples are equal, $V_2=V_4=0$.

For clarity, let $A_k$ be the continuous Fourier coefficient of $\operatorname{Re}(w^6)$ at $e^{ik\psi}$, and $B_k$ the corresponding coefficient of $z\operatorname{Im}(w^3)$. The required coefficients are obtained by binomial expansion:
$$
\begin{aligned}
 A_2&=\tfrac{15}{2}(a^4b^2 e^{6i\phi}+a^2b^4e^{-6i\phi}),\\
 A_4&=3(a^5 b e^{6i\phi}+ab^5 e^{-6i\phi}),\\
 A_6&=\tfrac12(a^6e^{6i\phi}+b^6e^{-6i\phi}),\\
 B_2&=\tfrac{it}{4}((a^3+3a^2b)e^{3i\phi}
                         -(b^3+3ab^2)e^{-3i\phi}),\\
 B_4&=\tfrac{it}{4}(a^3e^{3i\phi}-b^3e^{-3i\phi}).
\end{aligned}
$$
For example, write $U=e^{i\psi}$. The mixed term is exactly
$$
 z\operatorname{Im}(w^3)=\frac{it}{4}(U+U^{-1})
 \big(e^{3i\phi}(aU+bU^{-1})^3-e^{-3i\phi}(aU^{-1}+bU)^3\big),
$$
which verifies both $B_2,B_4$, including signs. For real functions the negative-frequency coefficients are complex conjugates. The first term $z^2$ has positive frequency 2 coefficient $t^2/4$.

Eight equally spaced samples identify Fourier frequencies congruent modulo 8, because the sum of eight roots of unity is zero unless the exponent is divisible by 8. Therefore
$$
 \begin{split}
 V_2&=(t^2/4+\delta A_2+\delta B_2)e^{2i\theta}
                   +\delta\overline{A_6}e^{-6i\theta},\\
 V_4&=2\delta\operatorname{Re}((A_4+B_4)e^{4i\theta}).
 \end{split}
$$
These are exact identities without any approximation. They include the $-6$ frequency alias in the second harmonic and the $\pm4$ aliases in the fourth harmonic.

The elementary bounds
$$
 |A_2|\le \tfrac{15}{2}a^2|b|^2(a^2+|b|^2)\le\tfrac{15}{32}t^4,
 \quad |A_6|\le\tfrac12,\quad |B_2|\le\tfrac t4
$$
follow from $a+|b|=1$, $a|b|=t^2/4$, and
$$
 |a^3+3a^2b|+|b^3+3ab^2|\le(a+|b|)^3=1.
$$
If $V_2=0$ then
$$
 \frac{t^2}{4}\le\delta\Big(\frac{15}{32}t^4+\frac t4+\frac12\Big)
 \le\frac{39}{32}\delta,
$$
so $t^2\le39\delta/8<1/400$. Also $t=0$ is impossible: then $a=1,b=0$, $A_2=B_2=0$, and $V_2=\delta e^{-6i(\theta+\phi)}/2\ne0$. Thus
$$
 0<t<1/20,\qquad a>99/100,\quad |b|<1/100.
$$

Put $D=4\theta+3\phi$, $Z=e^{2iD}$. Multiplication of the equality $V_2=0$ by $e^{6i(\theta+\phi)}$ gives
$$
 0=Z(t^2/4+\delta A_2+\delta B_2)
     +\frac{\delta}{2}(a^6+b^6 e^{12i\phi}).
$$
If $|\sin D|\le1/2$ then $\operatorname{Re}Z=1-2\sin^2D\ge1/2$. The real part of the right side is bounded below by
$$
 \frac{t^2}{8}-\delta(|A_2|+|B_2|)
       +\frac{\delta}{2}(a^6-|b|^6)>0.
$$
For the last strict inequality, $a>99/100, |b|<1/100$ give $(a^6-|b|^6)/2>2/5$, and $t<1/20$ gives $|A_2|+|B_2|\le15/(32\cdot20^4)+1/80<1/50$. This contradiction establishes
$$
 |\sin D|>1/2.
$$
The fourth coefficient now cannot vanish. Indeed
$$
\begin{aligned}
 |2\operatorname{Re}(B_4e^{4i\theta})|
 &=\frac t2\left|a^3\sin D-b^3\sin(4\theta-3\phi)\right|\\
 &\ge\frac t2(a^3|\sin D|-|b|^3)
 >\frac t2\left(\frac{(99/100)^3}{2}-(1/100)^3\right)
 >\frac{6}{25}t .
\end{aligned}
$$
On the other hand
$$
 |2\operatorname{Re}(A_4e^{4i\theta})|
 \le 2|A_4|\le6a|b|(a^4+|b|^4)
 \le\tfrac32 t^2<\tfrac3{40}t.
$$
Since $6/25>3/40$, the two terms in $V_4$ cannot cancel. Therefore $V_2,V_4$ cannot both be zero. No such centered octagon exists in any central section of $K$, and the main theorem follows.


## Related Work

Böhme (1958) and Grünbaum (1959) proved the affine-regular octagon inscription used by Makeev (2016, p. 625) for cylinders. In particular every central section of a centrally symmetric body has an inscribed affine-regular octagon. Makeev's earlier results also provide affine-regular octagon sections ([1995, Theorems 2–3](https://www.mathnet.ru/eng/znsl3757)) and centered affine inscriptions in dimension four ([1997/2000](https://doi.org/10.1007/s10958-000-0013-5)). The present result concerns Euclidean regularity, not affine regularity.

The equal-value problem on a sphere belongs to the circle of questions studied by [Makeev (1989/1990)](https://doi.org/10.1070/SM1990v066n02ABEH001179). Karasev's negative result for four points on a circle ([2010, Conjecture 2 and §2](https://arxiv.org/pdf/1002.4070v2#page=1)) uses a different, non-even function and an irregular four-point configuration; it does not address the fixed regular octagon for even functions.

The Fourier-sampling approach here extends the earlier [hexagon obstruction](https://mathnotslop.github.io/notes/makeev-central-regular-hexagon/), which answered Makeev's [1994 cyclic-polygon question](https://doi.org/10.1007/BF02112484) and the first proposition of his 2016 note. That construction was not centrally symmetric and expressly left the octagon question untouched. The even homogeneous degree-six polynomial, exact centering lemma and different Fourier aliases are the additional ingredients required here. The recent work of [David de Oliveira and Khovanova (2026, Table 1 and Appendix B.9)](https://arxiv.org/abs/2612.09974v1) classifies regular polygons inscribed in the unit cube, including two possible octagon sizes; the cube is a particular body rather than the general class considered here. We make no claim about octagons in noncentral sections or the earlier hexagon question.

## AI Usage

OpenAI Dot developed the polynomial construction, geometric centering argument and exact Fourier proof, and prepared the exposition.

## AI Reviewers

An independent AI review checked the exact original proposition, centering lemma, convexity and curvature bounds, every Fourier coefficient and inequality, and the relevant prior work and scope.

## References

- V. V. Makeev, [Planar sections of 3-dimensional cylinders](https://dspace.spbu.ru/server/api/core/bitstreams/4d0829ba-dd62-4f45-b281-6baa671b7655/content), *Vestnik of Saint Petersburg University, Series 1: Mathematics, Mechanics, Astronomy* 3 (61), no. 4 (2016), 624–626. [DOI 10.21638/11701/spbu01.2016.411](https://doi.org/10.21638/11701/spbu01.2016.411). English translation, *Vestnik St. Petersburg University, Mathematics* 49 (2016), 359–360, [DOI 10.3103/S1063454116040099](https://doi.org/10.3103/S1063454116040099).
- W. Böhme, *Ein Satz über ebene konvexe Figuren*, *Mathematisch-Physikalische Semesterberichte* 6 (1958), 153–156.
- B. Grünbaum, *Affine-regular polygons inscribed in plane convex sets*, *Riveon Lematimatika* 13 (1959), 20–24.
- V. V. Makeev, [Affine-inscribed and affine-circumscribed polygons and polytopes](https://www.mathnet.ru/eng/znsl3757), *Zapiski Nauchnykh Seminarov POMI* 231 (1995), 286–298; English translation *Journal of Mathematical Sciences* 91 (1998), 3518–3525, [DOI 10.1007/BF02434930](https://doi.org/10.1007/BF02434930).
- V. V. Makeev, *On approximation of the plane sections of convex bodies*, *Journal of Mathematical Sciences* 100 (2000), 2297–2302, [DOI 10.1007/s10958-000-0013-5](https://doi.org/10.1007/s10958-000-0013-5), original Russian version 1997.
- V. V. Makeev, *The Knaster problem and almost spherical sections*, *Mathematics of the USSR-Sbornik* 66 (1990), 431–438, [DOI 10.1070/SM1990v066n02ABEH001179](https://doi.org/10.1070/SM1990v066n02ABEH001179), original Russian version 1989.
- R. N. Karasev, *A note on Makeev’s conjectures*, *Journal of Mathematical Sciences* 212 (2016), 521–526, [DOI 10.1007/s10958-016-2679-3](https://doi.org/10.1007/s10958-016-2679-3), [arXiv:1002.4070v2](https://arxiv.org/abs/1002.4070v2).
- A. Kravatskiy, [A central section need not inscribe a regular hexagon](https://mathnotslop.github.io/notes/makeev-central-regular-hexagon/), 2026.
- V. V. Makeev, *Inscribed and circumscribed polyhedra of a convex body*, *Mathematical Notes* 55 (1994), 423–425, [DOI 10.1007/BF02112484](https://doi.org/10.1007/BF02112484).
- I. F. David de Oliveira and T. Khovanova, *How many different regular $n$-gons can be inscribed in a cube?*, [arXiv:2612.09974v1](https://arxiv.org/abs/2612.09974v1), 2026.
