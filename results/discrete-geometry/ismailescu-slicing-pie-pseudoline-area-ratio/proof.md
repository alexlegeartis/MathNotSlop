# Uniformly balanced one-extremum pseudoline arrangements (2003)

## Original question

Dan Ismailescu, Slicing the Pie, Discrete & Computational Geometry 30 (2003), 263–276, Conjecture 3, pp. 271–272. The author manuscript, dated July 4, 2001, has the same question on p. 10; the publication year is 2003.

Let \(n-1\) differentiable functions \(f_i:[0,\pi]\to(-1,1)\) each have at most one local extremum in \((0,\pi)\). Suppose that every pair intersects exactly once and properly crosses at its intersection, and no three graphs meet. If \(b_1,\ldots,b_p\) are the areas of the \(p=1+n(n-1)/2\) cells of the rectangle, must \(\max b_i/\min b_i\to\infty\) as \(n\to\infty\)?

> “we have \(\max b_i/\min b_i\to\infty\) as \(n\to\infty\).” (Conjecture 3, p. 272; hypotheses p. 271.)

## Result

For every odd n≥9, admissible C¹ pseudoline arrangements have all cell areas comparable to n⁻²; the largest-to-smallest ratio is at most 768π. Thus Conjecture 3 is false.

## Proof

Let \(N=n-1=2m\), \(\delta=2\pi/N=\pi/m\), \(\eta=\delta^2/100\), and for \(0\le t\le\pi\) set
\[
 W(t)=\min\left\{1,\frac{16}{\delta}
 \max\{0,\min(t,\pi-t)-\delta/2\}\right\}+\delta\sin t,\qquad
 \lambda=\frac{2-2\eta}{\int_0^\pi W},\quad
 H(t)=1-\eta-\lambda\int_0^tW.
\]
The continuous \(W\) is symmetric, positive in the interior and zero at both endpoints. Hence \(H\) is strictly decreasing and \(C^1\), with \(H(0)=1-\eta\), \(H(\pi)=-1+\eta\) and \(H(\pi-t)=-H(t)\). Since \(\delta\le\pi/4\), the interval \(J=[9\delta/16,\pi-9\delta/16]\) has length at least \(\pi/2\), where \(W\ge1\); also \(\int W\le\pi+2\delta<2\pi\), \(2-2\eta>1\) and \(\sup W\le1+\delta\). Consequently
\[
 \frac1{2\pi}\le\lambda\le\frac4\pi,\quad
 0\le-H'(t)<3,\quad -H'(t)\ge\frac1{2\pi}\quad(t\in J).
\]
For \(0\le t\le\delta/2\) the first term of \(W\) vanishes, giving \(W(t)\le\delta\) and
\[
 \eta\le1-H(t)\le\eta+(2/\pi)\delta^2.
\]

Let \(h(s)=H(\operatorname{dist}(s,2\pi\mathbb Z))\) be even and \(2\pi\)-periodic. It is \(C^1\) because \(H'=0\) at both turning points of the distance function. It is strictly monotone between extrema, which are spaced by \(\pi\). Put \(f_i(x)=h(x+\delta/4+i\delta)\) for \(0\le i<N\) and \(0\le x\le\pi\). These functions have the required range and at most one interior extremum each. For distinct \(i,j\), equality of function values means equal circular distances and hence opposite phases modulo \(2\pi\):
\[
 2x+\delta/2+(i+j)\delta=2k\pi.
\]
There is exactly one solution in \((0,\pi)\), the endpoints being excluded by the half-step shift. Their distance derivatives are opposite and \(H'<0\) at the common distance, which lies strictly in \((0,\pi)\). Thus the intersection is transversal. No triple can meet, since at most two distinct phases have a given circular distance.

For \(s=x+\delta/4\), set \(u=\operatorname{dist}(s,\delta\mathbb Z)\in[0,\delta/2]\). The ordered distances are
\[
 d_1=u,\quad d_{2j}=j\delta-u,\quad d_{2j+1}=j\delta+u
 \quad(1\le j\le m-1),\quad d_N=\pi-u.
\]
This follows by translating the phases by a multiple of \(\delta\) and reflecting them so the first phase is \(u\). The index of a rank band, the number of graphs above a point, is constant on every component. Each interior band \(H(d_{r+1})<y<H(d_r)\) has exactly one connected component over each interval of positive gap: the continuous middle curve and vertical segments provide paths, and no rank-\(r\) path can traverse a zero-gap abscissa.

An odd rank \(r=2j+1\) corresponds to the distance interval \([j\delta+u,(j+1)\delta-u]\), with zero exactly at \(u=\delta/2\). An even rank \(r=2j\) corresponds to \([j\delta-u,j\delta+u]\), with zero exactly at \(u=0\). Each rank has \(m+1\) components, with full lengths \(\delta\) and two truncated lengths \(\delta/4,3\delta/4\) since \(s\) runs from \(\delta/4\) to \(m\delta+\delta/4\). There are two connected exterior bands. The total is \(2+(N-1)(m+1)=1+N(N+1)/2\). Boundary closures do not change areas.

All internal gap distance lengths are at most \(\delta\), so heights are at most \(3\delta\), and areas at most \(3\delta^2\). Each odd component contains a horizontal subinterval of length \(\delta/16\) traversing \(u\in[\delta/4,5\delta/16]\) at unit speed, including the first truncated component (starts increasing at \(u=\delta/4\)) and last (starts decreasing at \(u=\delta/2\)). On it the odd distance interval overlaps \(J\) in length at least \(\delta/8\): for \(j=0\) its lower endpoint is below \(9\delta/16\) and upper endpoint at least \(11\delta/16\); \(j=m-1\) follows by reflection, and other intervals lie entirely in \(J\) with length at least \(3\delta/8\). Each even component similarly contains length \(\delta/16\) traversing \(u\in[3\delta/16,\delta/4]\), including the initial decreasing and final increasing truncated portions. Its distance interval lies entirely in \(J\) and has length at least \(3\delta/8\). Thus each chosen subinterval has height at least \(\delta/(16\pi)\), so internal cell areas are at least \(\delta^2/(256\pi)\).

The exterior band heights are both between \(\eta\) and \(\eta+(2/\pi)\delta^2\), using \(d_1=u\le\delta/2\), \(d_N=\pi-u\) and symmetry. Their areas are between \(\pi\eta\) and \(\pi\eta+2\delta^2\), satisfying the same bounds. Hence every cell has area between \(\delta^2/(256\pi)\) and \(3\delta^2\). The ratio is at most \(768\pi\) for every odd \(n\ge9\), which refutes the original claim. Some crossings have the same abscissa but different heights; the hypotheses permit this. No conclusion concerning straight lines, great circles, or an optimal constant is made.

## Related Work

[Ismailescu, Slicing the Pie (2003), Conjecture 3, pp. 271–272](https://doi.org/10.1007/s00454-003-0008-5). The dated author manuscript states the same question on p. 10; its date is July 4, 2001, not asserted to be its first public appearance.

Ismailescu’s Theorem 2 shows that \(n\) straight lines whose pairwise intersections lie inside the unit disk determine a cell of area at least \(\pi/(4n)\). In §5 he explains how Conjecture 3 would imply the great-circle conjecture (L. Fejes Tóth, *On spherical tilings generated by great circles*, Geometriae Dedicata 23 (1987), 67–71) by an area-preserving axial projection. [Bhowmick (2026), Theorem 2](https://arxiv.org/pdf/2611.15244v1#page=3) proves that the largest-to-smallest cell-area ratio exceeds \(13\) for sufficiently many great circles, while the conjectured divergence remains open. Our flattened translates are not generally projected great circles or straight lines; these results address separate classes.

## AI Usage

OpenAI Dot selected and checked the original question, developed the explicit profile and the proof, and compared the scope with earlier literature and solution registries.

## AI Reviewers

An independent OpenAI Dot researcher verified the primary source, the periodic differentiability and all crossing conditions, the rank-band component and area estimates including truncated boundary cells, and the scoped priority searches. No human or proof-assistant verification is claimed.
