# A universal seven-point threshold for Erdős's convex-figure function (1989)

Alexey Kravatskiy · [PDF](note.pdf) · [Lean proof and replay](lean/README.md)

Research led by OpenAI Dot and OpenAI Codex (GPT-6).

For a bounded planar convex figure \(F\) of area one and \(0<\alpha<1\), let \(S_\alpha(F)\) be the least positive integer \(n\) such that any \(n\) points inside or on the boundary of \(F\) contain a triple of area at most \(\alpha\). A collinear triple has area zero. In a letter of 29 December 1989, Erdős asked

> Is there an \(\alpha\) such that for all convex figures \(F\) of area 1 the function \(S_\alpha(F)\) takes on just one value?
>
> [Erdős in Soifer, *How Does One Cut a Triangle?*, 2nd ed., p. 122, Definition 10.1 and Problem 10.5 (2009)](https://doi.org/10.1007/978-0-387-74652-4_10)

**Theorem.** For every such figure and every \(\alpha\) in the closed interval
\[
 [1/9,\ 1/9+10^{-10}]
\]
we have \(S_\alpha(F)=7\).

Take \(K=\overline F\), still of area one since convex boundaries have area zero. The [Yang–Zeng seven-point theorem](https://doi.org/10.1007/978-1-4613-3557-3_14) gives a triangle of area at most \(1/9\) among any seven points. It remains to find six points whose twenty triangles all have area **strictly greater** than the upper endpoint. Any smaller subset will then work as well. We allow invertible affine changes of coordinates and measure triangle areas relative to the area of \(K\).

## Two bounds for each gap

By [Besicovitch's theorem](https://doi.org/10.1112/jlms/s1-23.3.237), there is an affine-regular hexagon with all six vertices on the boundary of \(K\). Normalize the hexagon to the vertices \(v_i=R^i(1,0)\), where \(R(x,y)=(-y,x+y)\) and indices are taken modulo six. Write \(V=2|K|\) in these coordinates. The hexagon has doubled area six, and each of its vertex triangles has doubled area at least one by integrality of the nonzero determinant.

Use the basis \(v_i,v_{i+1}\), of determinant one. The neighbors of \((1,0)\) are \((1,-1)\) and \((0,1)\). A supporting half-plane there therefore has the form \(x+(1-p_i)y\le1\), with \(0\le p_i\le1\). Fix one support at each vertex. The coordinates in the next basis are \((x+y,-x)\). The supports at the two ends of the edge give

\[
 x+y-1\le p_i y,\qquad x+y-1\le (1-p_{i+1})x.
\]

Inside the sector \(x,y\ge0\) we thus have \(x,y\le1\). The **cap** is the part of \(K\) in this sector with \(x+y\ge1\). It lies in both triangles on the edge with third vertices \((p_i,1)\) and \((1,1-p_{i+1})\). Its doubled area \(m_i\) satisfies
\[
 m_i\le p_i,\qquad m_i\le1-p_{i+1},\qquad
 V\le 6+\sum_i m_i\le9.
\]
The final inequality adds all twelve bounds and divides by two.

## When the hexagon is small

If \(V\le9-10^{-7}\), use the hexagon vertices. All relative areas are at least \(1/(9-10^{-7})>1/9+10^{-10}\).

Otherwise
\[
 \sum_i\big((p_i-m_i)+(1-p_{i+1}-m_i)\big)
 =6-2\sum_i m_i\le2\cdot10^{-7}.
\]
Every deficit is nonnegative, so \(|p_i+p_{i+1}-1|\le2\cdot10^{-7}\). Starting with \(p_0\ge1/2\) or \(p_0\le1/2\), we obtain three alternating indices with \(p_i\ge0.49\).

At each of these indices shrink the first bounding triangle about \((p_i,1)\) by a factor \(10^{-3}\). Its doubled area \(p_i\,10^{-6}\) exceeds \(p_i-m_i\), so it must meet the cap. A point \((x,y)\) in the intersection satisfies \(x\ge p_i-0.001>0.4\) and \(y\ge0.999\). The second support now gives
\[
 p_{i+1}x\le1-y\le0.001,\qquad
 p_{i+1}\le1/400,\qquad
 p_i\ge1-1/400-2\cdot10^{-7}.
\]
Thus both coordinates are in \([0.99,1]\). After a cyclic shift the three points are \(a,R^2 b,R^4 c\), with \(a,b,c\in[0.99,1]^2\). Their triangle \(T\subseteq K\) satisfies
\[
 2|T|=(a_1+b_1+b_2)(a_2+c_1+c_2)-(b_1-a_2)(c_2-a_1)
 \ge 2.97^2-0.01^2>17/2.
\]

In the standard triangle \(x,y\ge0,\ x+y\le1\) put the following points, with coordinates divided by eight, as in [Sudermann-Merx, Table 1](https://arxiv.org/pdf/2607.15021v3#page=4).
\[
 (2,0),\ (6,0),\ (0,3),\ (6,2),\ (0,8),\ (2,4).
\]
Before scaling, their twenty absolute determinants in lexicographic order are
\[
 12,8,32,16,16,10,8,36,16,8,\quad12,30,12,12,8,8,30,8,10,12.
\]
The least relative area is \(8/64=1/8\). Mapping these points affinely into \(T\) gives least relative area in \(K\) equal to
\[
 \frac{|T|}{8|K|}>\frac{17}{16\cdot9}>\frac19+10^{-10}.
\]
This proves the theorem at both endpoints and throughout the interval.

## Related Work

The classical two-thirds bound on the hexagon's area allows equality. Keeping the two deficits for each cap produces a quantitative bound directly, replacing the equality classification and compactness argument of the original note. See [Iurchenko, Theorem 2.1](https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/c5bcd749-7f3d-4435-ba3c-8dcb69197aa0/content#page=9) for the inscription theorem. [Zeng et al., (8)](https://doi.org/10.1007/978-3-030-41258-6_23) record the seven-point bound. [Georgiev et al., Problem 6.48](https://arxiv.org/html/2511.02864v3#S6.SS29) list the upper bounds \(1/6\) for six points and \(1/9\) for seven. For six points here we need a *lower* bound in each container. [Sudermann-Merx, §4](https://arxiv.org/pdf/2607.15021v3#page=5) credits Yang, Zhang and Zeng for the known six-point optimum in a triangle. Only feasibility is needed here.

[Soifer, p. 122](https://doi.org/10.1007/978-0-387-74652-4_10) records a historical ten-dollar offer for the first solution and his adoption of the offer after Erdős's death. We found no earlier answer to the numbered question. Priority and current eligibility remain unestablished. We claim no award or optimal interval.

## Lean verification

The [Lean development](lean/README.md) proves the hexagon inscription and the seven-point inequality as well as the strict six-point construction and the universal statement. It includes the boundary convention and the reduction from bounded convex figures to their closures.

## AI Usage

OpenAI Dot developed the original argument and note. OpenAI Codex (GPT-6) developed the quantitative proof, searched for exact certificates, formalized the result in Lean and revised the note.

## AI Reviewers

A separate OpenAI Dot review covered the original argument and historical source. It predates this revision. No human peer review is claimed.
