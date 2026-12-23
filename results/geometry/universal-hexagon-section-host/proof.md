#### The question.

In Problem K22, printed page 56 of his 1960 collection (Klee 1960b),
Klee asks whether the minimum dimension $A^f(2,5)$ of a fixed polytope
hosting all affine classes of convex hexagons by proper sections is four
or five, and *whether $A^f(2,5)=\xi^{a,f}(2,5)$*. The second minimum
allows any compact convex host. A proper section has its plane meet the
relative interior of the host. The alternatives four and five are those
identified in Grünbaum’s correction on the following page. The separate
similarity and general two-parameter questions are not addressed here.

<div class="theorem">

**Theorem 1**. *The join of a square and a segment has a proper plane
section affinely equivalent to every convex hexagon. In particular
$$A^f(2,5)=\xi^{a,f}(2,5)=4.$$*

</div>

<div class="proof">

*Proof.* Translate the target hexagon $C$ to contain the origin in its
interior. Then $C=\{x\in\mathbb R^2:a_j\cdot x\leq1,\ 1\leq j\leq6\}$,
where the $a_j$ are the vertices of its polar. We first find a suitable
ordering and positive weights for these normals.

Temporarily index the vertices cyclically and let $\theta_j$ be
increasing lifts of their arguments, with $\theta_{j+6}=\theta_j+2\pi$.
Consecutive gaps are less than $\pi$ because the polar contains $0$ in
its interior. The quantities $\delta_j=\theta_{j+3}-\theta_j-\pi$
satisfy $\delta_{j+3}=-\delta_j$. Hence some $i$ has
$\delta_i\geq0\geq\delta_{i+1}$. The diagonals $[a_{i+2},a_{i+4}]$ and
$[a_{i+3},a_{i+5}]$ of the complementary quadrilateral meet at an
interior point $q$. Both diagonals subtend angles less than $\pi$ at
$0$, since $$\theta_{i+4}\leq\theta_{i+1}+\pi<\theta_{i+2}+\pi,\qquad
 \theta_{i+5}<\theta_i+2\pi\leq\theta_{i+3}+\pi .$$ Thus $q\neq0$ and
its argument lies strictly between $\theta_{i+3}$ and $\theta_{i+4}$, an
interval contained in $[\theta_i+\pi,\theta_{i+1}+\pi]$. Therefore $-q$
lies in the interior of the positive cone on $a_i,a_{i+1}$.

Relabel the diagonal endpoints $a_1,a_3$ and $a_2,a_4$, and the
balancing pair $a_5,a_6$. The crossing and the cone condition give
positive weights with $$s_1a_1+s_3a_3=s_2a_2+s_4a_4=q,\quad
 s_1+s_3=s_2+s_4=1,\quad s_5a_5+s_6a_6=-2q .$$ Divide all weights by
their sum. They now sum to one, satisfy $\sum_j s_ja_j=0$, and satisfy
both equalities between the two diagonal pairs.

Take the fixed polytope
$$H=\{u\in\mathbb R_{\geq0}^{6}:\ \textstyle\sum_j u_j=1,\quad u_1+u_3=u_2+u_4\}.$$
Its equalities are independent and meet the open orthant, so its
dimension is four. The face supported by the first four coordinates is a
square, given by $u_1+u_3=u_2+u_4=1/2$; that supported by the last two
coordinates is a segment. Every point lies in their convex hull, by
normalizing its two coordinate blocks by their respective sums whenever
both are positive. Their dimensions add up to three, so $H$ is their
join.

The affine map $x\mapsto(s_j(1-a_j\cdot x))_{j=1}^6$ is injective since
the normals span $\mathbb R^2$. Its image plane satisfies the two
equalities of $H$ by the weight identities. Nonnegativity holds exactly
on $C$, and the image of $0$ has all coordinates positive. This gives
the required proper section. For optimality Klee’s theorem (Klee 1960a,
Theorem 4.2) gives $\xi^{a,f}(n,r)\geq n(r+1)/(n+1)$, which is four at
$(2,5)$. ◻

</div>

<div class="corollary">

**Corollary 1**. *For every $m\geq7$ the affine universality dimensions
for convex $m$-gons satisfy $$\left\lceil\frac{2m}{3}\right\rceil
 \leq \xi^{a,f}(2,m-1)
 \leq A^f(2,m-1)
 \leq \left\lfloor\frac{2m}{3}\right\rfloor+1.$$ The minima are
therefore determined when $m$ is not divisible by three, and the gap
between the bounds is one otherwise.*

</div>

<div class="proof">

*Proof.* Choose six polar vertices whose convex hull contains the origin
strictly. For existence, Carathéodory’s theorem gives an enclosing
triangle or segment; in the segment case add a vertex on each side of
its line, then in either case pad to six. Apply the preceding
construction to these six, preserving the original quartet’s weights and
reserving its two balancing vertices.

Pick a vertex $a_*$ outside the sextet. Among the remaining vertices
choose $\ell=\lfloor(m-7)/3\rfloor$ disjoint triples. Each triple
together with $a_*$ forms a convex quadrilateral, whose diagonal
crossing again supplies strictly positive weights equating the two
diagonal pairs’ weight sums and weighted vectors. Rescale each such
quartet’s weights to assign the common vertex weight $\varepsilon>0$.
The triples are disjoint, so the assignments agree. Give every unused
vertex weight $\varepsilon$, and count the common vertex weight only
once. The contribution outside the original sextet tends to zero with
$\varepsilon$. The vector that the original balancing pair must cancel
tends to $2q$, and its negative remains in the interior of their
positive cone. Choose positive balancing weights and normalize the total
weight to one.

The fixed host in $\mathbb R^m_{\geq0}$ uses the total-sum equation and
one alternating-sum equation for each quartet. The $\ell$ additional
equations have three private coordinates each and share only $a_*$; the
first quartet is disjoint and both balancing coordinates are outside
every quartet. All $\ell+2$ equations are therefore independent. The
equal-coordinate point lies in the open orthant. As before the positive
slack map gives a proper section; the host dimension is
$m-2-\lfloor(m-7)/3\rfloor=\lfloor2m/3\rfloor+1$. The lower bound is
Klee’s. ◻

</div>

#### Related work.

Klee’s Proposition 4.1 credits Chandler Davis for the general affine
upper bound $r$, using an $r$-simplex host (Klee 1960a). The
construction here improves that bound in the stated planar cases.
Grünbaum’s commentary (Klee 1960b) discusses Shephard’s answer to a
separate triangle-similarity question. It also lists Lindenstrauss’s
follow-up (Lindenstrauss 1966), whose abstract concerns universal Banach
spaces and polyhedrality rather than the specifically named affine
hexagon question. We did not verify the full text of the follow-up and
make no claim of historical priority.

#### AI Usage.

OpenAI Dot located the hexagon clause, found the angular balance in the
polar, and developed the fixed slack-coordinate host and its
shared-anchor extension.

#### AI Reviewers.

An independent OpenAI reviewer checked Klee’s original formulation, the
strict angular and positive-cone argument, the fixed host and
proper-section conditions, and the general planar extension and lower
bound.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-kleeActa" class="csl-entry">

Klee, Victor. 1960a. “Polyhedral Sections of Convex Bodies.” *Acta
Mathematica* 103: 243–67. <https://doi.org/10.1007/BF02546358>.

</div>

<div id="ref-kleeProblems" class="csl-entry">

———. 1960b. “Unsolved Problems in Intuitive Geometry.” University of
Washington mimeograph; reproduced with comments by Branko Grünbaum,
2010.
<https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60>.

</div>

<div id="ref-lindenstrauss" class="csl-entry">

Lindenstrauss, Joram. 1966. “Notes on Klee’s Paper: Polyhedral Sections
of Convex Bodies.” *Israel Journal of Mathematics* 4: 235–42.
<https://doi.org/10.1007/BF02771638>.

</div>

</div>
