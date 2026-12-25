# Analytic noncircles with arbitrarily many exterior power points (2021)

[Original source](https://arxiv.org/pdf/2104.09324#page=10) · [PDF](note.pdf).

## Question and conventions

The final comments of Prieto-Martínez’s 2021 author preprint
(Prieto-Martínez 2021, 10) ask:

> Show that the circle is the unique $C^\infty$ Jordan curve with an
> equipower point.
> (Prieto-Martínez, 2021, p. 10, final comments.)

The author contrasts examples such as lunes. The intended exterior
interpretation is explicit in the author’s subsequent preprint
(Prieto-Martínez 2022, Introduction and Theorem 4). An exterior point
$c$ of a convex body $K$ is a power point if there is $k>0$ such that
$$|c-A||c-B|=k^2$$ for the endpoints $A,B$ of every chord of $K$ on a
line through $c$, with tangent endpoints counted twice. Lines missing
$K$ are disregarded. An interior power point is defined by the same
condition. The 2022 preprint claimed analytic uniqueness, but was
withdrawn with a stated error in the uniqueness proof. The result below
gives a counterexample even to analytic rigidity.

<div class="theorem">

**Theorem 1**. *For every positive integer $m$ there is a compact plane
convex body $K$, not a disk, whose boundary is real analytic with
everywhere positive curvature and which has at least $m$ distinct
exterior power points. They can all lie on a line disjoint from $K$.
Moreover $K$ can simultaneously have an interior power point.*

</div>

<div class="proof">

*Proof.* Identify the plane with $\mathbb C$. Choose an odd integer
$N\geq\max(3,m)$, $a=1/10$, and $\alpha_0=\pi/(2N)$. Let $L_\varepsilon$
have radial function
$$\rho_\varepsilon(\theta)=a\exp\!\bigl(\varepsilon\cos(N(\theta-\alpha_0))\bigr).$$
Its boundary is the regular simple analytic curve
$\rho_\varepsilon(\theta)e^{i\theta}$. For $0<\varepsilon<\log 2$ the
body lies in $|z|<1/5$ and contains $|z|\leq a/2$. Its boundary is
invariant under rotations by $2\pi/N$ and under
$$R_j(z)=q_j\bar z,\qquad
 q_j=e^{2i\alpha_j},\qquad \alpha_j=\alpha_0+j\pi/N,\quad 0\leq j<N.$$
Indeed $\cos(N(2\alpha_j-\theta-\alpha_0))=\cos(N(\theta-\alpha_0))$.
None of the $q_j$ equals $1$. As $N$ is odd,
$\rho_\varepsilon(\theta)\rho_\varepsilon(\theta+\pi)=a^2$; thus the
boundary, though not the whole body, is also invariant under
$J(z)=-a^2/\bar z$.

Apply the Möbius map
$$g(z)=\frac{z}{1-z},\qquad g^{-1}(w)=\frac{w}{1+w},
 \qquad K=g(L_\varepsilon).$$ It is a diffeomorphism on a neighborhood
of $L_\varepsilon$, and $|w|\leq1/4$ on $K$. The parametrized boundary
converges in $C^2$ as $\varepsilon\to0$ to the positively oriented
circle $|w|=a|1+w|$. Its signed curvature is therefore uniformly
positive for all sufficiently small positive $\varepsilon$. Such a
Jordan curve bounds a strictly convex body: the tangent turns
monotonically once, so each outward-normal direction has a unique linear
maximum. These supporting points exhaust the boundary. The curve is not
circular, since the inverse Möbius map would send a circle to a circle
or line, and the compact source curve is not a line. Its rotational
symmetry would force a circular source to be centered at zero, contrary
to its nonconstant radial function.

For each $j$, conjugation gives $$g R_j g^{-1}(w)
 =\frac{q_j\bar w}{1+(1-q_j)\bar w}
 =c_j+\frac{|c_j|^2}{\bar w-\bar c_j},
 \qquad c_j=\frac{q_j}{1-q_j}.$$ The right-hand side is Euclidean
inversion in a circle centered at $c_j$. As $|q_j|=1$ and $q_j\ne1$, the
centers are distinct and $$\operatorname{Re} c_j=-\tfrac12,\qquad
 |c_j|^2=\frac{1}{4\sin^2\alpha_j}.$$ Their common line is disjoint from
$K$. The inversion preserves the boundary because $R_j$ preserves the
source boundary.

A secant through $c_j$ has two distinct boundary endpoints on the same
ray from $c_j$. Inversion permutes these endpoints, and it cannot fix
both, since on this ray only one point is at distance $|c_j|$. They
therefore exchange, giving $|c_j-A||c_j-B|=|c_j|^2$. The singleton of a
tangent line is fixed, giving the same relation with multiplicity two.
Thus every $c_j$ is an exterior power point.

The additional interior power point comes from $$gJg^{-1}(w)
 =-\frac{a^2(1+\bar w)}{a^2+(1+a^2)\bar w}
 =p-\frac{b^2}{\bar w-p},
 \quad p=-\frac{a^2}{1+a^2},\qquad
 b^2=\frac{a^2}{(1+a^2)^2}.$$ Here $p=g(-a^2)\in\operatorname{int}K$
because $a^2<a/2$. This involution preserves the boundary and exchanges
the two rays of each line through $p$; the endpoints must exchange,
yielding product $b^2$ on every such line. ◻

</div>

## Related Work and scope

Exterior power-point examples of lesser regularity are already
classical. Prieto-Martínez’s Theorem 2 in (Prieto-Martínez 2022)
attributes to Zuccheri (Zuccheri 1992) results for two exterior points
whose joining line crosses the interior, for a joining line containing a
nondegenerate boundary segment, and for three noncollinear exterior
points. Our joining line is disjoint from the body, even when the number
of exterior points is arbitrarily large. We make no claim for three
noncollinear exterior points or for the much broader $F$-chordal problem
in (Prieto-Martínez 2020, Problem 18). Full access to Zuccheri’s 1992
paper was unavailable; although targeted current literature searches,
including work from 2025 onward, and the complete official Left to Solve
solved catalogue (25 December 2026) found no exact prior for the
analytic construction, no absolute priority is claimed.

#### AI Usage.

OpenAI Dot generated the construction, proof, literature checks and
manuscript draft autonomously.

#### AI Reviewers.

A separate coordinating OpenAI Dot independently checked the original
source, the withdrawn follow-up, the conjugations, regularity,
convexity, noncircularity and the chord endpoint argument on 25 December
2026. No formal proof-assistant verification or independent human review
is claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on
Small and Large Open Problems in Mathematics at Scale.”
<https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-prietop18" class="csl-entry">

Prieto-Martínez, Luis Felipe. 2020. “Geometric Continuity of Plane
Curves in Terms of Riordan Matrices and an Application to the
$F$-Chordal Problem.” <https://arxiv.org/abs/2004.12721>.
<https://arxiv.org/abs/2004.12721>.

</div>

<div id="ref-prieto21" class="csl-entry">

———. 2021. “<span class="nocase">A list of problems in Plane Geometry
with simple statement that remain unsolved</span>.”
<https://arxiv.org/abs/2104.09324>. <https://arxiv.org/abs/2104.09324>.

</div>

<div id="ref-prieto22" class="csl-entry">

———. 2022. “<span class="nocase">Circular arcs are the only analytic
Jordan curves with an exterior power point</span>.”
<https://arxiv.org/abs/2201.07892>. <https://arxiv.org/abs/2201.07892>.

</div>

<div id="ref-zuccheri" class="csl-entry">

Zuccheri, Luciana. 1992. “<span class="nocase">Characterization of the
circle by equipower properties</span>.” *Archiv Der Mathematik* 58:
199–208. <https://doi.org/10.1007/BF01191886>.

</div>

</div>
