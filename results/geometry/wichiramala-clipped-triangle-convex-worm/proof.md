# A robust three-segment counterexample to Wichiramala's clipped-triangle conjecture (2005)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 25 December 2026; revised 1 January 2027.

A single symmetric three-segment convex arc of length one excludes every placement into Wichiramala's asymmetric clipped triangle (2005), even when its first cut height varies by up to $10^{-4}$ from the printed $0.438925$. In particular, it excludes the natural exact-height interpretation using the breadth of the unit broadworm. The literal rounded height already fails by the classical broadworm width bound. Our proof gives a strict uniform obstruction independent of that rounding issue, using translation elimination and eleven rational angular intervals.

Wichiramala [4, p. 195, Figure 3.11] proposed an asymmetric clipped triangle of area approximately $0.23982$ as a cover for convex unit arcs.

> **Source question.** We conjecture that the clipped triangle in Figure 3.11 can cover every convex unit arc.
>
> Wichiramala (2005), p. 195, Fig. 3.11; [author manuscript p. 4](https://elibrary.tsri.or.th/fullP/MRG4780036/MRG4780036_full.pdf#page=11) (word order as in journal); [figure, manuscript p. 8](https://elibrary.tsri.or.th/fullP/MRG4780036/MRG4780036_full.pdf#page=15).

The figure in the archived author manuscript gives the two heights $0.438925$ and $1/3$ on the sides of Wetzel's isosceles right triangle of unit hypotenuse. In coordinates, write

$$
Q_b=\operatorname{conv}\{(0,0),(1,0),(2/3,1/3),(b,b)\},
 \qquad a=\frac{438925}{1000000}.
$$

The printed polygon is $Q_a$. Its area is $1/4-(1/2-a)(1/2-1/3)=57557/240000=0.239820833\ldots$. The first height is the six-decimal number that the source introduction gives for the breadth $b_0$ of the unit broadworm. The classical convex calliper, with length formula as in Adhikari and Pitman [1, Section 2], gives $0.438925<b_0<0.439025$ (see the calculation below). Since $Q_a$ has vertical width $a<b_0$, the literal decimal polygon already fails to cover that arc. The question is substantive if the first height is understood to be the exact breadth $b_0$ instead of its rounded value. Our obstruction applies to both readings and a whole interval of heights.

As in Johnson, Poole and Wetzel [2, p. 142, Section 2], a convex unit arc is a simple continuous arc of length at most one lying on the boundary of its convex hull. Its endpoints may coincide in the simple closed case.

**Theorem 1**. Let $P$ be the polygonal path with successive vertices

$$
v_0=(0,0),\quad v_1=\frac{(119,1008)}{2900},\quad
 v_2=\frac{(989,1008)}{2900},\quad v_3=\frac{(1108,0)}{2900}.
$$

Then $P$ is a convex unit arc of length exactly one, and no Euclidean isometry maps $P$ into $Q_b$ for any real $b$ with $|b-a|\le10^{-4}$.

*Proof.* The two equal slanted segments and the horizontal middle segment give a symmetric trapezoidal arc. Indeed, $119^2+1008^2=1015^2$, so the three lengths are $7/20,3/10,7/20$. To check the precise convex-arc condition, set

$$
d=\frac{1108}{2900},\qquad h=\frac{1008}{2900},\qquad
 s=\frac{1008}{119},\qquad r(x)=\min\{sx,h,s(d-x)\}.
$$

The path $\gamma(t)=(dt,r(dt))$, $0\le t\le1$, is continuous and injective. Its graph consists of the three segments, with breakpoints at $x=119/2900$ and $989/2900$. Any partition refining these breakpoints has total length the sum of the three segment lengths, since on an affine piece distance traveled is proportional to the parameter increment. Refining a partition cannot decrease its sum, so the metric variation equals one.

The intersection

$$
T=\{(x,y):0\le y,\ y\le sx,\ y\le h,\ y\le s(d-x)\}
$$

is convex. At every graph point an arbitrarily small upward displacement violates an active upper inequality. Since $\operatorname{conv}(P)\subseteq T$, each point of $P$ belongs to its convex hull but is not interior to that hull. Thus $P$ is a convex unit arc.

It suffices to exclude a rotation followed by a translation. Indeed, for a Euclidean isometry $f$, put $w=f(0)$, $e=f(1,0)-w$, $e'=f(0,1)-w$. The distances between the three image points show that $e,e'$ are orthonormal. Subtracting squared distances of $f(x,y)$ to these points gives

$$
\langle f(x,y)-w,e\rangle=x,\qquad
 \langle f(x,y)-w,e'\rangle=y .
$$

Thus $f$ is affine with orthogonal linear part. The reflection $(x,y)\mapsto(d-x,y)$ preserves $P$ by reversing its vertices. Precomposing any orientation-reversing placement with that reflection gives an orientation-preserving placement of $P$.

## Eliminating translation

Define

$$
p=a-\frac13,\qquad q=1-a-\frac13,\qquad c=\frac a3 .
$$

All three are positive and $p+q=1/3$. The printed polygon is the intersection

$$
Q_a=\{(x,y):-y\le0,\ y-x\le0,\ y+x\le1,\ px+qy\le c\}.
 \tag{1}
$$

For equality, one inclusion follows by checking its vertices. Conversely, for a point satisfying the inequalities, if $y\le x/2$ it is the convex combination of $(0,0),(1,0),(2/3,1/3)$ with coefficients $1-x-y,x-2y,3y$. If $y>x/2$, it is the convex combination of $(0,0),(2/3,1/3),(a,a)$ with coefficients $1-R-S,R,S$, where $R=3(x-y)$ and $S=(2y-x)/a$. Both are nonnegative and $R+S=3(px+qy)/a\le1$, so (1) follows.

For a unit direction $e=(e_1,e_2)$ let

$$
R_e(x,y)=(e_1x-e_2y,e_2x+e_1y)
$$

be the rotation. Since $Q_a$ is convex, the arc fits if and only if its four transformed vertices fit. Let $n_0,n_1,n_2,n_3$ be the left-hand linear forms in (1), and put $h_j=\max_{0\le i\le3}n_j(R_ev_i)$. A translation $(X,Y)$ is feasible exactly when

$$
Y\ge h_0,\qquad X\ge h_1+Y,\qquad
 X\le1-h_2-Y,\qquad pX+qY\le c-h_3 .
$$

If any translation is feasible, the simultaneous choice $Y=h_0$, $X=h_0+h_1$ is feasible: it decreases both coordinates and preserves the lower bounds, thereby relaxing the upper bounds. Substituting these minima gives the equivalent criterion

$$
g(e):=\max\left(2h_0+h_1+h_2,\frac{(p+q)h_0+ph_1+h_3}{c}\right)\le1 .
 \tag{2}
$$

We will prove $g(e)>501/500$ everywhere, using only linear forms that bound its two arguments from below.

## A rational angular certificate

For any $i,j,k\in\{0,1,2,3\}$, set

$$
\begin{aligned}
 F_{A;i,j,k}(e)&=2n_0(R_ev_i)+n_1(R_ev_j)+n_2(R_ev_k),\\
 F_{B;i,j,k}(e)&=\frac{(p+q)n_0(R_ev_i)+pn_1(R_ev_j)+n_3(R_ev_k)}{c}.
\end{aligned}
$$

Both forms are linear in $e$, and both are at most $g(e)$ since the coefficients of the support maxima in (2) are nonnegative.

Use the quarter-circle parametrization

$$
u(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right),
 \qquad 0\le t\le1.
$$

Let $U_r$ denote rotation by $r\pi/2$, $r=0,1,2,3$. These four parametrizations cover the whole unit circle: for a first-quadrant unit direction $(x,y)$ take $t=y/(1+x)\in[0,1]$, and rotate other quadrants into the first. On each quarter a selected form $F$ becomes

$$
F(U_ru(t))=\frac{\alpha(1-t^2)+2\beta t}{1+t^2},
 \qquad \alpha=F(U_r(1,0)),\quad \beta=F(U_r(0,1)).
$$

Write $m=501/500$. Then $F(U_ru(t))>m$ is equivalent to

$$
\Phi(t):=\alpha(1-t^2)+2\beta t-m(1+t^2)>0 .
 \tag{3}
$$

If $\alpha+m\ge0$, this quadratic is concave. Positivity at both endpoints of an interval therefore proves positivity throughout the interval. This avoids numerical angle sampling.

The following eleven rows cover each entire quarter. For each row the indicated form $F_{A;i,j,k}$ or $F_{B;i,j,k}$ has the coefficients obtained by direct substitution of the two coordinate directions in that form.

| $r$ | Interval for $t$ | Type | $(i,j,k)$ | $\alpha$ | $\beta$ |
| ---: | :---: | :---: | :---: | ---: | ---: |
| 0 | $[0,14/25]$ | B | $(0,1,2)$ | $5134377/5091530$ | $2853623/5091530$ |
| 0 | $[14/25,1]$ | A | $(0,2,3)$ | $1127/2900$ | $621/580$ |
| 1 | $[0,11/100]$ | B | $(0,2,3)$ | $55584519/50915300$ | $-14280217/50915300$ |
| 1 | $[11/100,1/2]$ | B | $(1,2,3)$ | $50824519/50915300$ | $26039783/50915300$ |
| 1 | $[1/2,1]$ | A | $(1,3,0)$ | $3/10$ | $781/725$ |
| 2 | $[0,27/50]$ | B | $(2,3,0)$ | $13589867/12728825$ | $6380133/12728825$ |
| 2 | $[27/50,69/100]$ | B | $(2,0,0)$ | $403200/509153$ | $395600/509153$ |
| 2 | $[69/100,19/20]$ | A | $(2,0,1)$ | $889/2900$ | $2867/2900$ |
| 2 | $[19/20,1]$ | A | $(3,0,1)$ | $-1127/2900$ | $621/580$ |
| 3 | $[0,59/100]$ | B | $(3,0,1)$ | $53840217/50915300$ | $29055481/50915300$ |
| 3 | $[59/100,1]$ | B | $(3,1,2)$ | $1578377/5091530$ | $5134377/5091530$ |

All eleven values of $\alpha+m$ are positive. The smaller of the two endpoint values of $F(U_ru(t))$, in row order, is

$$
\begin{gathered}
\frac{4200183833}{4180146130},\quad \frac{621}{580},\quad
\frac{517702985801}{515313751300},\quad
\frac{256632689}{254576500},\quad \frac{7553}{7250},\\
\frac{41294013557}{41101375925},\quad
\frac{261091200}{259158877},\quad
\frac{2213591}{2206900},\quad \frac{2315847}{2206900},\\
\frac{693839050423}{686389159300},\quad \frac{5134377}{5091530}.
\end{gathered}
$$

Each exceeds $501/500$ by cross-multiplication. Concavity proves (3) on each whole interval, including its endpoints. Every orientation is covered; since the chosen form is at most $g(e)$, (2) is impossible.

## Rounding robustness

Put $\varepsilon=10^{-4}$ and suppose $|b-a|\le\varepsilon$. Since $0<b<1/2$, all vertices of $Q_b$ satisfy the first three inequalities of (1). The three unchanged vertices satisfy the fourth, and at $(b,b)$ the left-hand value is $(p+q)b=b/3\le c+\varepsilon$. By convexity $Q_b$ is contained in the relaxed intersection with fourth bound $c+\varepsilon$.

Any placement into this intersection would satisfy $F_{A;i,j,k}(e)\le1$ and $F_{B;i,j,k}(e)\le1+\varepsilon/c$ for every triple, by the same translation elimination. Since $1+\varepsilon/c<501/500$, the very same certificate contradicts such a placement. Reflection symmetry already handles the other orientation. This proves the theorem. ◻

## The broadworm height and earlier work

The broadworm was described by Zalgaller in 1961 and independently rediscovered by Schaer in 1968, as recorded by Panraksa, Wetzel and Wichiramala [3, p. 157]. To make the width distinction without rounded numerical data, use the exact calliper length formula in Adhikari and Pitman [1, Section 2] ([1987 technical report](https://digicoll.lib.berkeley.edu/nanna/record/85594/files/113.pdf?registerDownload=1&version=1&withMetadata=0&withWatermark=0), pp. 2.1–2.5): the convex calliper of width one has length

$$
L(d)=2\sqrt{d^2-1}+d+\pi-2\arctan\sqrt{d^2-1}-4\arctan(d/2),
$$

at the positive root $d$ of $3d^6+36d^4+16d^2-64=0$. Its scaled unit arc has breadth $b_0=1/L(d)$. By polynomial signs and strict increase for positive $d$,

$$
1.04359010959498<d<1.04359010959499 .
$$

Enclose each square root between consecutive multiples of $10^{-14}$, use the alternating arctangent series with 24 terms and its next term at the rational endpoints, and use $\pi=16\arctan(1/5)-4\arctan(1/239)$. Substitution with outward rational bounds gives

$$
0.4389253692594<b_0<0.4389253692596 .
$$

The strict lower bound on $b_0$ was also certified using this classical formula by a [September 2026 calculation in the SzymonPawlus repository](https://github.com/SzymonPawlus/clanker-solving-riemman-hypothesis-inator/blob/500e54753274e18c30d25faf15c735c149bd6b4f/problems/moser-convex-worm/attacks/broadworm-exact/README.md), for a different area-bound problem. This excludes the literal decimal polygon by width, not the exact-height reading. Our theorem covers the latter because the entire displayed enclosure lies in $[a-\varepsilon,a+\varepsilon]$. This auxiliary numerical enclosure is a separate rational calculation, not an input to the proof or its Lean verification.

Johnson, Poole and Wetzel [2, p. 144, Fig. 4(b)] used three-sided rectangular staple arcs to study other clipped covers; their Fig. 9(b) proposes a symmetric curved region, distinct from $Q_a$. Wichiramala [5, pp. 189–192] considers shortest admissible staple-shaped arcs in a different cover argument, proves a different quadrilateral to be a cover, and repeats both earlier conjectures as open on p. 192. None of those distinct proposed covers or the minimum-area problem is decided here.

## Verification

The exact Euclidean metric, convex hull and metric variation of the arc, both orientations of arbitrary Euclidean isometries, translation criterion, eleven rational concave interval checks and the entire first-height perturbation theorem are verified by the [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/83d409758d2cde3bbfa622444500b2a744c20039/results/geometry/wichiramala-clipped-triangle-convex-worm/lean), without external mathematical premises. The area formula is checked as an elementary determinant calculation of two triangle areas, not a separately formalized planar Lebesgue area theorem. The classical broadworm comparison above is separate from the checked counterexample. Thirteen modules were independently replayed and the nineteen reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the counterexample, the revised exact interval certificate and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal coverage, independently replaying the thirteen modules. This is not human peer review.

## Revision history

The revision replaces the grid and Lipschitz estimate with eleven exact rational interval checks, proves rounding robustness, records the classical breadth obstruction to the literal decimal case, and adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/wichiramala-clipped-triangle-convex-worm/note.pdf) are preserved, with the stronger exact-height scope stated explicitly.

## References

[1] Ani Adhikari and Jim Pitman. The shortest planar arc of width 1. *American Mathematical Monthly*, 96(4):309–327, 1989. [doi:10.1080/00029890.1989.11972188](https://doi.org/10.1080/00029890.1989.11972188).

[2] Joseph A. Johnson, George D. Poole, and John E. Wetzel. A small cover for convex unit arcs. *Discrete and Computational Geometry*, 32:141–147, 2004. [doi:10.1007/s00454-004-0840-0](https://doi.org/10.1007/s00454-004-0840-0).

[3] Chatchawan Panraksa, John E. Wetzel, and Wacharin Wichiramala. The broadest three-segment unit arc. *Periodica Mathematica Hungarica*, 55(2):157–168, 2007. [doi:10.1007/s10998-007-4157-9](https://doi.org/10.1007/s10998-007-4157-9).

[4] Wacharin Wichiramala. [A smaller cover for convex unit arcs](https://elibrary.tsri.or.th/fullP/MRG4780036/MRG4780036_full.pdf). *East-West Journal of Mathematics*, 7(2):187–197, 2005.

[5] Wacharin Wichiramala. [Small convex covers for convex unit arcs](https://www.researchgate.net/publication/267113948_Small_Convex_Covers_for_Convex_Unit_Arcs). *Chiang Mai Journal of Science*, 37(2):185–194, 2010.
