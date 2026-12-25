# A unimodular box spline with a vanishing cardinal symbol (1985)

[Original source](https://ftp.cs.wisc.edu/Approx/convbivcard.pdf#page=1) · [PDF](note.pdf).

## The historical question

For an integer matrix $\Xi$ of full row rank $d$, the centered box
spline $M_\Xi$ is the density of $\Xi U$, where the independent
coordinates of $U$ are uniform on $[-1/2,1/2]$. De Boor, Höllig and
Riemenschneider (Boor, Höllig, and Riemenschneider 1985b, sec. 1,
Eq. (3), pp. 183–184) conjecture that linear independence of the integer
translates ensures the strict positivity of
$$P_\Xi(\theta)=\sum_{j\in\mathbb Z^d}M_\Xi(j)e^{ij\cdot\theta}.$$

> “We conjecture that this is also sufficient”
> (de Boor, Höllig and Riemenschneider, 1985, p. 183, Eq. (3)).

It is known that the translates are linearly independent precisely when
the nonzero full-rank minors of $\Xi$ have absolute value $1$ (Jia 1984;
Dahmen and Micchelli 1985). The authors’ positive theorem in dimension
two (Boor, Höllig, and Riemenschneider 1985a, Theorem 4) is not in
question.

<div class="theorem">

**Theorem 1**. *Let $d=5$, and set $\Xi=[I_5\mid D]$, with
$$D=\begin{pmatrix}
-1&1&0&0&1\\
1&-1&1&0&0\\
0&1&-1&1&0\\
0&0&1&-1&1\\
1&0&0&1&-1
\end{pmatrix}.$$ Then $\Xi$ is unimodular and
$P_\Xi(\pi,\pi,\pi,\pi,\pi)=0$. Moreover, a nonzero bounded continuous
spline in the span of its integer translates vanishes on all integer
nodes. The same failure occurs in every $d\ge5$.*

</div>

## The lattice and sample orbits

Index coordinates cyclically by $0,\ldots,4$. In physical coordinates
let $$A=(e_i+e_j)_{0\le i<j\le4},\qquad
 L=\{z\in\mathbb Z^5:\textstyle\sum_i z_i\ \text{is even}\}.$$ The five
columns $b_i=e_i+e_{i+1}$ form a matrix $B$ of determinant $2$. Thus
$B\mathbb Z^5=L$, and the identities
$B(-e_i+e_{i-1}+e_{i+1})=e_{i-1}+e_{i+2}$ show $A=B\Xi$ up to column
order. Any five edges with nonsingular signless vertex-edge incidence
matrix must have as many edges as vertices in each connected component.
Each such component is unicyclic. Leaf expansion reduces its determinant
up to sign to that of a cycle, which vanishes for even cycles and has
magnitude $2$ for odd cycles. Two disjoint odd-cycle components require
at least six vertices. Thus a nonsingular five-column minor of $A$ has
magnitude $2$, and the corresponding minor of $\Xi$ magnitude $1$. This
proves unimodularity.

Let $F$ be the density of $AU$ in physical coordinates. It is continuous
and compactly supported: split the edges of $K_5$ into the two disjoint
five-cycles, each giving a bounded compactly supported density of a
nonsingular image of a cube, and convolve. The lattice-normalized
weights are $$w(z)=2F(z)=M_\Xi(B^{-1}z),\qquad z\in L.$$ Every
coordinate lies in $[-2,2]$, so by continuity $w(z)=0$ unless
$z\in\{-1,0,1\}^5\cap L$. A point with four nonzero coordinates of mixed
signs also has zero weight. In fact choose $u_i\in\{-1,1\}$ agreeing
with the nonzero signs and with a $3{:}2$ split of all five signs
(choose the missing sign appropriately). Then
$$u\cdot z=4=\tfrac12\sum_{i<j}|u_i+u_j|$$ is the supporting value of
the zonotope, so $F(z)=0$. By permutation and central symmetry only the
following orbits can have positive weight: $$\begin{array}{c|c|c}
\text{representative}&\text{number}&\text{weight per point}\\ \hline
0&1&a\\
(1,1,0,0,0)&20&b\\
(1,-1,0,0,0)&20&c\\
(1,1,1,1,0)&10&d_0
\end{array}$$

## An exact lattice marginal identity

For $S$ of one or two coordinate indices and $T=S^c$, let $f_S$ be the
ordinary Lebesgue marginal density of $AU$ on $S$. We claim
$$\sum_{\substack{z_T\in\mathbb Z^T\\
          \sum z_T\equiv\sum l_S\pmod2}} w(l_S,z_T)=f_S(l_S),
 \qquad l_S\in\mathbb Z^S.                         \label{eq:marginal}$$
Among the edges with both endpoints in $T$, take a triangle if $|T|=3$,
or a triangle with an attached leaf if $|T|=4$. These $|T|$ columns form
a basis for the even-sum lattice in $\mathbb Z^T$, by their determinant
of magnitude $2$. Their contribution to $AU$ is $(0,Z)$, with $Z$
uniform on a fundamental parallelepiped $Q$; its density is
$u=\tfrac12\mathbf 1_Q$. Write the independent remaining contribution as
$(X,Y)$. Its $T$-marginal $Y$ has a Lebesgue density: the cross edges
from any one fixed vertex of $S$ to each vertex of $T$ are independent
coordinate uniforms, plus independent terms.

For any parity coset $C$ of the even-sum lattice in $\mathbb Z^T$,
tiling up to boundaries gives
$$\sum_{z_T\in C}u(z_T-Y)=\tfrac12\quad\text{almost surely}.$$ To
justify the density identity at the fixed lattice points, test with a
compactly supported continuous function $\phi$ of the $S$-coordinates.
For almost every $z\in\mathbb R^T$,
$$\int\phi(x)F(x,z)\,dx=\mathbb E[\phi(X)u(z-Y)].$$ Both sides are
continuous in $z$. The left follows from continuity and compact support
of $F$. On the right the signed measure
$\mathbb E[\phi(X)\mathbf1_{\{Y\in dy\}}]$ has an $L^1$ density, bounded
in absolute value by $\|\phi\|_\infty$ times the density of $Y$;
convolution with bounded $u$ is continuous by $L^1$ translation
continuity. Thus the identity holds for all $z$. Sum over the fixed
coset, multiply by $2$, and use the tiling identity. This shows
$2\sum_{z\in C}F(x,z)=f_S(x)$ almost everywhere in $x$, hence everywhere
by continuity. The coset for $l_S$ gives
<a href="#eq:marginal" data-reference-type="eqref"
data-reference="eq:marginal">[eq:marginal]</a>.

## Exact sample values

Write $\beta_r$ for the density of the sum of $r$ independent uniforms
on $[-1/2,1/2]$. A single-coordinate marginal is $\beta_4$; a
two-coordinate marginal has density
$$f_{\{i,j\}}(s,t)=\int_{-1/2}^{1/2}\beta_3(s-u)\beta_3(t-u)\,du.$$
Indeed the edge $ij$ contributes their common uniform, and the other
three edges at each vertex are disjoint. Since
$\beta_3(x)=\tfrac12(3/2-|x|)^2$ on $1/2\le |x|\le3/2$,
$$\begin{aligned}
 c=f_{\{i,j\}}(1,-1)
 &=\tfrac14\int_{-1/2}^{1/2}(1/4-u^2)^2\,du=\tfrac1{120},\\
 b+3d_0=f_{\{i,j\}}(1,1)
 &=\tfrac14\int_{-1/2}^{1/2}(1/2+u)^4\,du=\tfrac1{20}.
\end{aligned}$$ The orbit counts in these identities follow from
<a href="#eq:marginal" data-reference-type="eqref"
data-reference="eq:marginal">[eq:marginal]</a>: the first pair has no
allowed extensions except zeros, while the second has three choices of
two remaining positive coordinates in addition to the pair itself.
Likewise, fixing a single coordinate at 1 gives
$$4(b+c+d_0)=\beta_4(1)=\tfrac16.$$ Solving yields
$b=1/40,\ c=d_0=1/120$. The total lattice mass is
$\sum_{z\in L}w(z)=\sum_{l\in\mathbb Z}\beta_4(l)=1$, using the values
$1/6,2/3,1/6$ at $-1,0,1$. It follows that $a=1/4$.

## The alternating symbol

Every column of $B$ has coordinate sum 2. Thus on $L$ the character
induced by $j\mapsto(-1)^{\sum j_i}$ is $\chi(z)=(-1)^{\sum z_i/2}$.
Exactly the same-sign pair orbit has negative character, with mass
$20b=1/2$. Consequently $$P_\Xi(\pi,\pi,\pi,\pi,\pi)=1-2(20b)=0.$$ In
fact put $$s(x)=\sum_{j\in\mathbb Z^5}(-1)^{\sum j_i}M_\Xi(x-j).$$ The
sum is locally finite, bounded, and continuous. It vanishes on every
integer node by the displayed symbol identity. It is not identically
zero: $$\int_{[0,1]^5}s(x)e^{-i\pi\sum x_i}\,dx
=\widehat M_\Xi(\pi\mathbf1)
=\prod_{\xi\in\Xi}\frac{\sin(\pi\mathbf1\cdot\xi/2)}
                          {\pi\mathbf1\cdot\xi/2}
=(2/\pi)^{10},$$ since every column of $\Xi$ has coordinate sum $1$. The
first equality follows by translating each summand to the shifted unit
cube; its sign cancels the phase. For $d>5$, adjoin two copies of each
new coordinate vector. The resulting block configuration remains
unimodular and its box spline is the tensor product with univariate
triangular splines, whose lattice sample symbol is identically 1. This
proves the claimed extension. No assertion is made about the minimal
counterexample dimension.

## Related Work

The classical independence criterion and the bivariate theorem are
credited above. He (He 2012, 13 of the author manuscript) still
discusses the higher-dimensional positivity condition conditionally.
Positivity results for paired symmetric direction multisets or shifted
three-directional splines impose other conditions and do not cover the
configuration here. The full 1993 monograph (Boor, Höllig, and
Riemenschneider 1993) was unavailable for this check; its publicly
accessible author errata did not contain such a correction. Targeted
literature searches, including work from 2025 onward, found no exact
earlier solution; no absolute priority is claimed. The proof uses only
the elementary lattice geometry and density calculation above.

#### AI Usage.

OpenAI Dot developed the graph representation, parity-marginal proof and
explicit spline, checked sources and drafted the note.

#### AI Reviewers.

A separate OpenAI Dot review independently verified the primary source
and proof, including the lattice determinant, projection identity,
sample weights and nonzero alternating spline. This is not a Lean
formalization. This note is part of SLOP (Kravatskiy and Oseledets
2026).

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-dhr1985b" class="csl-entry">

Boor, Carl de, Klaus Höllig, and Sherman Riemenschneider. 1985a.
“<span class="nocase">Bivariate Cardinal Interpolation by Splines on a
Three-Direction Mesh</span>.” *Illinois Journal of Mathematics* 29 (4):
533–66. <https://doi.org/10.1215/ijm/1256045495>.

</div>

<div id="ref-dhr1985" class="csl-entry">

———. 1985b. “<span class="nocase">Convergence of Bivariate Cardinal
Interpolation</span>.” *Constructive Approximation* 1: 183–93.
<https://doi.org/10.1007/BF01890030>.

</div>

<div id="ref-box1993" class="csl-entry">

———. 1993. *Box Splines*. Vol. 98. Applied Mathematical Sciences.
Springer. <https://doi.org/10.1007/978-1-4757-2244-4>.

</div>

<div id="ref-dm1985" class="csl-entry">

Dahmen, Wolfgang, and Charles A. Micchelli. 1985.
“<span class="nocase">On the Local Linear Independence of Translates of
a Box Spline</span>.” *Studia Mathematica* 82 (3): 243–63.
<https://doi.org/10.4064/sm-82-3-243-263>.

</div>

<div id="ref-he2012" class="csl-entry">

He, Tian-Xiao. 2012. “<span class="nocase">Eulerian Polynomials and
B-Splines</span>.” *Journal of Computational and Applied Mathematics*
236 (15): 3763–73. <https://doi.org/10.1016/j.cam.2011.10.013>.

</div>

<div id="ref-jia1984" class="csl-entry">

Jia, Rong-Qing. 1984. “<span class="nocase">Linear Independence of
Translates of a Box Spline</span>.” *Journal of Approximation Theory* 40
(2): 158–60. <https://doi.org/10.1016/0021-9045(84)90026-1>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026.
“<span class="nocase">SLOP: AI-Led Research on Small and Large Open
Problems in Mathematics at Scale</span>.”
<https://mathnotslop.github.io/overview/>.

</div>

</div>
