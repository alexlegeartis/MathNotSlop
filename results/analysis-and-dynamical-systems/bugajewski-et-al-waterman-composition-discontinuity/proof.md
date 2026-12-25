# Automatic continuity fails in logarithmic Waterman variation (2017)

[Original source](https://d-nb.info/1137598638/34#page=2) · [PDF](note.pdf).

## The historical question

A Waterman sequence $\Lambda=(\lambda_i)$ is positive, nondecreasing and
satisfies $\sum_i\lambda_i^{-1}=\infty$. For a real function $x$ on
$[0,1]$, put
$$V_\Lambda(x)=\sup\sum_{i=1}^{N}\frac{|x(b_i)-x(a_i)|}{\lambda_i},
 \qquad \|x\|_{\Lambda BV}=|x(0)|+V_\Lambda(x),$$ where the supremum is
over finite collections of intervals with disjoint interiors, in
arbitrary order. Bugajewski, Czudek, Gulgowski and Sadowski (Bugajewski
et al. 2017, sec. 1, p. 2786) ask whether an autonomous operator
$C_h(x)=h\circ x$ that maps one $\Lambda BV$ space into itself is
necessarily continuous in its norm. The locally Lipschitz acting
criterion and the sufficient $C^1$ generator condition are already
known. The original paper explicitly mentions the example
$\lambda_i=\log(i+1)$ of index two.

> “the problem of continuity of the superposition operators still remains
> open (even in the autonomous case)”
> (Bugajewski et al., 2017, Section 1, p. 2786).

Write $\Lambda_{(N)}=(\lambda_N,\lambda_{N+1},\ldots)$. A function is
continuous in $\Lambda$-variation if $V_{\Lambda_{(N)}}(x)\to0$. Define
$W_\Lambda(n)=\sum_{i\le n}\lambda_i^{-1}$ and
$S_\Lambda=\limsup_n W_\Lambda(2n)/W_\Lambda(n)$.

<div class="theorem">

**Theorem 1**. *There is a single increasing homeomorphism
$h:\mathbb R\to\mathbb R$, with $y-x\le h(y)-h(x)\le 2(y-x)$ for
$x\le y$, such that for every $\alpha>0$ the autonomous operator acts on
the space with $\lambda_i=(\log(i+1))^\alpha$ but is not continuous in
its norm. Failure occurs at a continuous path of modulus
$O(d\log(e/d)^\alpha)$, along constant translates tending to zero.*

*For every Waterman sequence, every locally Lipschitz generator is norm
continuous at every function continuous in $\Lambda$-variation.
Consequently all acting autonomous superposition operators are norm
continuous when $\Lambda$ is proper and $S_\Lambda<2$, by the known
Prus–Wiśniowski characterization, and also when $\Lambda$ is bounded by
the ordinary $BV$ theorem.*

</div>

No classification of all index-two sequences or all continuous
composition generators is asserted. The negative construction uses the
slope-detection mechanism from the separate Wiener $p$-variation
problem (Kravatskiy 2026), but different branch counts and a genuinely
weighted finiteness estimate are needed.

## Sparse critical traversals

Fix $\alpha>0$. Choose $M_n\in\{2,4\}$ so that every level in
$\mathcal F=\{2^{m^2}:m\ge1\}$ has $M_n=4$, and the number $k(n)$ of
four-steps by level $n$ satisfies $k(n)=\alpha\log_2 n+O_\alpha(1)$. For
an explicit construction let $T_n=\lfloor\alpha\log_2(n+1)\rfloor$ and
choose four if $n\in\mathcal F$ or $k(n-1)<T_n$; otherwise choose two.
Eventually the target increments are zero or one. Any early deficit is
eventually erased since a deficient count increases at every step and
$T_n=O(\log n)$. Thereafter excess can increase only by one at a forced
step, and between successive sufficiently large forced steps the target
increases by at least one (excluding the latter forced step), erasing at
least one unit of excess or resetting it to zero. This proves the
bounded error. Set
$$P_0=1,\quad P_n=\prod_{i=1}^n M_i=2^{n+k(n)},\quad r_n=2^{-n}.$$ Thus
$P_n\asymp_\alpha 2^n n^\alpha$, and
$$P_n r_n/(\log(P_n+1))^\alpha\asymp_\alpha 1. \label{eq:weight}$$

Start with $x_0(t)=t$. At each level subdivide a parent time interval
into $M_n$ equal pieces; its endpoint values bound a binary spatial
interval of length $r_{n-1}$. If the parent is ascending and $M_n=2$,
traverse the lower and upper halves successively. If $M_n=4$, traverse
the lower half forward, backward and forward, then the upper half
forward. For a descending parent reverse the same walk. The
piecewise-linear interpolation $x_n$ on $i/P_n$ stays in each parent
spatial interval and agrees with earlier grid nodes. Since
$\|x_n-x_{n-1}\|_\infty\le r_{n-1}$, it converges uniformly to a
continuous path $x=x_\alpha$ having these grid values and confinement
properties.

If $P_{n+1}^{-1}<d=t-s\le P_n^{-1}$, at most two level-$n$ time cells
meet $[s,t]$ in positive length and $|x(t)-x(s)|\le2r_n$. Since
$r_n\asymp_\alpha P_{n+1}^{-1}(\log(eP_{n+1}))^\alpha$, and
$d\log(e/d)^\alpha$ is increasing near zero, we obtain the claimed
modulus, increasing the constant for larger $d$.

It implies bounded $\Lambda$-variation in arbitrary interval order. If
$d_i=b_i-a_i>0$, then $\sum_i d_i\le1$. For all sufficiently large $i$,
separate the cases $d_i\ge(i+1)^{-2}$ and $d_i<(i+1)^{-2}$. In the
first,
$$\frac{d_i\log(e/d_i)^\alpha}{\log(i+1)^\alpha}\le C_\alpha d_i .$$ In
the second, monotonicity of the modulus on small scales bounds the
quotient by $C_\alpha(i+1)^{-2}$. The finite initial indices are
uniformly bounded. Both bounds are summable, proving
$V_\Lambda(x)<\infty$.

## A common singular multiplicity measure

At level $n$ the grid has $P_n$ traversals of binary spatial intervals
of length $r_n$. Their normalized multiplicities form the binary digit
product law $\nu_\alpha$: the lower-digit probability is $1/2$ at a
two-step and $3/4$ at a four-step; all digits are independent. This
follows by the specified traversal count in each parent, independently
of its orientation. Each $\nu_\alpha$ is nonatomic.

One compact Lebesgue-null set $E\subset[0,1]$ has $\nu_\alpha(E)\ge0.99$
for every $\alpha>0$. In binary sequence space take the closed event
that the proportion of zeros on the first $m$ forced levels is at least
$5/8$ for all $m\ge m_0$. Under every $\nu_\alpha$ these forced digits
are iid with zero probability $3/4$; Hoeffding’s inequality and a union
bound give probability at least $0.99$ for sufficiently large $m_0$,
independently of $\alpha$. For uniform binary digits, the strong law
gives probability zero. The continuous binary coding gives a compact
image $E$; equivalently the finite prefix covers satisfying the same
restrictions have total lengths tending to zero. This shows it is
Lebesgue null, regardless of ambiguity of endpoint codings.

## The alternating slope and the increment bound

Let $\eta=1/100$ and $U_0=(-1,2)$. Construct recursively bounded open
neighborhoods $U_j$ of $E$, increasing integer levels $n_j$, and
positive $\epsilon_j\to0$ by choosing
$$\epsilon_j<\min(1/j,\operatorname{dist}(E,U_{j-1}^c)/4),\quad
 \overline U_j\subset U_{j-1},\quad |U_j|\le\eta\epsilon_j,$$ also
$|U_j|\le\eta2^{-n_{j-1}}$ if $j\ge2$, and then
$2^{-n_j}<\min(\epsilon_j,\operatorname{dist}(E,U_j^c)/2)$. Such
neighborhoods exist because $E$ is compact null. Let $\mathcal I_j$ be
the closed binary intervals of length $r=2^{-n_j}$ meeting $E$. Every
such $I$ lies in $U_j$, and $I+\delta\subset U_{j-1}$ for
$0\le\delta\le\epsilon_j$.

Put $g=j\bmod2$ on $U_j\setminus U_{j+1}$ ($j\ge0$), zero elsewhere, and
$h(u)=u+\int_0^u g(v)\,dv$. This has the stated bi-Lipschitz constants.
For $I\in\mathcal I_j$, set $s(I)=r^{-1}\int_Ig$ and
$s_\delta(I)=r^{-1}\int_{I+\delta}g$. Then $s(I)$ is within $\eta$ of
$j\bmod2$, while $s_\delta(I)$ is within $|(I+\delta)\cap U_j|/r$ of
$(j-1)\bmod2$. Fubini gives
$$\epsilon_j^{-1}\int_0^{\epsilon_j}\frac{|(I+\delta)\cap U_j|}{r}\,d\delta
 \le |U_j|/\epsilon_j\le\eta .$$ Multiply by $\nu_\alpha(I)$, sum, and
choose $\delta_{\alpha,j}\in(0,\epsilon_j)$ making the weighted overlap
at most $2\eta$. Endpoints have zero mass, and these intervals cover
$E$, so
$$\sum_{I\in\mathcal I_j}\nu_\alpha(I)|s_{\delta_{\alpha,j}}(I)-s(I)|
 \ge (1-\eta)\nu_\alpha(E)-2\eta>0.95.            \label{eq:shift}$$ The
common $h$ is independent of $\alpha$.

For $D_j=h(x_\alpha+\delta_{\alpha,j})-h(x_\alpha)$, an ascending grid
traversal of spatial interval $I$ gives increment $r(s_\delta(I)-s(I))$;
a descending traversal reverses it. The chronological level-$n_j$
partition has $P_{n_j}$ intervals, each weight at least
$1/\log(P_{n_j}+1)^\alpha$. By the multiplicity formula,
<a href="#eq:weight" data-reference-type="eqref"
data-reference="eq:weight">[eq:weight]</a> and
<a href="#eq:shift" data-reference-type="eqref"
data-reference="eq:shift">[eq:shift]</a>, $$V_\Lambda(D_j)\ge
 \frac{P_{n_j}r}{\log(P_{n_j}+1)^\alpha}
 \sum_{I\in\mathcal I_j}\nu_\alpha(I)|s_\delta(I)-s(I)|
 \ge c_\alpha>0 .$$ But
$\|x_\alpha+\delta_{\alpha,j}-x_\alpha\|_{\Lambda BV}=\delta_{\alpha,j}\to0$.
The estimate $V_\Lambda(h\circ x)\le2V_\Lambda(x)$ ensures all images
belong to the space. This refutes automatic continuity for every
positive logarithmic power.

## Positive continuity under a vanishing tail

Let arbitrary $\Lambda$, $x_n\to x$ in $\Lambda BV$, and
$V_{\Lambda_{(N)}}(x)\to0$. The norm controls uniform differences:
$\|x_n-x\|_\infty\le |x_n(0)-x(0)|+\lambda_1 V_\Lambda(x_n-x)$. All
ranges lie in one compact interval where $h$ has Lipschitz constant $L$.
For $D_n=h\circ x_n-h\circ x$ and any interval collection, the first $N$
weighted terms are bounded by
$2L\|x_n-x\|_\infty\sum_{i\le N}\lambda_i^{-1}$, and the remaining terms
by $$L[V_{\Lambda_{(N+1)}}(x_n)+V_{\Lambda_{(N+1)}}(x)]
 \le L[V_\Lambda(x_n-x)+2V_{\Lambda_{(N+1)}}(x)] .$$ Take the supremum
over collections, then limsup over $n$ for fixed $N$, then $N\to\infty$.
The resulting variation tends to zero and the values at zero converge.
This proves the pointwise claim. For proper $\Lambda$ (weights tending
to infinity), the known theorem of Prus–Wiśniowski (Prus-Wiśniowski
2008; Bugajewski et al. 2017) characterizes vanishing variation tails
for every function by $S_\Lambda<2$; use the known locally Lipschitz
acting criterion. Bounded $\Lambda$ has an equivalent ordinary $BV$ norm
and that classical automatic-continuity result applies. For our
logarithmic examples $W_\Lambda(n)\sim n/(\log n)^\alpha$, so
$S_\Lambda=2$, but we make no general assertion about all weights of
index two.

## Related Work

The acting criterion, ordinary $BV$ theorem and Prus–Wiśniowski
characterization are inputs. Gulgowski (Gulgowski 2019) studies uniform
continuity of nonautonomous superposition operators, a different
question. Targeted searches, including work from 2025 onward, did not
locate an exact earlier same-space logarithmic counterexample. No
absolute historical priority is claimed.

#### AI Usage.

OpenAI Dot developed the sparse critical traversal, common biased
forced-digit set, weighted variation proof and slope construction, and
checked the sources.

#### AI Reviewers.

A separate OpenAI Dot review independently verified the primary source
and proof, including the arbitrary-interval bound and head–tail
argument. This is not a Lean formalization. This note is part of
SLOP (Kravatskiy and Oseledets 2026).

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bcgs2017" class="csl-entry">

Bugajewski, Dariusz, Klaudiusz Czudek, Jacek Gulgowski, and Jędrzej
Sadowski. 2017. “On Some Nonlinear Operators in $\Lambda BV$-Spaces.”
*Journal of Fixed Point Theory and Applications* 19 (4): 2785–2818.
<https://doi.org/10.1007/s11784-017-0450-0>.

</div>

<div id="ref-gulgowski2019" class="csl-entry">

Gulgowski, Jacek. 2019. “Uniform Continuity of Nonautonomous
Superposition Operators in $\Lambda BV$-Spaces.” *Forum Mathematicum* 31
(3): 713–26. <https://doi.org/10.1515/forum-2018-0214>.

</div>

<div id="ref-slopappell" class="csl-entry">

Kravatskiy, Alexey. 2026. “<span class="nocase">Automatic continuity
fails in Wiener variation (2011/2019)</span>.”
<https://github.com/alexlegeartis/MathNotSlop/tree/main/results/analysis-and-dynamical-systems/appell-wiener-variation-composition-discontinuity>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026.
“<span class="nocase">SLOP: AI-Led Research on Small and Large Open
Problems in Mathematics at Scale</span>.”
<https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-prus2008" class="csl-entry">

Prus-Wiśniowski, Franciszek. 2008. “Separability of the Space of
Continuous Functions That Are Continuous in $\Lambda$-Variation.”
*Journal of Mathematical Analysis and Applications* 344 (1): 274–91.
<https://doi.org/10.1016/j.jmaa.2008.02.014>.

</div>

</div>
