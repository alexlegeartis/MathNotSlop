
## The conjecture

 Let $n\ge2$ and let $\mathcal K^n$ be all nonempty compact convex subsets
of $\mathbb R^n$, including lower-dimensional ones. The 2009 Oberwolfach
report [Schneider, 2009, p. 2920](https://ems.press/content/serial-article-files/46255#page=70) conjectured a characterization of the functionals
$F:(\mathcal K^n)^n\to\mathbb R$ which are separately Minkowski additive,
inclusion-monotone, and vanish on degenerate tuples. A tuple is degenerate
if no choice of one segment in each body gives linearly independent
directions. The 2011 paper [Milman and Schneider, 2011, manuscript pp. 3–4](https://home.mathematik.uni-freiburg.de/rschnei/CharMixVol.rev.pdf) explicitly poses the
characterization under a seemingly weaker vanishing hypothesis:

-   (P1) Minkowski additivity in each argument;

-   (P2) inclusion monotonicity in each argument;

-   (P5) $F(K_1,\ldots,K_n)=0$ whenever two arguments are parallel segments.

Their Lemma 1 gives translation invariance, nonnegativity, continuity,
and positive homogeneity under (P1) and (P2) alone. Their Theorem 2 proves
proportionality to mixed volume under (P1), (P2), (P5) when all but one
argument are centrally symmetric. They conjecture the unrestricted
converse to the reflected-volume construction (manuscript p. 4); the
two-dimensional case is their Theorem 3. We prove the unrestricted
characterization under the literal 2011 assumptions, which also implies
the 2009 formulation.

::: theorem
**Theorem 1**. *For $n\ge2$, every such $F$ has the form
$$F(K_1,\ldots,K_n)=
 \sum_{\sigma\in\{1\}\times\{\pm1\}^{n-1}}
 c_\sigma V(K_1,\sigma_2K_2,\ldots,\sigma_nK_n),
 \qquad c_\sigma\ge0 .$$ The coefficients are unique.*
:::

## Extension and a measure bound

 Write
$S=S^{n-1}$, $B$ for the unit ball and identify bodies with support
functions. We first explain the elementary consequence of (P1) and (P2)
recorded in [Milman and Schneider, 2011, Lemma 1](https://home.mathematik.uni-freiburg.de/rschnei/CharMixVol.rev.pdf). Fix all slots except $i,j$ with $i\ne j$ and
take a singleton $\{x\}$ in slot $i$. Additivity in slot $i$ gives
$F(\ldots,\{-x\},\ldots)=-F(\ldots,\{x\},\ldots)$ since the singleton
$\{0\}$ has value zero. If $A\subseteq C$ in slot $j$, monotonicity with
the singleton $\{x\}$ and then with $\{-x\}$ forces equality of the two
values for $A$ and $C$. Any two bodies lie in a common convex body, so
the value is independent of slot $j$. Setting that slot to $\{0\}$ shows
that every singleton in slot $i$ has value zero. This uses $n\ge2$.
Thus additivity implies translation invariance. Translate the arguments
to contain zero to obtain nonnegativity by monotonicity. Additivity and
monotonicity give positive homogeneity by rational approximation. On
tuples in a bounded ball, support functions at Hausdorff distance
$\delta$ satisfy the two inclusions into the other's Minkowski sum with
$\delta B$. Additivity and monotonicity then give a one-argument
Lipschitz bound and continuity.

For a smooth real function $f$ on $S$, $Q(f)=\nabla^2_S f+fI$ is
bounded. Adding a sufficiently large constant makes $Q(f+R)$ nonnegative
and $f+R$ positive, hence a support function by the homogeneous
convexity criterion. Thus every smooth test is a difference of supports.
Cancellativity of the support cone extends $F$ uniquely to an $n$-linear
functional on these differences, in particular on $C^\infty(S)$. It is
continuous there: write each $f_j=(f_j+R_j)-R_j$ with
$R_j\le C\|f_j\|_{C^2}$ and each convex support bounded by $2R_j$.
Multilinear expansion and the ball bound show joint continuity.

With all but slot $i$ held at convex bodies, the extension is positive
on smooth $g_i\ge0$, since $R+g_i$ and $R$ are ordered convex supports
for large $R$. It therefore represents a finite nonnegative measure
$\nu_i$. Let $DK=K+(-K)$. The measure obtained by replacing all other
bodies by $DK_j$ is a sum of $2^{n-1}$ nonnegative measures, including
$\nu_i$. By Theorem 2 of [Milman and Schneider, 2011](https://home.mathematik.uni-freiburg.de/rschnei/CharMixVol.rev.pdf), applied with slot $i$ arbitrary, this
yields $$0\le\nu_i\le \frac an S(DK_j:j\ne i;\cdot),
 \qquad a=F(B,\ldots,B)/|B|,
 \tag{1}$$ where $S(\cdot;\cdot)$ on the right is the mixed area
measure of the indicated $n-1$ bodies. Indeed the restricted identity on
support functions extends to all smooth tests and gives equality of
measures. The coefficient is common to each choice of slot by evaluating
at balls. If $a=0$ the original $F$ is zero by the ball bound.

For completeness, these same facts show that the stronger-looking 2009
vanishing condition already follows from the literal 2011 axioms. Indeed,
nonnegativity and expansion of each difference body give
$0\le F(K_1,\ldots,K_n)\le
F(K_1,DK_2,\ldots,DK_n)
=aV(K_1,DK_2,\ldots,DK_n).$
For each nonempty compact convex $K$, let $E_K=\operatorname{span}(K-K)$.
Every nonzero direction in $E_K$ is the direction of a segment of $K$:
a sufficiently short segment through a relative-interior point of $K$
in that direction lies in $K$. Moreover, $E_{DK}=E_K$. Hence if
$(K_1,\ldots,K_n)$ is degenerate, so is $(K_1,DK_2,\ldots,DK_n)$.
The mixed-volume vanishing criterion recalled by Milman and Schneider
[manuscript p. 3] gives $F(K_1,\ldots,K_n)=0$. This deduction requires
no symmetry of the original bodies.

We use a basic locality fact for mixed area measures: if one of the
support functions is linear on an open neighborhood $W$, its mixed area
measure with the others vanishes on $W$. To see this, smooth by rotation
convolution supported near the identity; on compact subsets of $W$ the
linear support remains linear, so $Q=0$ and the smooth mixed-determinant
density vanishes. Weak continuity of mixed area measures and uniform
support convergence give the claim for the original bodies
(see (Schneider, 2014)).

## Locality on the projective diagonal

 Let
$g$ in slot $i$ be compactly supported in a small spherical round cap
about $p$. Suppose a smooth $f$ in another slot $j$ is linear on
slightly larger neighborhoods of the cap and its antipode, possibly with
different linear functions on the two neighborhoods. Then
$$F(\ldots,g,\ldots,f,\ldots)=0
 \tag{2}$$ for arbitrary smooth remaining slots. To prove this,
put $b(u)=\max(1,M|p\cdot u|)$, the support of the convex hull of $B$
and $\pm Mp$. Choose $M>1$ so its two crease latitudes lie strictly
between the small caps containing the supports and the larger regions of
linearity. For sufficiently small $\epsilon>0$, $b+\epsilon f$ is a
convex support: on the two linear caps $Q(f)=0$, on the spherical part
$Q(b)=I$, and the singular convex derivative jumps on the creases are
unchanged by adding a smooth function. More formally the homogeneous
extension has positive semidefinite distributional Hessian away from
zero, by these three local facts; positivity on the sphere ensures
convexity on lines through zero as well. This implies global convexity.
Hence $f=((b+\epsilon f)-b)/\epsilon$ is a difference of two supports
both locally linear on the required two caps. Decompose the remaining
smooth slots into supports as above. Symmetrizing slot $j$ gives local
linearity on the support of $g$, so the measure
bound (1) and
locality of the mixed area measure make every term vanish. This
proves (2).

By the Schwartz kernel theorem, the continuous multilinear functional on
smooth tests defines a distribution $T$ on the product $S^n$, acting
correctly on products. This is the general distribution representation
of continuous multilinear functions of convex bodies established by
Goodey and Weil [Goodey and Weil, 1984, Theorem 2.1, p. 505](https://doi.org/10.1112/plms/s3-49.3.504); the above support-difference
argument recalls the construction. Its support is contained in
$$\mathcal D=\{(u_1,\ldots,u_n):u_j=\pm u_1\ (j\ge2)\}.$$ Indeed outside
this set there exist slots $i,j$ with $u_j\ne\pm u_i$. Take a small
product neighborhood with the $j$ neighborhood disjoint from the $i$ cap
and its antipode and their small enlargements. For all test products in
this neighborhood, (2) applies with $f$ identically zero on the two caps.
Density of finite sums of test products on the coordinate rectangle
gives the desired distributional vanishing.

The set $\mathcal D$ is the disjoint union of compact sign diagonals
$D_\sigma=\{(u,\sigma_2u,\ldots,\sigma_nu):u\in S\}$ with $\sigma_1=1$.
Multiply $T$ by a smooth cutoff equal to one in a neighborhood of
$D_\sigma$ and zero near the other components to obtain $T_\sigma$. This
is independent of the cutoff because differences vanish on a
neighborhood of the distribution support. Also $\sum T_\sigma=T$.
Reflect each factor to put the kernel of the corresponding functional
$G_\sigma$ on the ordinary diagonal, so that $$F(f_1,\ldots,f_n)=
 \sum_\sigma G_\sigma(f_1,f_2(\sigma_2\cdot),\ldots,f_n(\sigma_n\cdot)).
 \tag{3}$$ One must separate the components as distributions,
rather than restrict pointwise to a diagonal; derivatives of tests are
allowed.

#### Local evaluator.

For a smooth test $g$ in any anchor slot $i$ supported in a small cap
$U$, set $\tilde g(u)=g(\sigma_i u)$ and $\tilde f_j(u)=f_j(\sigma_j u)$
for $j\ne i$. In each other slot pick a cutoff $\chi_j$ equal to one
near $\sigma_j\operatorname{supp}g$, supported in a slightly larger cap
about $\sigma_jp$ and vanishing near the opposing cap. Then
$$G_\sigma(\ldots,g,\ldots)=
 F(\ldots,\tilde g,\ldots,\chi_j\tilde f_j,\ldots).
 \tag{4}$$ The product on the right vanishes locally on every other
sign diagonal: relative to the anchor, at least one other sign is wrong,
so its cutoff vanishes on a neighborhood. On the desired diagonal all
cutoffs equal one wherever the anchor product need not vanish. These are
neighborhood statements and hence apply to distributions of arbitrary
order. Equation (4) follows from the kernel split. Consequently every
$G_\sigma$ annihilates linear functions in any slot: localize a
different anchor slot and use (2) with the linear test on the selected cap and zero on
the other.

## Separate positivity and extension

 Fix
arbitrary slot $i$, smooth convex supports in all other slots, and
smooth $g\ge0$ in slot $i$. Partition $g$ by a nonnegative partition of
unity into small cap tests. On each use the
evaluator (4).
For each $j\ne i$, the support $\tilde h_j=h_j(\sigma_j\cdot)$ can be
realized on the chosen cap while being linear on its opposite: take the
convex hull of the corresponding body and the point $-M\sigma_jp$ for
sufficiently large $M$. Its support equals $\tilde h_j$ on a
neighborhood slightly larger than the cutoff support, and equals the
linear point support on a larger opposing cap. Smooth by rotations as
above to obtain convex $H_{j,t}$ converging in $C^\infty$ on the cutoff
support, and still exactly linear on the smaller opposing cap.
Equation (2)
kills $H_{j,t}-\chi_jH_{j,t}$ in each such slot, even with the remaining
slots arbitrary smooth. Positivity in slot $i$
and (4) then give
$$0\le F(\ldots,\tilde g,\ldots,H_{j,t},\ldots)
 =F(\ldots,\tilde g,\ldots,\chi_jH_{j,t},\ldots)
 \longrightarrow G_\sigma(\ldots,g,\ldots).$$ Thus each component
individually is positive on a nonnegative test in any slot with convex
smooth supports elsewhere. It satisfies monotonicity on smooth convex
tuples and nonnegativity by translation invariance. Multilinearity gives
Minkowski additivity.

By (3) and
positivity of all components, on smooth convex tuples
$$0\le G_\sigma(K_1,\ldots,K_n)\le F(K_1,\sigma_2K_2,\ldots,\sigma_nK_n).
 \tag{5}$$ The monotonicity comparison used in Section 2 now gives a
uniform one-argument Lipschitz bound for $G_\sigma$ on bounded smooth
tuples: a change by Hausdorff distance $\delta$ is bounded in absolute
value by $G_\sigma(\delta B,\ldots)\le \delta R^{n-1}F(B,\ldots,B)$ when
the other bodies lie in $RB$. Smooth supports are Hausdorff dense by
rotation convolution, so $G_\sigma$ extends uniquely and continuously to
all nonempty convex compact sets. Monotonicity persists (use the same
rotation smoothing for nested pairs), as do additivity
and (5). If two slots are parallel segments, independent reflections preserve
that property. By the literal (P5) for $F$, bound (5) transfers (P5) to
each component, including such lower-dimensional bodies. Equally, a
degenerate tuple remains degenerate after independent reflections, so the
already deduced 2009 vanishing property transfers as well.

## Reduction to the known characterization


Milman--Schneider Theorem 2 applies to each $G_\sigma$. Thus
$G_\sigma=c_\sigma V$ with $c_\sigma\ge0$ when all but first argument
are centrally symmetric. By the smooth support-difference extension this
holds for arbitrary smooth first test and even smooth remaining tests.
For a general smooth tuple, partition the first test into small
cap-supported tests $g$. Replace each other $f_j$ locally by the even
test $\chi f_j(u)+\chi(-u)f_j(-u)$ with $\chi=1$ near
$\operatorname{supp}g$ and supported in a cap disjoint from its
antipode. This changes neither $G_\sigma$, whose kernel has ordinary
diagonal support, nor $V$, by the smooth mixed area formula. Applying
the restricted identity to these even replacements and summing proves
$G_\sigma=c_\sigma V$ on all smooth tuples and, by continuity, all
bodies. Substitution in (3) proves the theorem. Uniqueness follows since the
reflected mixed-volume kernels are supported on their mutually disjoint
sign diagonals and each is nonzero. Explicitly, on its associated
ordinary diagonal take a nonnegative smooth test with positive integral
supported in a small cap in the first slot and cutoffs that equal one
near its support and vanish near the opposite cap in every other slot.
The local smooth mixed-area density is then that for unit balls, making
the evaluation strictly positive. Reflect the other cutoffs to isolate
any desired sign diagonal. Each reflected mixed volume satisfies (P1),
(P2), and literal (P5) as already noted in [Milman and Schneider, 2011](https://home.mathematik.uni-freiburg.de/rschnei/CharMixVol.rev.pdf); a nonnegative linear
combination does also.

#### Priority and scope.

The 2009 and 2011 questions are linked, not separate new results.
The bridge above resolves the difference between their printed
hypotheses; the restricted characterization and the equivalence of the
vanishing assumptions are consequences of Milman and Schneider's
Theorem 2. The distribution representation is classical (Goodey and
Weil [Goodey and Weil, 1984](https://doi.org/10.1112/plms/s3-49.3.504), following Weil's representation of mixed volume), and
ordinary-diagonal support is familiar for polarizations of valuations;
see Hofstätter and Knoerr [Hofstätter and Knoerr, 2026, Theorem 2.15 and Proposition 2.17](https://doi.org/10.1515/crelle-2026-0104),
crediting Alesker's earlier Proposition 3.3. In the dual
Brunn–Minkowski theory, Dulio, Gardner, and Peri [Dulio, Gardner, and Peri, 2016](https://arxiv.org/abs/1312.4072v1) similarly use
diagonal concentration of a measure to characterize radial-additive
functionals; Jiménez and Villanueva [Jiménez and Villanueva, 2015](https://doi.org/10.1016/j.jmaa.2015.01.068) use polymeasures for the dual
case. The different addition operation does not supply the present
positive sign-component decomposition. The contribution here is to
force projective-diagonal localization for the unrestricted functional,
prove positivity of each separated component, and use local even
replacement to remove the symmetry hypothesis. A targeted priority
search found no earlier proof of this unrestricted conclusion. No new
claim is made for the known two-dimensional theorem or other variants.

# AI Usage

OpenAI Dot developed the localization and sign-component proof.

# AI Reviewers

The originally published proof was reviewed independently. A later
postpublication audit identified the mismatch between the 2009
all-degenerate and 2011 parallel-segment vanishing assumptions and
supplied the explicit bridge above. A separate independent review checked the revised statement, the missing bridge, and every subsequent step of the proof.
