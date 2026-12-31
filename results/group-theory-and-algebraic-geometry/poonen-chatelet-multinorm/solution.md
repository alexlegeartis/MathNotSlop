# Poonen’s Châtelet surface question (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 15 December 2026; revised 31 December 2026

## Abstract

We give an alternative proof of Poonen's theorem that every number
field admits a Châtelet surface violating the Hasse principle.
The argument restricts the classical obstruction for a product of
three quadratic norms to a two-dimensional surface. Local points
survive on the slice because one quadratic factor splits whenever
the binary norm does not. This answers Poonen's 2007 request
for a proof avoiding his coefficient-specific local calculations,
while retaining class field theory and global reciprocity.

[Poonen (2009), Proposition 5.1](https://doi.org/10.4171/jems/159) proved the existence
of a Châtelet surface violating the Hasse principle over an
arbitrary number field. He then asked:

**Question.**
“Is there a proof of Proposition 5.1 that does not require
such explicit calculations?”
Poonen (2009), [§12(ii), p. 542](https://ems.press/content/serial-article-files/31670?nt=1#page=14);
also [2007 preprint, §11(ii), Proposition 4.1](https://arxiv.org/pdf/0712.1782v1#page=10).

The following proof uses the known multinorm obstruction instead of
computing Hilbert symbols for individual coefficients in the
surface or counting points on finite-field conics.

**Theorem 1.**
Over every number field $k$ there are independent square classes
$a,b\in k^\times/k^{\times2}$, represented by elements of $k^\times$,
and $c\in k^\times$ such that the Châtelet surface associated with

$$
 y^2-az^2=c(x^2-b)(x^2-ab)
$$

has points over every completion of $k$ but none over $k$ itself.

**Proof.**
*The biquadratic extension.*
Choose $a,b$ such that $k(\sqrt a,\sqrt b)/k$ is biquadratic and all
its decomposition groups are cyclic. This is the $C_2\times C_2$
case of the theorem of Shafarevich recalled in
[Frei–Loughran–Newton (2018), Proposition 5.5](https://doi.org/10.1353/ajm.2018.0048). The 2026 corrigendum
[Frei–Loughran–Newton (2026)](https://doi.org/10.1353/ajm.2026.a997143) concerns two density theorems, not this existence
input. An elementary choice for the biquadratic case is given
below. At every place $v$, at least one of $a,b,ab$ is a square
in $k_v$. If both $a,b$ are nonsquares, they represent the same
class in $k_v^\times/k_v^{\times2}$.

*The classical obstruction.*
Write $N_d=N_{k(\sqrt d)/k}(k(\sqrt d)^\times)$ for
$d=a,b,ab$. The product $N_aN_bN_{ab}$ is a proper subgroup
of $k^\times$. The character detecting it is the classical
one of Serre and Tate (Cassels–Fröhlich (1967), Exercise 5.2, p. 360);
see [Hürlimann (1986), Lemma, p. 114](https://doi.org/10.1007/BF01193679),
[Colliot-Thélène (2014), Proposition 5.1(d)](https://doi.org/10.5802/jtnb.859), and
[Bayer-Fluckiger–Lee–Parimala (2019), Example 8.8](https://doi.org/10.1016/j.aim.2019.106818).
We recall the needed part of the argument.

Let $(a,d)$ denote the quaternion Brauer class and let $\operatorname{inv}_v$
be the local invariant with values in $\mathbb Q/\mathbb Z$.
The sum

$$
 \Phi(d)=\sum_{v:\,b\in k_v^{\times2}}\operatorname{inv}_v(a,d),
 \qquad d\in k^\times,
$$

has finite support and is an additive character with values in
$\{0,1/2\}\subset\mathbb Q/\mathbb Z$.
The norm criterion, symmetry, bilinearity and global
reciprocity for the quadratic Hilbert symbol
[Poonen (2009), Lemma 4.1(a)–(c),(g)](https://doi.org/10.4171/jems/159)
show that $N_a,N_b,N_{ab}\subseteq\ker\Phi$.
Indeed, for $d\in N_a$ all summands vanish. For $d\in N_{ab}$,
at a place where $b$ is square the classes of $ab$ and $a$
coincide. For $d\in N_b$, at any place where $b$ is not square,
either $a$ is square or $a$ and $b$ have the same square class.
Thus all invariants on that complementary set vanish, and
reciprocity gives $\Phi(d)=0$.

By the Chebotarev density theorem
[Milne, Class Field Theory, Chapter V, Theorem 3.23](https://www.jmilne.org/math/CourseNotes/CFT.pdf), choose distinct finite
unramified places $v_1,v_2$ in the biquadratic extension with
the following local square classes:

$$
\begin{array}{c|cc}
     & a & b\\ \hline
 v_1 & \text{nonsquare} & \text{square}\\
 v_2 & \text{nonsquare} & \text{nonsquare}
\end{array}
$$

These are two Frobenius elements of the biquadratic group.
By the Albert–Brauer–Hasse–Noether exact sequence
[Milne, Class Field Theory, Chapter VIII, Theorem 4.2](https://www.jmilne.org/math/CourseNotes/CFT.pdf), there is a Brauer class
$\beta$ with local invariant $1/2$ at $v_1,v_2$ and zero elsewhere.
Restriction multiplies each invariant by the corresponding
local degree [Milne, Class Field Theory, Chapter III, (29)](https://www.jmilne.org/math/CourseNotes/CFT.pdf).
Over $k(\sqrt a)$ the local degrees at both nonzero places are
two. All restricted invariants therefore vanish, so injectivity
in the global exact sequence makes the restricted class zero.
The relative Brauer group for the quadratic extension is
represented by cyclic algebras
[Milne, Class Field Theory, Chapter VIII, Corollary 4.3 and Example 4.4(a)](https://www.jmilne.org/math/CourseNotes/CFT.pdf).
Consequently $\beta=(a,c)$ for some $c\in k^\times$.
We have $\Phi(c)=1/2$ and in particular

$$
             c\notin N_aN_bN_{ab}.
\tag{1}
$$

No coefficient-specific Hilbert symbol has been evaluated.

*The surface.*
Put $f(x)=(x^2-b)(x^2-ab)$. The polynomial has four distinct
geometric roots: each quadratic is separable, $b\ne0$, and
$a\ne1$. Use the standard projective conic-bundle model
$S\to\mathbb P^1_k$ of $y^2-az^2=cf(x)$. In the finite chart
with base coordinate $x$ its equation in projective fiber
coordinates $[Y:Z:W]$ is

$$
              Y^2-aZ^2=cf(x)W^2 .
$$

In the chart $u=1/x$ the coordinates transform as
$Y'=u^2Y$, $Z'=u^2Z$, $W'=W$, and the right coefficient is
$c(1-bu^2)(1-abu^2)$. These are the standard charts of a diagonal
conic bundle, equivalently obtained from the homogeneous quartic
$(X^2-bT^2)(X^2-abT^2)$
[Poonen (2009), Sections 3 and 5, p. 532](https://doi.org/10.4171/jems/159).
Each degenerate fiber has only one singular point
$[0:0:1]$, at which the derivative of the defining equation
in the base variable is nonzero by simplicity of the root.
The other points are smooth in their fibers. The generic
fiber is a geometrically integral smooth conic. There is no
vertical component, since the total hypersurface is pure
of dimension two and all fibers are one-dimensional.
Thus $S$ is smooth, projective and geometrically integral.

Suppose that $P\in S(k)$ lies over a finite base point $x$.
Neither quadratic factor vanishes, and $W\ne0$: otherwise
$Y^2=aZ^2$ would contradict the nonsquareness of $a$ and
the projective nonzero condition. Normalize $W=1$. Then

$$
 c=\frac{N_{k(\sqrt a)/k}(Y+\sqrt a\,Z)}
 {N_{k(\sqrt b)/k}(x+\sqrt b)\,
  N_{k(\sqrt{ab})/k}(x+\sqrt{ab})}
 \in N_aN_bN_{ab},
$$

contradicting (1). On the open set with both quadratic factors
nonzero this is the restriction to a surface of the multinorm
equation, using the inverses of $x+\sqrt b$ and
$x+\sqrt{ab}$ in the last two norm factors.
At infinity ($u=0$) the equation becomes
$Y'^2-aZ'^2=cW^2$; again $W\ne0$, so a rational point
would force $c\in N_a$. It follows that $S(k)=\varnothing$.

On the other hand, at any completion $k_v$, if $a=s^2$ is a
square use the point at infinity with

$$
 (Y',Z',W)=\left(\frac{c+1}{2},\frac{c-1}{2s},1\right).
$$

Otherwise at least one of $b,ab$ is a square; choose its
square root $x_0\in k_v$. The point $(x_0,0,0)$ lies on the
affine surface, at the vertex of a degenerate fiber. It is
smooth on the surface, as the base derivative is nonzero.
These smooth vertices are outside the open set of the
multinorm equation used in the global argument.
There is therefore a local point at every place. By properness
the choices are adelic, yielding the desired failure of the
Hasse principle.
$\square$

## An elementary choice of the biquadratic extension
The existence theorem of Shafarevich is not essential for
this construction. Choose rational primes $p\equiv1\pmod8$
and $q\equiv1\pmod{8p}$, with $q>p$, both unramified in $k$.
Dirichlet's theorem (or Chebotarev for cyclotomic extensions)
ensures such primes, since only finitely many rational primes
ramify in $k$. Take $a=p,b=q$.
The normalized valuations at primes over $p$ and $q$ have
value one on their own rational prime and zero on the other.
Parity proves that $p,q,pq$ are nonsquares in $k$.

Over $\mathbb Q$, both $p,q$ are squares in the reals and
$\mathbb Q_2$; at $p$ the element $q$ is a square, and at
$q$ the element $p$ is a square by quadratic reciprocity
and Hensel's lemma. At any other odd prime both are units,
whose square classes form a group of order two. Thus
one of $p,q,pq$ is a square in every completion of
$\mathbb Q$; see also [Frei–Loughran–Newton (2018), Section 1.1, (1.1)](https://doi.org/10.1353/ajm.2018.0048).
These properties persist under base change to $k$ by restriction
of each absolute value and the induced embedding of completions.
For the classical place, ramification and local square facts
see [Milne, Algebraic Number Theory, Theorem 3.35, Propositions 7.8, 8.1–8.2, and
Theorems 7.12, 7.32–7.33](https://www.jmilne.org/math/CourseNotes/ANT.pdf).

## Example over the rationals
[Colliot-Thélène (2014), Remark 5.2](https://doi.org/10.5802/jtnb.859) gives
$13,17,221$ as the three square classes, with one a square
in every completion of $\mathbb Q$, and $5$ outside the
product of their three norm groups. The preceding surface
argument applied to these known data gives the example

$$
              y^2-13z^2=5(x^2-17)(x^2-221).
$$

The numerical multinorm obstruction is not new.

## Relation to the original proof
[Poonen (2009), Lemmas 5.2–5.3 and the remainder of Section 5](https://doi.org/10.4171/jems/159)
uses coefficient-specific Hilbert symbols and finite-field
point counts at two ramified places. Here the obstruction
belongs to the ambient multinorm problem, and the smooth
degenerate-fiber vertices replace the finite-field search.
[Hu–Liang (2023), Proposition 2.10](https://doi.org/10.1515/forum-2022-0049) adapt earlier
calculations of Wu for base-change control, explicitly specifying
local symbols. The present argument uses neither those
calculations nor density results for multinorm equations.
It is an alternative proof of the known theorem,
not a new existence theorem or a priority claim for the
classical obstruction.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/84e0179b45a8aad40276efb8d4c9344c4c89e4c2/results/group-theory-and-algebraic-geometry/poonen-chatelet-multinorm/lean) verifies the character argument,
the separable quartic and reciprocal chart, and the actual
homogeneous point correspondence over all fields concerned.
For every number field it excludes rational points and
constructs points at every completion, including the
infinity fiber and degenerate fibers. It also checks the
elementary biquadratic construction and the rational
example from the stated prior multinorm data.

The formal statements use as explicit external inputs the
classical existence and Chebotarev theorems for the biquadratic
extension, Hilbert-symbol properties and the general prescription
of an even finite-support half-invariant pattern at nonsplit
finite places (the exact Albert–Brauer–Hasse–Noether and
relative cyclic-algebra argument above). The elementary route
instead uses Dirichlet's theorem and the standard ramification,
local square and completion facts; quadratic reciprocity is
checked in Lean. The abstract geometric interface takes the
general conic-bundle model and its point correspondence from
[Poonen (2009), Lemma 3.1 and Section 5](https://doi.org/10.4171/jems/159), together with the
[valuative criterion for properness](https://stacks.math.columbia.edu/tag/0BX5)
for the adelic interpretation. It is not a Lean construction
of schemes or Brauer groups. The Hasse failure of the
particular surface is derived from these general inputs,
not assumed. All nine modules were independently replayed
with Lean 4.33.1 and Mathlib.

## AI Usage
OpenAI Dot developed the alternative proof and its formalization.

## AI Reviewers
Separate AI research and formalization reviewers checked
the source, argument, exact scope and established inputs.
The independent Lean replay checked all nine modules and
their reported axioms.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/group-theory-and-algebraic-geometry/poonen-chatelet-multinorm/note.pdf)
gave the same multinorm transfer. The present version
clarifies the full homogeneous model, the older character
formula and the external mathematical inputs in the
independently checked formalization. The original scope
and conclusion are unchanged.

## References

See [bibliography](refs.bib).
