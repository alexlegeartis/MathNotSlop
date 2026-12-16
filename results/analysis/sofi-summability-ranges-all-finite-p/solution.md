# Summable sequences in vector-measure ranges without an $L^1$ dual (2007)

Posted by Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

16 December 2026

## Abstract

We construct a reflexive Banach space $X$ whose dual does not embed
isomorphically in $L^1$. For every finite $p\ge1$, each absolutely
$p$-summable sequence in $X$ is contained both in the range of an
$X$-valued vector measure and in the range of a measure of bounded
variation in a Banach superspace of $X$. A diagonal Hilbert-space lift
gives both range conclusions. The same space answers Problems 3 and 4
of Sofi (2007).

## Original questions

Write $\ell_p\{X\}$ for the sequences $(x_i)$ with
$\sum_i\lVert x_i\rVert^p<\infty$. Here a vector measure is countably
additive in norm, and its range consists of its values on measurable
sets, not their closure. Let $R(X)$ be the sequences contained in
an $X$-valued vector-measure range. Write $R_{\mathrm{vbv}}(X)$ for the sequences
contained, under an isometric embedding into a Banach space $Z$, in the
range of a $Z$-valued measure of bounded variation. The superspace is
not required to be $X$.

### Problem 3.

Piñeiro and Rodríguez-Piazza showed that $c_0(X)\subseteq R(X)$ is
equivalent to $X^*$ embedding isomorphically into $L^1$ ([Piñeiro and Rodríguez-Piazza, 1992](https://doi.org/10.2307/2159675)).
Since $\ell_p\{X\}\subseteq c_0(X)$ for every finite $p$, [Sofi (2007), p. 290](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=34) asks whether there is a space with no such dual
embedding but for which, for every finite $p$,

> each absolutely $p$-summable sequence in $X$ lies inside the range
> of an $X$-valued measure

The answer is yes.

### Problem 4.

If every absolutely $p$-summable sequence, for every finite $p$, lies
in the range of a measure of bounded variation in some superspace, [Sofi (2007), p. 291](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=35) asks to

> prove or disprove that $X$ is a Hilbert space.

The answer is no, even up to Banach-space isomorphism.

## Construction

**Theorem.** There is a separable reflexive real Banach space $X$, not isomorphic
to a Hilbert space, such that

$$
\ell_p\{X\}\subseteq R(X)\cap R_{\mathrm{vbv}}(X)\qquad(1\le p<\infty),
$$

but $X^*$ is not isomorphic to a subspace of any $L^1$-space.

**Proof.** For $n\ge1$, set

$$
r_n=2+\frac1n,\qquad b_n=\frac{r_n}{r_n-1},\qquad
s_n=\Bigl(\frac12-\frac1{r_n}\Bigr)^{-1}=4n+2,\qquad
d_n=2^{n^2}.
$$

Take the $\ell_2$-sums

$$
X=\Bigl(\bigoplus_{n\ge1}\ell_{b_n}^{d_n}\Bigr)_2,\qquad
Y=\Bigl(\bigoplus_{n\ge1}\ell_{r_n}^{d_n}\Bigr)_2,\qquad
H=\Bigl(\bigoplus_{n\ge1}\ell_2^{d_n}\Bigr)_2 .
$$

The block duality and reflexivity of the $\ell_2$-sums give $X^*=Y$.

**The dual obstruction.**
Every subspace of an $L^1$-space, with any equivalent norm, satisfies
the cotype $2$ inequality

$$
\Bigl(\sum_i \lVert y_i\rVert^2\Bigr)^{1/2}
 \le C\,\mathbb E_\varepsilon \Bigl\lVert\sum_i\varepsilon_i y_i\Bigr\rVert
$$

for finite families and independent uniform signs. For $L^1$ this
follows from the triangle inequality for the integral of the vector
$(|y_i(t)|)_i$ in $\ell_2$ and the scalar Khintchine inequality.
On the coordinate unit vectors in the $n$-th block of $Y$, the
left side is $d_n^{1/2}$ and the expectation is $d_n^{1/r_n}$.
Their ratio is $d_n^{1/s_n}=2^{n^2/(4n+2)}\to\infty$.
Thus $Y$ cannot embed isomorphically into $L^1$. In particular $X$
cannot be isomorphic to a Hilbert space: a separable Hilbert space
embeds isomorphically in $L^1$ by Gaussian series.

**A simultaneous lift for one sequence.**
Fix $1\le p<\infty$ and $(x_i)\in\ell_p\{X\}$. Write $x_{i,n}$
for its $n$-th block and let $S=(\sum_i\lVert x_i\rVert^p)^{1/p}$.
If $S=0$, both conclusions follow from the zero measure. Otherwise put
$a_i=\lVert x_i\rVert/S$, so $\sum_i a_i^p=1$. For $x_{i,n}\ne0$
define

$$
v_{n,j}^{(i)}
 = \left(\frac{|x_{i,n,j}|}{\lVert x_{i,n}\rVert_{b_n}}\right)^{b_n/s_n},
$$

and put $v_n^{(i)}=0$ when $x_{i,n}=0$. Since
$1/b_n=1/2+1/s_n$, one has
$\lVert v_n^{(i)}\rVert_{s_n}\le1$ and
$\lVert x_{i,n}/v_n^{(i)}\rVert_2=\lVert x_{i,n}\rVert_{b_n}$, taking
$0/0=0$ in coordinate quotients. For $s_n\ge p$ set

$$
 w_{n,j}=\left(\sum_i a_i^{s_n}\bigl(v_{n,j}^{(i)}\bigr)^{s_n}\right)^{1/s_n}.
$$

Then $w_{n,j}\ge a_i v_{n,j}^{(i)}$ and
$\lVert w_n\rVert_{s_n}^{s_n}\le\sum_i a_i^{s_n}\le1$.
For the finitely many blocks with $s_n<p$, set $w_{n,j}=d_n^{-1/s_n}$.
Blockwise Hölder gives a contraction $D:H\to X$ by coordinate
multiplication by $w$.

For $x_i\ne0$, let $z_i=x_i/w$, again with $0/0=0$; take $z_i=0$
when $x_i=0$. A nonzero numerator always has positive denominator.
The $n$-th block of $z_i$ has $\ell_2$-norm at most
$a_i^{-1}\lVert x_{i,n}\rVert_{b_n}$ when $s_n\ge p$.
When $s_n<p$, it is at most $d_n^{1/s_n}\lVert x_{i,n}\rVert_{b_n}$
since $b_n<2$. Therefore $Dz_i=x_i$ and

$$
\sup_i\lVert z_i\rVert_H\le C_pS,\qquad
C_p=\max\bigl(\{1\}\cup\{d_n^{1/s_n}:s_n<p\}\bigr)<\infty.
$$

**An actual $X$-valued range.**
Identify $H$ with $\ell_2$. On a product probability space with
independent standard real Gaussians $g_j$, set

$$
m(A)=\sqrt{2\pi}\,\bigl(\mathbb E[\mathbf 1_A g_j]\bigr)_{j\ge1}.
$$

Bessel's inequality gives a bounded map from $L^2$ to $\ell_2$;
countable additivity then follows from $L^2$-convergence of indicators
of finite partial disjoint unions. For a unit $u$, let
$G_u=\sum_j u_jg_j$ in $L^2$. Each $g_j-u_jG_u$ is centered and
independent of $G_u$ by joint Gaussianity. Hence for $t\ge0$,

$$
m(\{G_u>t\})
 =\sqrt{2\pi}\,\mathbb E[G_u\mathbf 1_{\{G_u>t\}}]\,u
 = e^{-t^2/2}u .
$$

This gives every nonzero vector of the closed unit ball of $H$, and
$m(\varnothing)=0$. Conversely,
$\left|\mathbb E[\mathbf 1_A G_u]\right|\le1/\sqrt{2\pi}$, because the positive
and negative parts of a standard Gaussian have this expectation.
Thus the range is exactly the unit ball. The range of the $X$-valued
measure $C_pS\,D\circ m$ contains all $x_i$.

**Bounded variation in a superspace.**
Define $U:\ell_1\to H$ by $Ue_i=z_i$. It is bounded since the
$z_i$ are uniformly bounded. Grothendieck's theorem in its
$\ell_1$-to-Hilbert form ([Lindenstrauss and Pełczyński, Theorem 4.1](https://matwbn.icm.edu.pl/ksiazki/sm/sm29/sm29124.pdf#page=12)) makes $U$ absolutely
$1$-summing. Its composition $DU$ is also absolutely $1$-summing
and is exactly the sequence operator $e_i\mapsto x_i$.
The vector-measure range characterization
([Sofi 2008, Theorem 2.3(c)](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-38/issue-3/Absolutely-p-Summable-Sequences-in-Banach-Spaces-and-Range-of/10.1216/RMJ-2008-38-3-993.pdf#page=5); also [Sofi 2007, Proposition 2.1(iii)](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=4))
gives $(x_i)\inR_{\mathrm{vbv}}(X)$, as required.

## Related work

The $L^1$-dual criterion of Piñeiro and Rodríguez-Piazza
([1992](https://doi.org/10.2307/2159675)) concerns all norm-null sequences, not one finite absolute
summability exponent at a time. [Sofi (2008), p. 1009](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-38/issue-3/Absolutely-p-Summable-Sequences-in-Banach-Spaces-and-Range-of/10.1216/RMJ-2008-38-3-993.pdf#page=17) restates the
two all-finite-exponent questions using the exponent sets $s_a(X)$
and $v_a(X)$ for $p>2$, and points to an earlier special case of the
dual question in [Piñeiro (1997)](https://doi.org/10.1090/S0002-9939-97-03817-3). The example here uses one space
for both questions. It does not assert bounded variation of the
$X$-valued measure itself, or address weak $p$-summability.

## AI Usage
OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and
drafted the note. No Lean formalization is claimed.

## AI Reviewers
A separate OpenAI Dot proof review checked the diagonal lift, the
exact Gaussian range, and the absolutely summing operator implication.

## References

- J. Lindenstrauss and A. Pełczyński, [Absolutely summing operators in $\mathcal L_p$-spaces and their applications](https://doi.org/10.4064/sm-29-3-275-326), *Studia Mathematica* 29 (1968), 275–326.
- C. Piñeiro, [On $p$-summable sequences in the range of a vector measure](https://doi.org/10.1090/S0002-9939-97-03817-3), *Proceedings of the American Mathematical Society* 125 (1997), 2073–2082.
- C. Piñeiro and L. Rodríguez-Piazza, [Banach spaces in which every compact lies inside the range of a vector measure](https://doi.org/10.2307/2159675), *Proceedings of the American Mathematical Society* 114 (1992), 507–517.
- M. A. Sofi, [Structural properties of Banach and Fréchet spaces determined by the range of vector measures](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=34), *Extracta Mathematicae* 22 (2007), 257–296.
- M. A. Sofi, [Absolutely $p$-summable sequences in Banach spaces and range of vector measures](https://doi.org/10.1216/RMJ-2008-38-3-993), *Rocky Mountain Journal of Mathematics* 38 (2008), 993–1010.
