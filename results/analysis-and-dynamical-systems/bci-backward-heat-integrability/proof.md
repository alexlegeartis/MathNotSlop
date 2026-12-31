# Sharp integrability thresholds for backward heat flow (2010)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 22 December 2026; revised 31 December 2026

## Abstract

We prove that the backward $L^p$-integrability assertion of Bauer,
Coburn and Isralowitz (2010) fails even for bounded smooth real
functions in every Euclidean dimension. Given any $\beta>0$,
two initial functions can be chosen so that their heat transforms
belong to $L^p$ precisely for $pt\ge\beta$ and $pt>\beta$,
respectively, simultaneously for all $1\le p<\infty$ and all
positive times. Every derivative of the initial functions
vanishes at infinity.

For a bounded function $g$ on $\mathbb R^d$, write its heat transform
at positive time $t$ as
$$
 H_tg(x)=(4\pi t)^{-d/2}
 \int_{\mathbb R^d}\exp\!\left(-\frac{|x-y|^2}{4t}\right)g(y)\,dy.
$$
This is the heat normalization of Bauer, Coburn and
Isralowitz [(1.1), p. 59](https://doi.org/10.1016/j.jfa.2010.03.016) in real dimension $d=2n$
when $\mathbb C^n$ is identified with $\mathbb R^{2n}$.
Their question, for a fixed $1\le p<\infty$ and initial data in
heat $\mathrm{BMO}^1$, includes the following bounded-data case:

If $g\in L^\infty(\mathbb C^n)$ and $H_{t_0}g\in L^p(\mathbb C^n)$
for some $t_0>0$, must $H_tg\in L^p(\mathbb C^n)$ hold for
every $t>0$? The authors also ask about all real dimensions.
Their Theorem 7 gives a positive result under the additional
hypothesis that the heat mean oscillation of $g$ of order one
at time $t_0$ belongs to $L^p$, not just that $g$ is bounded.
The examples below show that the extra hypothesis cannot simply
be omitted.

**Theorem.**
For every integer $d\ge1$ and every $\beta>0$ there exist real
functions $g_0,g_1$ on $\mathbb R^d$, smooth with all their
derivatives (including order zero) vanishing at infinity, such that
simultaneously for every finite real $p\ge1$ and $t>0$,
$$
 H_tg_0\in L^p(\mathbb R^d)\iff pt\ge\beta,\qquad
 H_tg_1\in L^p(\mathbb R^d)\iff pt>\beta.
$$

The idea is to spread each oscillating Gaussian over a region whose
length compensates for its heat damping. Increasing its frequency
then makes the product $pt$ decisive. A second, smaller term in
the exponent permits either behavior at the threshold.

**Proof.**
*One-dimensional construction.*
Fix $b\in\{0,1\}$, and for $k\ge1$ set
$$
 A_k=\exp(-k),\qquad w_k=k^2,\qquad
 R_k=\exp(\beta w_k^2+bw_k).
$$
We shall choose centers $c_k\in\mathbb R$ depending only on
$\beta,b$. Define
$$
 f_k(x)=A_k\exp\!\left(-\frac{(x-c_k)^2}{R_k^2}\right)
                    \cos(w_k(x-c_k)),\qquad
 h_b(x)=\sum_{k\ge1} f_k(x).
$$
As $R_k\ge1$, the $m$th derivative of the Gaussian factor has
supremum norm at most a constant $C_m$ independent of $k$:
the $m$th derivative of $e^{-z^2}$ is a polynomial times
$e^{-z^2}$, and the change of scale introduces $R_k^{-m}$.
Such derivatives all vanish at infinity. The product rule
therefore bounds
$$
 \|f_k^{(m)}\|_\infty
 \le C'_m A_k(1+w_k)^m.
$$
For each $m$ the right side is summable. Uniform convergence
of the series and every derivative series proves that $h_b$
is smooth and that all its derivatives vanish at infinity,
by approximation by finite sums. In particular it is bounded,
and the heat integral of its series equals the sum of heat
integrals by dominated convergence.

*Heat transform of a packet.*
For each $t>0$ put $q_{k,t}=1+4t/R_k^2$. The classical Gaussian
Fourier integral in its translated real-part form reads, for $a>0$,
$$
 \begin{split}
 &\int_{\mathbb R} e^{-a(y-m)^2}\cos(w(y-c))\,dy\\
 &\qquad=\sqrt{\pi/a}\,e^{-w^2/(4a)}\cos(w(m-c)).
 \end{split}
$$
It follows from
$\int_{\mathbb R} e^{-a z^2+iwz}\,dz
=\sqrt{\pi/a}\,e^{-w^2/(4a)}$ by the substitution $z=y-m$
and taking real parts; all integrands are absolutely integrable.
Completing the square in the heat integral for $f_k$, using
$q=q_{k,t}$, gives
$$
 -\frac{(x-y)^2}{4t}-\frac{(y-c_k)^2}{R_k^2}
 =-\frac{(x-c_k)^2}{R_k^2 q}
  -\frac q{4t}\left(y-c_k-\frac{x-c_k}{q}\right)^2 .
$$
Apply the Gaussian integral with $a=q/(4t)$ and
$m=c_k+(x-c_k)/q$ to obtain
$$
H_tf_k(x)=
 \frac{A_k}{\sqrt{q_{k,t}}}
 \exp\!\left(-\frac{tw_k^2}{q_{k,t}}
            -\frac{(x-c_k)^2}{R_k^2q_{k,t}}\right)
 \cos\!\left(\frac{w_k(x-c_k)}{q_{k,t}}\right).\tag{1}
$$

*Upper norm bound.*
For fixed finite $p\ge1$ and $t>0$, integration of the
Gaussian envelope in (1) gives
$$
 \|H_tf_k\|_p\le
 (\pi/p)^{1/(2p)} A_k R_k^{1/p}
 q_{k,t}^{1/(2p)-1/2}\exp(-tw_k^2/q_{k,t}).
$$
The power of $q_{k,t}$ is nonpositive. Moreover,
$R_k^2\ge R_k\ge\beta w_k^2$ by $e^u\ge 1+u$, so
$$
 0\le tw_k^2-\frac{tw_k^2}{q_{k,t}}
 =\frac{4t^2w_k^2}{R_k^2q_{k,t}}\le\frac{4t^2}{\beta}.
$$
In particular
$$
\|H_tf_k\|_p\le C_{p,t,\beta}
  \exp\!\left((\beta/p-t)w_k^2+(b/p)w_k-k\right).\tag{2}
$$
This is summable in $k$ when $pt>\beta$, since $w_k=k^2$,
and also when $pt=\beta$ and $b=0$.
The triangle inequality in $L^p$ and Fatou's lemma for the
pointwise limit of partial sums show $H_th_b\in L^p$ in
these cases.

*Separation and the lower norm bound.*
We need the opposite estimate on each packet's main region,
without cancellation from the other packets.
Put
$$
 K=\frac{e^{-1}}{\sqrt{1+4\beta}},\qquad
 \epsilon_{jk}=\frac K4\,2^{-k}A_j e^{-\beta w_j^2}.
$$
For each ordered pair of indices define the required separation
$$
 D_{jk}=R_j+R_k+
   \sqrt{(R_k^2+4\beta)(1+A_k/\epsilon_{jk})}.
$$
Choose $c_1=0$ and, for $k\ge2$,
$$
 c_k=c_{k-1}+1+\sum_{j<k}(D_{jk}+D_{kj}).
$$
All $D_{jk}$ are nonnegative; hence the centers are increasing
and $|c_j-c_k|\ge D_{jk}$ for every $j\ne k$.
For any $x$ in $I_j=[c_j-R_j,c_j+R_j]$ it follows that
$$
 \frac{(x-c_k)^2}{R_k^2+4\beta}\ge A_k/\epsilon_{jk}.
$$
Using $e^u\ge u$ and positivity, this implies
$$
 A_k\exp\!\left(-\frac{(x-c_k)^2}{R_k^2+4\beta}\right)
 \le\epsilon_{jk}\qquad(k\ne j).
$$
For $0<t\le\beta$ the absolute value of (1)
is bounded by the left side, since $R_k^2q_{k,t}=R_k^2+4t$,
$q_{k,t}\ge1$ and $tw_k^2/q_{k,t}\ge0$. Consequently
$$
\sum_{k\ne j}|H_tf_k(x)|
 \le\frac K4 A_j e^{-\beta w_j^2}
 \qquad (x\in I_j,\ 0<t\le\beta).\tag{3}
$$
The centers and bounds were chosen independently of $p$ and $t$.

On $I_j$ we have $q_{j,t}\le1+4\beta$,
$(x-c_j)^2/(R_j^2q_{j,t})\le1$ and
$tw_j^2/q_{j,t}\le tw_j^2$. Thus the positive envelope of
$H_tf_j$ is at least $K A_j e^{-tw_j^2}$ there.
With $\alpha_j=w_j/q_{j,t}$, let
$$
 E_j=\{x\in I_j:|\cos(\alpha_j(x-c_j))|\ge1/2\}.
$$
By (3) and $t\le\beta$, at every $x\in E_j$,
$$
|H_th_b(x)|\ge\frac K4 A_j e^{-tw_j^2}.\tag{4}
$$
For all sufficiently large $j$, uniformly for $0<t\le\beta$,
$\alpha_jR_j\ge2$, since $\alpha_j\ge w_j/(1+4\beta)$
and $R_j\ge1$. The cosine-square integral is then
$$
 \int_{I_j}\cos^2(\alpha_j(x-c_j))\,dx
 =R_j+\frac{\sin(2\alpha_jR_j)}{2\alpha_j}
 \ge\frac{3R_j}{4}.
$$
The same integral is at most
$|E_j|+(2R_j-|E_j|)/4$, by separating the good set
from its complement. Hence $|E_j|\ge R_j/3\ge R_j/4$.
Using (4), we obtain, for every such $j$,
$$
 \int_{\mathbb R}|H_th_b(x)|^p\,dx
 \ge \frac14(K/4)^p
     \exp\!\left((\beta-pt)w_j^2+bw_j-pj\right).
$$
These individual lower bounds grow without bound as $j\to\infty$
if $pt<\beta$, or if $pt=\beta$ and $b=1$.
Both regimes have $t\le\beta$ because $p\ge1$, exactly
the time range for which the cancellation estimate was proved.
In these cases $H_th_b\notin L^p(\mathbb R)$.
Together with (2) this gives both threshold equivalences
in one dimension.

*Passage to arbitrary dimension.*
For $d>1$ and $x=(x_1,x')\in\mathbb R\times\mathbb R^{d-1}$, set
$$
 g_b(x)=h_b(x_1)e^{-|x'|^2}.
$$
For $d=1$ set $g_b=h_b$ (the transverse factor is one).
The product of two smooth functions on the separate factors
with every derivative bounded and vanishing at infinity
has the same regularity on their product. In fact each mixed
partial derivative is a product of the corresponding derivatives
of the factors. If $|x|\to\infty$ then at least one of the
two factor norms tends beyond any fixed bound. Using boundedness
of the other factor gives decay of each product. Equivalently,
for smooth functions $F,G$ the iterated Fréchet derivative
satisfies the Leibniz norm inequality
$$
 \|D^m(FG)(x)\|
 \le\sum_{i=0}^m\binom mi\|D^iF(x)\|\,\|D^{m-i}G(x)\|.
$$
For $F(x)=h_b(x_1)$ and $G(x)=e^{-|x'|^2}$ use the norm-one
coordinate projections in each derivative; this is the same
product-decay argument. The Gaussian derivatives on the transverse
space are polynomials times the Gaussian. Thus $g_b$ has the required
regularity and boundedness.

The normalized heat kernel factors under this Cartesian splitting.
Fubini's theorem, using boundedness of the initial data, and the
Gaussian integral with zero frequency imply
$$
 H_tg_b(x)=(H_th_b)(x_1)\,
 (1+4t)^{-(d-1)/2}\exp(-|x'|^2/(1+4t)).
$$
The transverse factor is strictly positive and belongs to every
finite $L^p$ for $p\ge1$; its $p$th power has strictly positive
finite integral. Tonelli's theorem therefore implies
$H_tg_b\in L^p(\mathbb R^d)$ exactly when
$H_th_b\in L^p(\mathbb R)$. In dimension one this is an identity.
The one-dimensional equivalences complete the proof.
∎

Taking $\beta=1$, $t_0=1/p$ and $t=1/(2p)$ with the function
$g_0$ gives the negative answer to Question 2 for each $p$ and
each positive integer dimension. In every complex dimension
the identification with even real dimension preserves the
Lebesgue measure and the kernel (1.1).

## Related Work
[Bauer, Coburn and Isralowitz, Theorems 5–7, pp. 65–67](https://doi.org/10.1016/j.jfa.2010.03.016)
prove invariance of vanishing at infinity, bounded heat transforms,
and, under the stronger mean-oscillation condition, integrability.
They credit Jingbo Xia for the argument for the vanishing-at-infinity
equivalence in all real dimensions. Their unbounded complex chirp
following Question 2 lies outside $\mathrm{BMO}^1$ and so does
not settle the bounded-data question. Our examples are consistent
with the vanishing-at-infinity result.
[Looi, Theorem 1.2 and Lemma 2.2](https://arxiv.org/abs/2601.20859v3) uses widely
separated Schwartz blocks to control interactions at chosen
centers in his constructions for the Berger--Coburn endpoint
conjecture and the related compactness conjecture. That
is a related separation method; our packets instead have
summable global derivative bounds and yield precise
$L^p$ thresholds over all positive times, for bounded initial
data. [Virtanen, Theorem 1.3](https://arxiv.org/abs/2609.11853v3) answers the
distinct Question 3 of Bauer, Coburn and Isralowitz about
Schatten membership and integrability of the heat transform
at time $1/4$. We make no claim concerning those operator
questions or exhaustive priority.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/af140e146616da585df52ac3dd70047bec81313c/results/analysis-and-dynamical-systems/bci-backward-heat-integrability/lean) checks the actual normalized
heat convolution on Cartesian Euclidean space, both threshold
equivalences for the same two functions before choosing $p,t$,
the smoothness and all derivative decay assertions, and the
negative answer in every positive real dimension, conditional
on two standard results. The twenty-three modules have been
independently replayed. The explicit inputs are the translated
Gaussian cosine integral used in (1) and the iterated
Fréchet Leibniz norm inequality used for products.
The former is a direct real-part specialization of
[Mathlib's Gaussian Fourier integral](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L194-L204);
the latter is the scalar real specialization of
[Mathlib's iterated derivative product bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/ContDiff/Bounds.lean#L275-L281).
Both are already established in Mathlib; their applications to
the explicit input statements are outside the replayed
development. Neither input assumes any assertion about
the backward-integrability problem itself.

## AI Usage
OpenAI Dot developed the separated modulated-Gaussian
construction, the endpoint estimates and the formalization.

## AI Reviewers
Separate AI reviewers checked the source question, the proof,
and the precise mathematical inputs. An independent Lean replay
checked all twenty-three modules.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/bci-backward-heat-integrability/note.pdf)
used packets of frequency $k$ throughout $\mathbb R^d$.
The revised proof uses the square-index subsequence $k^2$ in
one dimension, extends by a transverse Gaussian, makes the
separation and good-set estimates explicit, and records the
matching formalization with its two established inputs.
The mathematical conclusions are unchanged.

## References

1. Wolfram Bauer, L. A. Coburn, and Joshua Isralowitz. Heat flow, BMO, and the compactness of Toeplitz operators. *Journal of Functional Analysis*, 259(1):57–78, 2010. [DOI](https://doi.org/10.1016/j.jfa.2010.03.016).
2. Sam Looi. Counterexamples to the Berger–Coburn conjecture, 2026. [arXiv:2601.20859v3](https://arxiv.org/abs/2601.20859v3).
3. Jani A. Virtanen. Critical Schatten exponents for the Berger–Coburn endpoint problem, 2026. [arXiv:2609.11853v3](https://arxiv.org/abs/2609.11853v3).
