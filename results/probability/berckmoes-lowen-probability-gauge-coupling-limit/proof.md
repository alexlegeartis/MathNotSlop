# The question

Berckmoes and Lowen (Berckmoes and Lowen 2016, Theorem 3.11, (9), p. 8
of the preprint) ask whether
$$\lambda_{\widehat{\mathcal G}}(\xi_n\to\xi)
 \leq \inf\lambda_{\mathcal G}(\xi_n'\to\xi')$$ can be strict; the
infimum is over a common coupling with
$\mathcal L(\xi')=\mathcal L(\xi)$ and
$\mathcal L(\xi_n')=\mathcal L(\xi_n)$ for each $n$. Their probability
metrics are allowed to be non-Hausdorff and depend only on the joint
law (Berckmoes and Lowen 2016, 2). For a basis $\mathcal D$ closed under
finite maxima, the limit is
$\lambda_{\mathcal G}(\xi_n\to\xi)=\sup_{d\in\mathcal D}\limsup_n d(\xi,\xi_n)$.
The minimal metrics $\widehat d$ are the infima over couplings of the
given two laws; they form a basis of $\widehat{\mathcal G}$ by Theorem
3.5 of the original paper. Passing to the saturated gauge does not
change the limit formula: the defining domination
$d\wedge\omega\le d_{\epsilon,\omega}+\epsilon$ gives the same upper
estimate after taking the limit superior and then $\omega\to\infty$,
$\epsilon\downarrow0$.

<div class="theorem">

**Theorem 1**. *There is a compact Polish state space and a probability
uniform gauge with a $[0,1]$-valued basis for which the left side of (9)
is zero and the right side is one. The gauge separates random variables
modulo almost-sure equality.*

</div>

<div class="proof">

*Proof.* Work over $\mathbb F_2$. Let $K=\mathbb F_2^{\mathbb N}$ be the
compact product group and $G=\mathbb F_2^{(\mathbb N)}$ its subgroup of
finite-support vectors. For $a\in K$ and $g\in G$ put
$\ell_a(g)=\sum_i a_i g_i\in\mathbb F_2$. Choose an algebraic linear map
$b:K\to\mathbb F_2$ that vanishes on $G$ but takes value one at the
all-ones vector. Such a map exists by extending a basis: the all-ones
vector does not belong to $G$.

Take the compact Polish state space $X=\mathbb F_2\times K$. The group
$\mathbb F_2\times G$ acts on $X$ by translation. For each $a\in K$, its
subgroup $$H_a=\{(e,g):\ell_a(g)=e b(a)\}$$ defines a probability
pseudometric $d_a(\zeta,\eta)$, equal to zero if $\eta=(e,g)+\zeta$
almost surely for some $(e,g)\in H_a$ and equal to one otherwise. The
zero relation is an equivalence relation by the group laws, giving the
triangle inequality. For each fixed translation the almost-sure relation
is a property of the joint law, so the required probability-metric
condition holds. Use all finite maxima $d_F=\max_{a\in F} d_a$ as a
basis.

Let $\mu_0$ be uniform Haar measure on label zero times $K$, and let
$\mu_1$ be Haar measure on label one times $K$. For any finite family
$F$, there is $g\in G$ with $\ell_a(g)=b(a)$ for all $a\in F$: every
linear relation among the functionals $\ell_a$ has the corresponding
relation among $b(a)$, since $g\mapsto\ell_a(g)$ separates the elements
$a$ and $b$ is linear. Finite-dimensional duality now places
$(b(a))_{a\in F}$ in the image of the map $G\to\mathbb F_2^F$. Couple
$(0,U)$ and $(1,U+g)$ for Haar $U$ on $K$. This gives $d_F=0$. Thus
every $\widehat d_F(\mu_0,\mu_1)=0$, and the left side of (9) for the
constant target law $\mu_1$ is zero.

Consider any joint realization of the base and this constant sequence of
target laws. If infinitely many targets are not almost-sure translates
of the base by some $(1,g_n)$, $g_n\in G$, then every $d_a$ has limit
superior one. Otherwise discard finitely many terms and use the unique
such $g_n$. If the limit for the gauge were zero, for each $a$ we would
have $\ell_a(g_n)=b(a)$ eventually. In particular every coordinate of
$g_n$ is eventually zero, by testing against the finite-support
coordinate vectors. Yet $g_n$ cannot be eventually zero since
$b(\mathbf 1)=1$.

Select infinitely many nonzero $g_{n_j}$ with pairwise disjoint
supports: after any finite choice, their union is finite and all its
coordinates are eventually zero. Choose $a\in K$ equal to one at one
selected coordinate of each even-numbered support, and zero everywhere
else. Then $\ell_a(g_{n_j})$ alternates between zero and one. This
contradicts eventual equality to $b(a)$. Consequently some $d_a$ has
limit superior one in every joint realization. The right side of (9) is
exactly one.

For separation, each translation is uniquely determined by a pair of
random variables to which it applies. If every $d_a$ is zero, the common
translation lies in the intersection of all $H_a$. With label shift zero
the coordinate tests force $g=0$. With label shift one the same tests
force $g=0$ while the all-ones test contradicts $b(\mathbf 1)=1$. Thus
the intersection is trivial, proving separation modulo almost-sure
equality. ◻

</div>

# When equality is guaranteed

<div class="theorem">

**Theorem 2**. *For any probability uniform gauge admitting a countable
basis, equality holds in (9).*

</div>

<div class="proof">

*Proof.* Take increasing finite maxima $d_k$ of a countable basis. Put
$$L=\sup_k\limsup_n\widehat d_k(\xi,\xi_n).$$ If $L=\infty$, the
original inequality implies equality. Otherwise choose integers
$k(n)\to\infty$ sufficiently slowly that
$\widehat d_{k(n)}(\xi,\xi_n)\le L+1/k(n)$ for all sufficiently large
$n$. For each pair choose a coupling with $d_{k(n)}$ at most $1/n$ above
its infimum. The joint couplings share the base marginal. Lemma 3.8
of (Berckmoes and Lowen 2016) glues them to one countable joint coupling
with a single base variable. For each fixed $k$, eventually $k(n)\ge k$,
so the limit superior of $d_k$ on this joint coupling is at most $L$.
Taking the supremum over $k$ proves the reverse inequality. ◻

</div>

In particular this applies to a basis of finite metrics continuous as
functions of the joint law when $X$ is compact:
$C(\mathcal P(X\times X))$ with the supremum norm is separable, so a
dense countable subfamily of the basis has the same saturated gauge.
Thus the failure above requires going beyond such countably generated
gauges.

# Related work

The original Theorem 3.9 gives equality for a single probability metric,
using a joint-coupling lemma. Our countable-basis extension uses the
same gluing step with a diagonal choice of metrics. The uncountable
translation gauge resolves the separate strictness question in Theorem
3.11. Targeted literature and catalogue searches did not identify a
prior solution to this precise question; this is not a claim about
strictness in any particular classical probability metric.

# AI Usage

OpenAI Dot located the original question, constructed the finite-support
translation gauge and derived the countable-basis equality argument.

# AI Reviewers

An independent OpenAI Dot mathematical review checked the finite-system
duality, pseudometric and saturation definitions, subsequence
contradiction, separation and countable coupling argument. No formal
verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bl" class="csl-entry">

Berckmoes, Ben, and Bob Lowen. 2016. “A Note on Probability Metrics in a
Categorical Setting.” *Applied Categorical Structures*.
<https://doi.org/10.1007/s10485-016-9448-9>.

</div>

</div>
