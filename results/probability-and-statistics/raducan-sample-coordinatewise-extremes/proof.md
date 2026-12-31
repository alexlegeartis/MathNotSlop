# When an i.i.d. sample has coordinatewise extremes (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 31 December 2026

## Abstract

We prove a scale-local criterion for an i.i.d. vector sample to
have positive lower-limit probability of containing a coordinatewise
maximum or minimum. We also prove that both properties imply a
positive lower-limit probability of finding both extremes, answering
Zbăganu (2021) and Răducan et al. (2022).
The joint probability is at least the product of the marginal
probabilities minus $O(n^{-1})$ for every fixed law on
$\mathbb R^d$, including laws with ties. For independent
coordinates, the criterion reduces to endpoint atoms.

## Original questions
Let $Z_1,\ldots,Z_n$ be independent observations with law $\mu$
on $\mathbb R^d$, with the coordinatewise partial order.
A leader is an observation at least as large as every other
observation in each coordinate; an anti-leader is defined by the
reverse inequalities. Let $a_n,b_n,c_n$ be the probabilities of
a leader, an anti-leader,
and both in the same sample, respectively. A property holds if the
corresponding sequence has positive lower limit.
Zbăganu already asked the joint question in his CAIM 2021
abstract [Zbăganu (2021), A1, p. 9](https://ibn.idsi.md/sites/default/files/imag_file/Conference%20on%20Applied%20and%20Industrial%20Mathematics_2021.pdf#page=9). Răducan, Rădulescu, Rădulescu
and Zbăganu pose it again in 2022:
> “If $F$ has both the leader and the anti-leader property
> is it true or not that $F$ has the extremes property?”

Source: [Conjecture 3, §5.1, p. 15 of Răducan et al.](https://www.mdpi.com/2227-7390/10/10/1623).

They also ask for a criterion for the leader property (Section 6)
and pose two conjectures (Section 3, p. 7): adjoining an independent
scalar to a finite-support block with a greatest point preserves
leadership; two independent marginals with infinite support do not
have leadership. The latter is true for the intended support in
the positive integers (Remark 3). For unrestricted infinite
supports the endpoint qualification below is necessary. The first
criterion below is analytic, not a uniform finite decision procedure
for arbitrary input laws.

## A scale-local criterion
Write $p(z)=\mu\{z\}$, $q_+(z)=1-\mu\{w:w\le z\}$, and
$q_-(z)=1-\mu\{w:w\ge z\}$. Define

$$
 M_+(t)=\int_{\{q_+(z)\le t\}}\frac{d\mu(z)}{t+p(z)},
 \qquad t>0 .
$$

Let $Z\sim\mu$ and let $U$ be independent and uniform on $[0,1]$. Put $T=q_+(Z)+p(Z)U$. Then

$$
 a_n=n\mathbb E(1-T)^{n-1}.
\tag{1}$$

For each observation attach an independent uniform mark. Among
indices attaining the same extreme vector value, designate the one
with smallest mark. Almost surely there are no mark ties. Distinct
extreme values cannot both be leaders, so marking does not change
the ordinary event. Conditional on the tagged value and mark
$(z,u)$, another observation is favorable when its value is strictly
different and dominated by $z$, or it equals $z$ and has a larger
mark. This has probability $1-q_+(z)-p(z)u$. Independence of the
other observations gives (1), also at points with $p(z)=0$.
For $b_n$ the same rule gives $S=q_-(Z)+p(Z)U$ and
$b_n=n\mathbb E(1-S)^{n-1}$.

We record two estimates used both for the criterion and for the
joint probability. For either rank $\Xi=S,T$, take
$m=\lfloor n/2\rfloor$, $n\ge2$. Since
$m\mathbb E(1-\Xi)^{m-1}\le1$, $n/m\le3$ and
$s(1-s)^{n-m}\le2/n$ on $[0,1]$, we have, for $t\ge0$,

$$
\begin{split}
 n\mathbb E[\Xi(1-\Xi)^{n-1}]&\le 6/n,\\
 n\mathbb E[(1-\Xi)^{n-1};\ \Xi>t]&\le3e^{-nt/2}.
\end{split}
\tag{2}$$

The last bound uses $(1-s)^{n-m}\le e^{-ns/2}$.

**Theorem 1.**
The leader property holds if and only if
$\liminf_{t\downarrow0}M_+(t)>0$.
The analogous $M_-$ characterizes the anti-leader property.
For an atomless vector law, $M_+(t)=\mu\{q_+\le t\}/t$.

**Proof.**
Put $H(t)=\Pr(T\le t)$. Suppose first that $H(t)\ge\varepsilon t$
for every sufficiently small positive $t$. Taking $t=1/(2n)$
in (1) and applying Bernoulli's inequality yields
$a_n\ge\varepsilon/4$ for all sufficiently large $n$.
Conversely suppose $a_n\ge\varepsilon>0$ for all $n\ge N$.
Choose $C\ge\max(2,N,12/\varepsilon)$ and, for $0<t\le1$,
set $n=\lceil C/t\rceil$. By (2),

$$
 \varepsilon\le a_n\le nH(t)+3e^{-nt/2}\le nH(t)+\varepsilon/2.
$$

Since $nt\le C+1$, this implies $H(t)/t\ge\varepsilon/[2(C+1)]$.
Thus the leader property is equivalent to a positive lower limit
of $H(t)/t$.

Finally $H(t)\le 2tM_+(t)$ and $H(2t)\ge tM_+(t)$.
For the first inequality condition on $Z=z$ and bound the
probability by $1_{\{q_+(z)\le t\}}\min(1,t/p(z))$;
for the second and $q_+(z)\le t$, use the same minimum as a lower
bound. For $p=0$ the minimum is interpreted as $1$.
The minimum lies between $t/(t+p)$ and $2t/(t+p)$.
Combining the two comparisons proves the assertion for $M_+$.
Reflection gives the assertion for $M_-$, and the atomless formula
is immediate.
$\square$

## Finding both extremes in one sample
**Theorem 2.**
For each fixed $\mu$ there is a $\delta>0$ such that, for $n\ge2$,

$$
 c_n\ \ge\ a_n b_n - \frac{73}{n}-6e^{-n\delta/2}.
$$

In particular, the leader and anti-leader properties imply the
extremes property.

**Proof.**
In expressions involving both ranks let $x,y$ be independent
$\mu$ samples and let $U,V$ be independent uniform variables,
also independent of $x,y$. Set
$S=q_-(x)+p(x)U$ and $T=q_+(y)+p(y)V$.
Use two distinct tagged indices, one for each marked extreme.
When $x\le y$, $x\ne y$, each remaining point must lie in
$[x,y]=\{z:x\le z\le y\}$; at $x$ it must have mark greater
than $U$, and at $y$ greater than $V$. The two atom cells
are disjoint. Thus the conditional favorable probability is
$\mu[x,y]-p(x)U-p(y)V$, and independence gives

$$
 n(n-1)\mathbb E\left[
 1_{\{x\le y,\ x\ne y\}}
 \bigl(\mu[x,y]-p(x)U-p(y)V\bigr)^{n-2}\right]
 \ \le\ c_n .
\tag{3}$$

Here the integrand is defined as zero off the indicated domain.
There is at most one pair of marked extreme indices. If all
observations are equal, the same index is selected for both, and
that event contributes only to $c_n$ above.

A point mass is immediate. Otherwise, each nonconstant coordinate
$j$ has a separator $w_j$ with positive probability strictly on
each side. Choose $\delta\le1/4$ strictly below all these positive
probabilities. If $S,T\le\delta$, then $x_j<w_j<y_j$ on the
nonconstant coordinates: if $x_j\ge w_j$, its lower failure
probability $q_-(x)$ is at least $\Pr(Z_j<w_j)>\delta$, and
similarly for $y$. Constant coordinates agree almost surely.
Thus this restricted domain has $x\le y,\ x\ne y$. Its integrand
base in (3) is at least $1-S-T$ by the union bound.
Since

$$
 1-S-T=(1-S)(1-T)
 \left(1-\frac{ST}{(1-S)(1-T)}\right)
$$

and the fraction is at most $2ST$, Bernoulli's inequality yields

$$
 (1-S-T)^{n-2}\ge
 (1-S)^{n-1}(1-T)^{n-1}(1-2nST).
$$

If the last bracket is negative this bound is automatic.

By (2), independence of $S,T$ now factors the main term in (3).
Restricting both ranks costs at most $6e^{-n\delta/2}$, replacing
$n(n-1)$ by $n^2$ costs at most $1/n$, and the $2nST$
term costs at most $2n(6/n)^2=72/n$.
$\square$
Combining Theorems 1 and 2 characterizes the
extremes property as well.

## Independent coordinates
**Theorem 3.**
For independent coordinates, the law has the leader property
if and only if at most one coordinate lacks an atom at its
essential upper endpoint. For the anti-leader property, replace
upper endpoints by lower endpoints.

**Proof.**
The zero-dimensional case is immediate. If all but at most one
coordinate have such an atom, choose the
first index maximizing the exceptional coordinate, or any
coordinate if none is exceptional. In the other coordinates, the
chance that this index attains all the endpoint values is the
product of their positive masses, for every $n$. The same
selection proves Conjecture 1: the independent finite block
has its greatest value at that selected index with its original
positive probability, without independence inside the block. The
greatest point of a finite topological support has positive mass
because it is isolated in the support.

For necessity take two independent coordinates $X,Y$ with no
upper-endpoint atoms. Let $K_n$ count indices attaining the
$Y$-maximum. We have
$\mathbb E K_n/n=\mathbb E[F_Y(Y)^{n-1}]\to0$
by dominated convergence since $F_Y(Y)<1$ almost surely.
Choose thresholds $s_m$ with $u_m=\Pr(X>s_m)>0$ tending to
zero. For fixed $C>0$, take $n_m=\lceil C/u_m\rceil$.
Except with probability at most $e^{-C}$, some $X$-value
exceeds $s_m$. A leader must then be a $Y$-maximizer and an
$X$-exceedance, and the expected count of these indices is
$u_m\mathbb E K_{n_m}\to0$ by independence and $n_m u_m\le C+1$.
As $C$ is arbitrary, this gives zero lower limit. Adding
coordinates cannot create a leader when this pair has none.
Reflection proves the anti-leader conclusion.
$\square$

Consequently Conjecture 2 holds for infinite supports in
$\mathbb N$. If infinite supports can have finite endpoint
atoms, take two independent copies with mass $1/2$ at $1$
and masses $2^{-k-1}$ at $1-1/k$ for $k\ge1$.
The point $(1,1)$ then appears with probability tending to one.
In contrast, for identical unbounded marginals with masses
$p_k$ proportional to $2^{-3^k}$, let
$n_k=\lfloor p_k^{-5/2}\rfloor$. With probability tending to one
no coordinate exceeds $k$, since the tail above $k$ is
$O(p_k^3)$, whereas $n_kp_k^2\to\infty$, so some vector
$(k,k)$ occurs with probability tending to one. The lower limit is zero but the upper limit
is one, making the lower-limit convention essential.

## Related work
The original paper [Răducan et al. (2022)](https://doi.org/10.3390/math10101623) gives exact formulas in the
discrete and atomless cases and sufficient criteria in special
models. Răducan and Zbăganu [Răducan–Zbăganu (2022), Theorem 1(iii)](https://doi.org/10.3390/math10224199) prove
$c\ge ab$ under hypotheses on a smooth quasi-one-dimensional
model. Zbăganu, Răducan and Rădulescu [Zbăganu–Răducan–Rădulescu (2025), Proposition 5](https://doi.org/10.3390/math13193074)
show nonconvergence for certain irregular graph-valued samples.
Their Section 6 asks, in addition, whether convergence of both
marginal probabilities implies convergence of the joint probability
and the product formula for its limit. Our lower bound does not
assert either of these conclusions. The sparse discrete example
above illustrates nonconvergence even for independent coordinates.
For continuous marginals, Hashorva and Hüsler [Hashorva–Hüsler (2005)](https://doi.org/10.1016/j.spl.2005.05.014)
already use the unmarked moment and upper-tail formulas for multiple
maxima. Dombry and Zott [Dombry–Zott (2018), Remark 1, p. 349](https://doi.org/10.1007/s10687-018-0310-3) attribute
the equivalence of convergence of the normalized one-sided record
probability and its normalized Kendall tail to Hashorva (2002).
Dombry, Ribatet and Stoev [Dombry–Ribatet–Stoev (2018), Section 2.1](https://doi.org/10.1080/01621459.2017.1356318) study sample
concurrence with limits under max-domain-of-attraction assumptions.
The present criterion treats ties and positive lower limits directly.

Since the first publication of this note on 23 December 2026,
Stone has given related results. His 24 December manuscripts
[Stone (24 December 2026)](https://github.com/blakestone-x/math/blob/c5d9b618e9425e5ed2c48b1620fd07cce786090b/Probability/Raducan-Radulescu-Zbaganu-Extremes-Leader-Properties-20261224/paper.tex); [Stone (24 December 2026), joint-limit region](https://github.com/blakestone-x/math/blob/c5d9b618e9425e5ed2c48b1620fd07cce786090b/Probability/Raducan-Zbaganu-Sharp-Feasible-Joint-Extreme-Limit-Region-20261224/paper.tex) provide the same independent-product
classification, a joint lower-limit inequality by Poisson
association, counterexamples to the 2025 convergence and product
questions, and a study of the sharp joint-limit region. His 25 December
manuscript [Stone (25 December 2026)](https://github.com/blakestone-x/math/blob/06d427a8b0c5154f36d5993db7c59b05b8e6f3ef/Probability/Zbaganu-Raducan-Radulescu-All-Laws-Extreme-Probability-Tauberian-Criteria-20261225/paper.tex) uses uniform tie-breaking and a Tauberian
argument for both positivity and convergence of one- and two-sample
tails. His 31 December notes [Stone (31 December 2026)](https://github.com/blakestone-x/math/blob/611a236b4bb7a4604ff7464d1d9aa9da423939dd/Probability/RaducanRadulescuZbaganu-RandomSampleExtremes-CornerCriteriaAndAssociation-20261231/paper.md) give a quantile-corner
criterion and a comparison using Poissonization with error $O(n^{-1/2})$,
whereas Theorem 2 above has error $O(n^{-1})$ for each
fixed law. Stone's subsequent
[Lean development](https://github.com/blakestone-x/math/tree/bb32d93e292a465a5598a063e2c36bf751cb094d/Probability/RaducanRadulescuZbaganu-RandomSampleExtremes-CornerCriteriaAndAssociation-20261231/Lean)
of 31 December checks his corner criterion, the joint positivity
implication and the independent-coordinate classification; a
[separate package](https://github.com/blakestone-x/math/tree/bb32d93e292a465a5598a063e2c36bf751cb094d/Probability/RaducanRadulescuZbaganu-RandomSampleExtremes-CornerCriteriaAndAssociation-20261231/LeanAssociationFinite)
formalizes the finite-support Poissonized association, not the
full arbitrary-law fixed-size error estimate.

[Note 946](https://mathnotslop.github.io/notes/zbaganu-raducan-sample-leaders/)
gives another proof using uniform marks of the joint implication
posed in 2021 and again in 2022, as well as a proof of the same
independent-coordinate criterion. That note obtains a different
finite-sample estimate and separately addresses strict inequality
between the joint lower limit and the product of the marginal lower
limits. The overlapping historical clauses are counted only once.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d689f348ca28a5511be3b8cad3da97555911bc34/results/probability-and-statistics/raducan-sample-coordinatewise-extremes/lean) proves all three theorems for actual Borel
probability laws and finite i.i.d. vector samples, including the
analytic rank criterion, the joint error bound, dependent finite
blocks, the independent-coordinate classification and both discrete
examples. It uses precisely the marked-sample and half-sample
argument above. All sixteen modules were independently replayed
with Lean 4.33.1 and Mathlib; no additional mathematical hypotheses
are assumed. This verification does not cover the separate proof
or strict-inequality example in Note 946, nor a decision algorithm
for arbitrary input laws.

## AI Usage
OpenAI Dot developed the rank criterion, the paired-sample comparison,
the independent-coordinate classification and their formalization.

## AI Reviewers
Separate AI research and formalization reviewers checked the source,
the mathematical argument, scope and exact Lean statements. The
independent Lean replay checked all sixteen modules and their axioms.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/raducan-sample-coordinatewise-extremes/note.pdf)
used reciprocal multiplicities and a dyadic tail estimate. The
present version uses the equivalent marked-sample construction
and a shorter half-sample estimate, as in the formalization; it
clarifies the historical overlap, earlier antecedents and the related later work. The
mathematical claims are unchanged.

## References

See [bibliography](refs.bib).
