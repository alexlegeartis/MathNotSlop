# The cardinal threshold for the weak Lebesgue property (2015)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

16 December 2026

## Abstract

The spaces $c_0(\kappa)$ and $\ell_p(\kappa)$, $1<p<\infty$, have
the weak Lebesgue property exactly when $\kappa$ is smaller than the
least cardinality of a set of reals without strong measure zero. The
failure at and above that cardinal was already known. We prove the
lower bound for every Banach space whose dual density is below the
same cardinal, using uniform control of scalar oscillation sets.

## Original question
A Banach space $X$ has the *weak Lebesgue property* (WLP) if
every Riemann integrable $f:[0,1]\to X$ is weakly continuous outside a
Lebesgue null set. At Warwick in 2015,
Martínez-Cervantes ([slide 8](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/rbst/prog/martinezcervantes.pdf#page=28)) asked:

> What is the minimum cardinality of a set $\Gamma$ such
> that $c_0(\Gamma)$ does not have the WLP?

His subsequent paper ([Theorem 2.7](https://arxiv.org/pdf/1510.08801#page=6)) shows that the threshold
is the same for $c_0$ and every $\ell_p$, $1<p<\infty$. In July
2016 Rodríguez recorded its Hilbert-space form as Problem 3.2
([preprint p. 9](https://arxiv.org/pdf/1607.07787v1#page=9)):

> For which cardinals $\kappa$ does the space $\ell_2(\kappa)$ have the WLP?

A set $S\subseteq\mathbb R$ has *strong measure zero* if for
every sequence of positive reals $(\delta_n)$ it is covered by
intervals $J_n$ with $|J_n|<\delta_n$. Let
$\theta=\operatorname{non}(\mathrm{SN})$ be the least cardinality of a set without
strong measure zero. Countable sets have strong measure zero, so
$\theta>\aleph_0$.

**Theorem.** Every real Banach space $X$ with $\operatorname{dens}(X^*)<\theta$, where density
is taken in norm, has the WLP. Consequently, for every cardinal
$\kappa$ the spaces $c_0(\kappa)$ and $\ell_p(\kappa)$,
$1<p<\infty$, have the WLP if and only if $\kappa<\theta$.

## Strong measure zero in a compact family
Let $\lambda$ denote Lebesgue measure, $\lambda^*$ its outer measure,
and $K^r$ the open $r$-neighborhood of $K$ in $[0,1]$.

**Lemma.** Let $\mathcal F$ be a family of compact subsets of $[0,1]$ with

$$
\lim_{r\downarrow0}\sup_{K\in\mathcal F}\lambda(K^r)=0 .
$$

If $|\mathcal F|<\theta$, then
$\lambda^*(\bigcup_{K\in\mathcal F}K)=0$.

**Proof.** Ignore any empty member and suppose the family is nonempty. Its
Hausdorff-metric closure $\mathcal K$ in the compact space of nonempty
compact subsets of $[0,1]$ is compact. Every member of $\mathcal K$
is null: for any $\varepsilon>0$ choose $r>0$ with
$\lambda(K^r)<\varepsilon$ uniformly on $\mathcal F$, and approximate
the member in Hausdorff distance $<r$ to enclose it in such a $K^r$.

Let $\pi:C\to\mathcal K$ be a continuous surjection from the
middle-third Cantor set, and choose one preimage of each $K\in\mathcal F$.
The set $S\subset C$ of chosen points has strong measure zero.

Fix $\varepsilon>0$. For each $n\ge1$ and $z\in C$, choose a
relatively open $O_{n,z}\supset\pi(z)$ of measure $<\varepsilon2^{-n}$.
Hausdorff continuity gives an open neighborhood $V_{n,z}$ of $z$
in $C$ such that $\pi(w)\subset O_{n,z}$ for $w\in V_{n,z}$.
For each $n$, the cover $(V_{n,z})_{z\in C}$ has a positive
Lebesgue number $\delta_n$. Cover $S$ by intervals $J_n$ of length
less than $\delta_n$. Each nonempty $S\cap J_n$ lies in a single
$V_{n,z}$, so all its images lie in a single $O_{n,z}$. These open
sets cover $\bigcup_{K\in\mathcal F}K$, with total measure at most
$\varepsilon$. Let $\varepsilon$ tend to zero.

## The positive direction
Let $f:[0,1]\to X$ be Riemann integrable, and hence bounded. Fix
$a>0$. For $u\in B_{X^*}$, put
$K_u=\{t:\operatorname{osc}(u\circ f,t)\ge a\}$, where the oscillation is the
infimum over relative neighborhoods of $t$ of the diameter of the
image. These sets are closed by upper semicontinuity of oscillation.

Given $\varepsilon>0$, choose an interval partition $P$ with $N$
cells so fine that any two tagged sums on $P$ differ in norm by less
than $a\varepsilon/4$. Fix $u$, and select the cells whose interiors
meet $K_u$. In each selected cell choose two interior tags on which
$u\circ f$ differs by more than $a/2$, ordering them from high to
low; take identical tags elsewhere. The absolute value under $u$ of
the difference of the two tagged sums is greater than $a/2$ times the
total length of the selected cells if any are selected. The total
length is therefore at most $\varepsilon/2$.

The union of the selected closed cells and the $N+1$ partition
endpoints contains $K_u$. Its $r$-neighborhood has measure at most
$\varepsilon/2+2r(2N+1)$. Since $P$ was fixed independently of $u$,
we have

$$
\lim_{r\downarrow0}\sup_{u\in B_{X^*}}\lambda(K_u^r)=0 .
$$

For a norm-dense $D\subseteq B_{X^*}$ of cardinality $<\theta$,
the lemma applied at each $a=1/m$ shows that all $u\circ f$,
$u\in D$, are continuous outside the same null set. There, the scalar
functions $x^*\circ f$ are continuous for all $x^*\in X^*$, by norm
approximation of unit functionals and boundedness of $f$. Thus $f$
is weakly continuous outside a null set. For infinite $\kappa$,
the duals of $c_0(\kappa)$ and $\ell_p(\kappa)$, $1<p<\infty$,
have norm density $\kappa$; the finite cases follow from the same
argument since $\theta>\aleph_0$.

## The known failure at the threshold
We recall the failure argument of Martínez-Cervantes
([Theorem 2.8](https://arxiv.org/pdf/1510.08801#page=6)). Pawlikowski's theorem ([1996](https://link.springer.com/article/10.1007/BF02761100)) gives a set
$A\subset\mathbb R$ of cardinality $\theta$ and a closed null set
$F$ with $\lambda^*(A+F)>0$. By bounded truncations (using countable
subadditivity), rescaling, and translating, one can take $F$ compact
and $A+F\subset(0,1)$ with still positive outer measure.

Well-order $A=\{a_\alpha\}$. Assign each $t\in A+F$ to the first
translate $a_\alpha+F$ containing it, let $f(t)=e_\alpha$ there,
and put $f(t)=0$ off $A+F$. This is defined in each of the sequence
spaces with $\kappa\ge\theta$. For a partition of mesh $<r$, the
coefficient $m_\alpha$ of $e_\alpha$ in its tagged sum is the total
length of cells assigned to $\alpha$. This is bounded by the measure
of the $r$-neighborhood of $a_\alpha+F$ in $\mathbb R$, which
equals a common bound $b(r)\to0$. Since the coefficients are
nonnegative and sum to at most one, the norm of the sum is at most
$b(r)$ in $c_0$ and $b(r)^{1-1/p}$ in $\ell_p$. Thus $f$ is
Riemann integrable, with integral zero. At each point of $A+F$ its
assigned coordinate is $1$ but vanishes at arbitrarily close points
outside the corresponding translate. It is not weakly continuous
there. This proves the claimed failure.

## Related work
Martínez-Cervantes ([Theorems 2.1 and 2.8](https://arxiv.org/pdf/1510.08801#page=6)) proves the
positive direction below $\operatorname{cov}(\mathcal M)$, the covering number
for meager sets, and failure at or above $\operatorname{non}(\mathrm{SN})$.
These two cardinals can differ. Comparing high and low tags in a
fixed partition already appears in his proof of Theorem 2.7.
The proof above takes the Hausdorff closure of the resulting uniform
oscillation families and uses strong measure zero on their parameter
sets. This supplies the positive direction throughout
$\kappa<\operatorname{non}(\mathrm{SN})$, without imposing a cardinal-arithmetic
hypothesis.

In recent work on the set-theoretic invariant, [Cieślak (2026), Theorem 1.7](https://arxiv.org/pdf/2609.28669v1#page=2) recalls Pawlikowski’s characterization in the Cantor group and studies related translation classes. The Banach-space threshold here uses compact families of oscillation sets, not only translates.

## AI Usage
OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and
drafted this note. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot proof review checked the tagged oscillation estimate, the compact-family strong-measure-zero argument, the known failure construction, and the cited primary formulations.

## References

- G. Martínez-Cervantes, [Riemann integrability versus weak continuity](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/rbst/prog/martinezcervantes.pdf#page=28), Warwick talk, 9 June 2015, slide 8.
- G. Martínez-Cervantes, [Riemann integrability versus weak continuity](https://doi.org/10.1016/j.jmaa.2016.01.054), *Journal of Mathematical Analysis and Applications* 438 (2016), 840–855; [arXiv:1510.08801](https://arxiv.org/abs/1510.08801) (2015).
- J. Pawlikowski, [A characterization of strong measure zero sets](https://link.springer.com/article/10.1007/BF02761100), *Israel Journal of Mathematics* 93 (1996), 171–183.
- J. Rodríguez, [Open problems in Banach spaces and measure theory](https://doi.org/10.2989/16073606.2017.1315749), *Quaestiones Mathematicae* 40 (2017), 811–832; [arXiv:1607.07787v1](https://arxiv.org/pdf/1607.07787v1#page=9) (2016).
