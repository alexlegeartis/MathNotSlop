# The sharp number of tests for convex stochastic separation (2016)

Note 1640

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 26 December 2026; revised 1 January 2027

## Abstract

We prove that the two-point inequality suffices in the separation theorem of González, Kotrys and Nikodem (2016) for arbitrary section-measurable processes. In affine dimension $d$, the sharp test size is $d+1$, even for deterministic polynomial data on a compact simplex. The reduction of coefficients is deterministic, so it avoids any uncountable intersection of almost-sure events.

Let $I$ be an interval, $(\Omega,\mathcal A,\mathbb P)$ a probability space, and $X,Y$ real stochastic processes on $I$, meaning that each section $X(t),Y(t)$ is a finite measurable random variable on $\Omega$. A process is convex if the ordinary two-point convexity inequality holds almost surely for each fixed pair of locations and each fixed mixing coefficient. González, Kotrys and Nikodem [2, Theorem 1, p. 367] characterize convex stochastic separation using an inequality for every finite convex combination, denoted (3) there. They ask:

> "It is an open problem whether Theorem 1 remains true if we assume (3) only for $n=2$."
>
> [González, Kotrys and Nikodem, Remark 2, p. 368 (2016)](https://publi.math.unideb.hu/paper/2110/download/10_5486_PMD_2016_7493.pdf#page=4)

The deterministic separation theorem was already known on an interval and in dimension $d$ by Baron, Matkowski and Nikodem [1, Theorems 1 and 1a, pp. 140–141]; their Example 1 shows that two points do not suffice in dimension two. The stochastic essential-infimum construction below follows [2]. What is needed in the stochastic problem is a deterministic reduction of the coefficients, which does not select a representation according to the random outcome. No common exceptional set or joint measurability is required.

**Theorem 1.** Let $D$ be a convex subset of a real affine space of finite dimension $d\geq1$. Suppose $X(t)$ and $Y(t)$ are finite real measurable random variables for every $t\in D$. A convex stochastic process $Z$ satisfying $X(t)\le Z(t)\le Y(t)$ almost surely for every $t\in D$ exists if and only if

$$
X\left(\sum_{i=1}^{n}a_i t_i\right)
 \le \sum_{i=1}^{n}a_iY(t_i)\qquad\text{a.s.}
 \tag{1}
$$

for each deterministic convex combination of at most $d+1$ points of $D$. The number $d+1$ is best possible, even for deterministic polynomial data on a compact $d$-simplex.

*Proof.* Choose an affine origin, so the domain is a convex subset of a real vector space of dimension $d$. For any fixed tuple in (1), aggregate repeated points and discard zero coefficients. We may thus view the coefficients as a finitely supported nonnegative function $f$ on $D$ of sum one. Write $t=\sum_x f(x)x$.

First suppose (1) holds for at most $d+1$ points. We prove it for every finite support by induction on its cardinality. If there are more than $d+1$ positive coefficients, the vectors $(1,x)$ indexed by that support are linearly dependent. There is a nonzero real function $c$ supported there with

$$
\sum_x c(x)=0,\qquad \sum_x c(x)x=0.
$$

It has both positive and negative entries. Put

$$
m=\min_{c(x)>0}\frac{f(x)}{c(x)},\qquad
 p=\min_{c(x)<0}\frac{f(x)}{-c(x)}.
$$

These two positive numbers are the largest steps in the two opposite directions which preserve nonnegativity. The functions $f_0=f-mc$ and $f_1=f+pc$ are nonnegative, still sum to one and have the same barycenter $t$. A minimizing coordinate vanishes in each, so both supports are strictly smaller. Moreover, with $\theta=p/(m+p)$,

$$
f=\theta f_0+(1-\theta)f_1 .
$$

By induction, $X(t)\le\sum_x f_j(x)Y(x)$ almost surely for each $j=0,1$. Intersecting just these two events and taking their convex combination proves (1). All coefficients and representations in this argument are deterministic.

We now construct a separator as in [2, Theorem 1]. To clarify the existence of the essential infimum on the arbitrary probability space, we first give a short measure-theoretic argument. For any nonempty family of measurable functions $F_i:\Omega\to[0,1]$, let $\mathcal A_0$ consist of all measurable $g:\Omega\to[0,1]$ which are almost surely below every almost-sure upper bound of that family. The zero function belongs to $\mathcal A_0$. Let $s=\sup_{g\in\mathcal A_0}\int g\,d\mathbb P$, and choose $g_j\in\mathcal A_0$ with integrals tending to $s$. The pointwise supremum $G=\sup_jg_j$ is measurable and still belongs to $\mathcal A_0$: for any particular upper bound the countable exceptional sets have null union. Since $\int G\ge\int g_j$ for each $j$, its integral equals $s$. Also $\max(G,F_i)\in\mathcal A_0$ for every fixed $i$. Its integral is at most $s$, hence equals that of $G$; the nonnegative difference has integral zero. Thus $G\ge F_i$ almost surely for each $i$. By membership in $\mathcal A_0$, $G$ is the essential supremum.

In particular, suppose $\{A_i\}$ is a nonempty family of finite measurable real functions with a measurable almost-sure lower bound $L$. Choose any one member $U$, put $r=\max(0,U-L)$, and let $G$ denote the essential supremum just constructed for

$$
F_i=\frac{\min(r,\max(0,U-A_i))}{1+r}.
$$

These functions lie in $[0,1]$ everywhere, even where an individual lower-bound inequality fails. We claim $Z_0=U-(1+r)G$ is the essential infimum of the $A_i$. For each $i$, on the event $L\le A_i$, the truncation by $r$ is redundant and $F_i=\max(0,U-A_i)/(1+r)$. Combining this with $F_i\le G$ shows $Z_0\le A_i$ almost surely. Conversely, if $h$ is any finite measurable almost-sure lower bound of every $A_i$, then $\max(0,U-h)/(1+r)$ is an almost-sure upper bound of all $F_i$. Consequently $G\le\max(0,U-h)/(1+r)$ almost surely. Also $h\le U$ almost surely, since $U$ is one of the $A_i$. These two inequalities give $h\le Z_0$. This verifies both defining properties and finiteness of the essential infimum.

For each fixed $t\in D$, define $Z(t)$ as the essential infimum of all finite deterministic averages $\sum_x f(x)Y(x)$ with barycenter $t$, nonnegative coefficients and sum one. All these averages are measurable. They have the common almost-sure lower bound $X(t)$ by the reduction above, and $Y(t)$ belongs to this family by the singleton representation. The construction gives a finite measurable representative, and its two defining properties give $X(t)\le Z(t)\le Y(t)$ almost surely. Choose one such representative for every $t$.

Let $t=au+bv$, where $a,b>0$ and $a+b=1$. For any two of the defining averages $A$ at $u$ and $B$ at $v$, the combination $aA+bB$ is a defining average at $t$. Hence $Z(t)\le aA+bB$ almost surely. Fixing $B$, the measurable function $(Z(t)-bB)/a$ is an almost-sure lower bound of every defining average at $u$. By the maximality of the essential infimum it is at most $Z(u)$ almost surely. Since this holds for every $B$, the measurable function $(Z(t)-aZ(u))/b$ is an almost-sure lower bound of the defining averages at $v$. Again by maximality, it is at most $Z(v)$ almost surely. Thus $Z(au+bv)\le aZ(u)+bZ(v)$ almost surely. If either coefficient is zero, the inequality is an identity. This proves convexity without forming an intersection over an uncountable set of representations.

Conversely, if such a $Z$ exists, consider the set of pairs $(t,h)$ in the product of the vector space of locations and the real vector space of real functions on $\Omega$, with $t\in D$ and $Z(t)\le h$ almost surely. Convexity of $Z$ and two almost-sure upper bounds imply directly that this set is convex. It contains $(t_i,Z(t_i))$ for each $i$, so its convexity gives $Z(\sum_i a_i t_i)\le\sum_i a_iZ(t_i)$ almost surely for any fixed finite combination. The finitely many sandwich inequalities then imply (1).

It remains to show that $d+1$ cannot be reduced. On the compact standard simplex of barycentric coordinates $u_j\ge0$, $\sum_{j=0}^d u_j=1$, take the deterministic polynomials

$$
X(u)=\prod_{j=0}^d u_j,\qquad Y(u)=1-\sum_{j=0}^d u_j^2.
$$

For a mixture of at most $d$ points $u^i$, choose one index of a largest coordinate of each point. Some index $\ell$ is not chosen. Since $\sum_j (u_j^i)^2\le\max_j u^i_j$, we have $Y(u^i)\ge1-\max_j u^i_j\ge u^i_\ell$. By affineness of the coordinates, if $t=\sum_i a_i u^i$, then

$$
\sum_i a_iY(u^i)\ge t_\ell\ge X(t).
$$

The last inequality uses $0\le t_j\le1$. All tests with at most $d$ points pass. But the center of the simplex is the average of all $d+1$ vertices. Every vertex has $Y=0$, while $X$ is positive at the center. This contradicts the necessary inequality (1).

In an arbitrary affine space the argument is independent of the chosen origin: because the coefficients sum to one, the point $o+\sum_i a_i(t_i-o)$ is the same for every origin $o$. This also proves the theorem in affine coordinates. ◻

For $d=1$, the two-point test includes the one-point test by repeating a point. Every interval is convex, so the theorem answers Remark 2 affirmatively.

## Strong convexity

**Corollary 1.** Suppose the affine space carries an inner-product norm on its associated vector space and $C$ is a prescribed nonnegative finite measurable random variable. A strongly convex stochastic separator with modulus $C$ exists precisely when the inequality (1), with the correction $C\sum_i a_i\|t_i-t\|^2$ subtracted from the right-hand side, holds for all deterministic convex combinations of at most $d+1$ points, where $t=\sum_i a_it_i$. This test size is again sharp.

*Proof.* In the source [2, p. 366, Eq. (2)], strong convexity on an interval means that the two-point inequality for $Z$ has $C\,ab\,\|x-y\|^2$ subtracted from the right-hand side, for $a,b\ge0$, $a+b=1$. Choose an origin and set $q(x)=\|x\|^2$. The identity

$$
a q(x)+b q(y)-q(ax+by)=ab\|x-y\|^2
$$

shows that this definition is equivalent to convexity of $Z-Cq$. Similarly, for a mixture with barycenter $t$,

$$
\sum_i a_i q(t_i)-q(t)=\sum_i a_i\|t_i-t\|^2 .
$$

Indeed, expanding the squared distances and using $\sum_i a_i=1$ and $\sum_i a_i t_i=t$ gives the identity. Apply the theorem to $X-Cq,Y-Cq$ and add $Cq$ back to the separator. Thus tests of at most $d+1$ points again suffice, and necessity follows by the same equivalence. In dimension one this is exactly the correction in [2, Theorem 4, Eq. (7), p. 369]. The identities depend only on differences and therefore do not depend on the chosen origin. The simplex example after adding $Cq$ to both functions has the same obstruction by the same equivalence. In particular a constant modulus retains deterministic polynomial data. The deterministic finite-dimensional criterion and quadratic reduction are already in Merentes and Nikodem [4, Lemma 2 and Theorem 3, pp. 49–50]; the stochastic interval reduction is in González, Kotrys and Nikodem [2, Theorem 4]. ◻

## Related work

Padilla, Ramírez and Valera-López [5, Theorem 3.7, pp. 465–466] state a binary sandwich criterion for $m$-convex stochastic processes on compact intervals with a nonnegative upper barrier. The case $m=1$ overlaps the interval problem, but their Definition 2.12 also requires mean-square continuity. With that requirement, the stated criterion fails for the deterministic barriers $X(t)=Y(t)=\mathbf{1}_{\{t=1\}}$ on $[0,1]$: this is a convex nonnegative function, so all binary tests pass, yet a sandwich equal to it almost surely at each $t$ cannot be mean-square continuous at $1$. Even without the continuity requirement, a pointwise reading of the ordinary epigraph infimum in their proof does not justify the almost-sure comparisons for fixed deterministic arguments. For example, take $\Omega=[0,1]$ with Lebesgue probability, $X(t,\omega)=1$ and $Y(t,\omega)=\mathbf{1}_{\{\omega\ne t\}}$. Every fixed two-point test holds almost surely. Yet for $0<t<1$, the pointwise convex envelope of $Y(\cdot,\omega)$ at $t$ is strictly below $1$: combine the zero at $\omega$ with an endpoint on the other side of $t$, or use the zero directly if $t=\omega$. Its essential-infimum counterpart above does satisfy the required sandwich. The present argument handles arbitrary section-measurable processes and all finite affine dimensions.

Kotrys and Nikodem [3, Theorems 2 and 4] characterize Jensen and affine separators using two finite families of points of the same barycenter. Those criteria differ from the bounded-length one-sided tests here.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0c888bd05004e7d79d96c28533ada6c11d4625e8/results/analysis/gonzalez-kotrys-nikodem-binary-stochastic-separation/lean) verifies the full finite-dimensional criterion, the literal two-point interval question, existence of finite measurable essential infima and of the separator, the polynomial sharpness example with its compact simplex, and the squared-distance strong-convexity variant for inner-product norms. It proves the affine-origin independence and the variance identities explicitly; the simplex example uses the Euclidean quadratic form. All nineteen modules were independently replayed and the twenty-two reported conclusions use only standard Lean axioms. No additional unproved mathematical theorem is an input. The formal proof uses the deterministic support-reduction induction in place of the first version's coefficient-polytope argument.

## AI Usage

OpenAI Dot developed the coefficient reduction, the polynomial sharpness example, the revised measure-theoretic proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and formal correspondence. This is not human peer review.

## Revision history

The proof now uses a direct support-reduction induction and constructs the finite essential infimum explicitly. We credit the earlier deterministic result and the restricted assertion of Padilla, Ramírez and Valera-López, explain the mean-square continuity and ordinary-infimum issues, and specify the inner-product norm in the strong-convexity assertion. The original convex separation result and sharpness are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/ea55fb3148207fb749bf73009eb2fac35c558110/results/analysis/gonzalez-kotrys-nikodem-binary-stochastic-separation/note.pdf).

## References

[1] Karol Baron, Janusz Matkowski, and Kazimierz Nikodem. [A sandwich with convexity](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-1/mp05-1-139-144.pdf). *Mathematica Pannonica*, 5(1):139–144, 1994.

[2] Lysis González, Dawid Kotrys, and Kazimierz Nikodem. Separation by convex and strongly convex stochastic processes. *Publicationes Mathematicae Debrecen*, 89(3):365–372, 2016. [doi:10.5486/PMD.2016.7493](https://doi.org/10.5486/PMD.2016.7493)

[3] Dawid Kotrys and Kazimierz Nikodem. Separation by Jensen and affine stochastic processes. *Aequationes Mathematicae*, 92:111–122, 2018. [doi:10.1007/s00010-017-0528-1](https://doi.org/10.1007/s00010-017-0528-1)

[4] Nelson Merentes and Kazimierz Nikodem. Strong convexity and separation theorems. *Aequationes Mathematicae*, 90:47–55, 2016. [doi:10.1007/s00010-015-0360-4](https://doi.org/10.1007/s00010-015-0360-4)

[5] Ángel Padilla, Ronald Ramírez, and Maira Valera-López. A Sandwich Theorem for $m$-Convex Stochastic Processes. *Advances in Pure Mathematics*, 15(7):459–471, 2025. [doi:10.4236/apm.2025.157021](https://doi.org/10.4236/apm.2025.157021)
