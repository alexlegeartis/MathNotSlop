# Finite-order count stationarity without the next order (1971)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

## Abstract

For every positive integer $p$, we construct an infinitely divisible point process with $2^p$ homogeneous Poisson marginals that is stationary to order $p$, but not to order $p+1$. This answers Milne's (1971) question for arbitrary, possibly overlapping Borel sets. When multiplicities are allowed, the separation is possible with any fixed positive number of marks. For simple marked processes with $m$ marks, in contrast, order $m$ already implies strict stationarity.

For an $m$-variate point process write $N(A)=(N^{(1)}(A),\ldots,N^{(m)}(A))$, the vector of counts in a Borel set $A\subset\mathbb R$. Milne [7, §1.2, p. 3] uses counts retaining multiplicities, distinguished from the counts of distinct times within each mark (his collapsed counts). Order-$p$ stationarity [7, §1.3, p. 8, Eq. (3.5)] means that the joint law of

$$
(N(A_1+t),\ldots,N(A_p+t))
$$

is independent of $t$ for all Borel sets $A_1,\ldots,A_p$. Strict stationarity means this holds at every order.

> For each positive integer $p$, can a multivariate point process be stationary to order $p$ without being stationary to order $p+1$?
>
> [Milne, §1.3, p. 9 (1971), paraphrased](https://openresearch-repository.anu.edu.au/bitstreams/ab090b57-1f72-4b75-bb3c-fa127384be1a/download#page=19)

The number of marks may vary with $p$.

**Theorem 1**. *For every integer $p\ge1$ there is an infinitely divisible, locally finite $2^p$-variate point process of finite intensity on $\mathbb R$ with homogeneous Poisson marginals and no simultaneous occurrences. On any $p$ Borel sets its joint count law agrees with that of a strictly stationary reference process, but its $(p+1)$-set laws are not translation invariant.*

The number $2^p$ comes from the membership patterns in $p$ sets. We perturb the intensity of a Poisson process on tuples by a determinant whose columns are combinations of these patterns. The membership-cell vectors sum to zero, making the perturbation invisible to every $p$-set experiment. One further test set permits enough patterns that the determinant is nonzero.

*Proof.* Put $k=2^p$, $J_i=[i,i+1)$ for $0\le i\le k$, and $I=[0,k+1)$. For $1\le i\le k$ let

$$
g_i(s)=1_{J_i}(s)-1_{J_0}(s),\qquad \int_{\mathbb R}g_i=0,
  \qquad h(x)=\det[g_i(x_j)]_{i,j=1}^k.
$$

If any coordinate of $x$ is outside $I$ its column vanishes. Thus $h$ is supported on $I^k$. All entries have absolute value at most one, so $|h|\le k!$. Fubini applied to the determinant expansion gives $\int h=0$.

Choose $D=k+2$ and $\varepsilon=1/(2k!)$. Define the densities

$$
b(x)=1_{\{|x_i-x_j|\le D\ \forall i,j\}},\qquad
 b_\varepsilon(x)=b(x)+\varepsilon h(x).
$$

Since $b=1$ on $I^k$, both densities are nonnegative, bounded by $3/2$, and vanish outside the same finite-spread region. Their Lebesgue intensity measures are $\sigma$-finite. If a tuple of nonzero intensity touches a bounded set contained in $[-R,R]$, all its coordinates lie in $[-R-D,R+D]$. Thus the measure of tuples touching any bounded set is finite.

Take Poisson random measures on $\mathbb R^k$ with these intensities, and for each tuple $x$ place a unit point of mark $j$ at $x_j$. Write $N_0$ for the process constructed from $b$, and $N$ for that from $b_\varepsilon$. The Poisson existence, mapping and superposition theorems [5, Theorems 3.6, 5.1 and 3.3] apply. Finiteness of the touching intensities gives local finiteness and, by Campbell's formula, finite intensity of every projected counting measure. Splitting the tuple intensity into $n$ equal parts for any $n\ge1$ gives infinite divisibility. By Campbell's formula and the second factorial moment formula [5, Proposition 2.7 and Corollary 4.10], within-tuple equalities $x_i=x_j$ ($i\ne j$) and between-distinct-tuple equalities $x_i=y_j$ occur with probability zero: the respective equality sets have Lebesgue measure zero in the tuple space and its square. Hence the processes have no simultaneous occurrences.

The reference density is invariant under simultaneous translation of all coordinates. Equivalently, its tuple Poisson law and its coordinate projection are strictly stationary [1, Theorem 5]. Every coordinate projection is a Poisson process. The reference marginal intensity is locally finite, nonzero (the box $J_0^k$ has intensity one) and translation invariant, hence a positive finite multiple of Lebesgue measure. It remains to compare the perturbed marginal rates.

For any finite family of bounded Borel sets $A_1,\ldots,A_q$ and $0<z_{jr}<1$, put

$$
v_j(s)=\prod_{r=1}^q z_{jr}^{1_{A_r}(s)} .
$$

The Poisson generating formula [5, Theorem 3.9] gives the joint probability generating function

$$
G=\exp\left(\int_{\mathbb R^k}
          \left(\prod_j v_j(x_j)-1\right)b_\varepsilon(x)\,dx\right)
$$

of the $kq$ counts for $N$, and the analogous function $G_0$ for $N_0$ with density $b$. These exponents are finite by the touching-intensity estimate. Determinant expansion, Fubini and $\int h=0$ give the identity

$$
\log G-\log G_0
    =\varepsilon\det\left[\int_{\mathbb R}g_i(s)v_j(s)\,ds\right]_{i,j=1}^k .
 \tag{1}
$$

Indeed, in each permutation term of $h\prod_j v_j$, the factors depend on separate coordinates and are bounded and integrable, since the functions $g_i$ have bounded support.

When $q=p$, partition $\mathbb R$ according to its membership vectors

$$
\beta=(1_{A_1}(s),\ldots,1_{A_p}(s))\in\{0,1\}^p.
$$

Write $C_\beta=\{s:\beta(s)=\beta\}$. The $k$ vectors $c_\beta=(\int_{C_\beta}g_i(s)\,ds)_{i=1}^k$ sum to zero. Since $v_j$ is constant on each of these cells, each column of the matrix in (1) is a linear combination of the $c_\beta$. The matrix factors as $CV$, where $C$ has the columns $c_\beta$ and $V$ contains the constant values. The nonzero all-ones vector is in the kernel of $C$, so $\det(CV)=0$.

Therefore $G=G_0$ for every generating variable in the open cube, which identifies the full joint count laws. In particular, stationarity to order $p$ follows from strict stationarity of the reference process. For unbounded Borel sets choose the increasing truncations $A_r\cap[-R,R]$. The finite count vectors tend coordinatewise to the full extended count vectors, so their distributional equality carries over to the limit, including any infinite counts. Orders smaller than $p$ follow by padding the family with empty sets and projecting the joint law. For the marginal assertion, equality at order one makes the probability of zero points in every bounded set the same for the corresponding Poisson marginals; this probability is $e^{-\mu(A)}$, determining the intensity $\mu(A)$. The marginals of $N$ thus have precisely the positive homogeneous rates of the reference.

It remains to show that one more test set detects the perturbation. For $1\le i\le k$, let $\beta_i\in\{0,1\}^{p+1}$ be the binary representation of $i$, with the first bit the least significant. These codes exist because $i\le2^p<2^{p+1}$, are distinct and nonzero. The zero code is reserved for $J_0$. For $1\le r\le p+1$, choose

$$
B_r=\bigcup_{i:(\beta_i)_r=1}J_i .
$$

A point in $J_i$ has membership vector $\beta_i$, and a point in $J_0$ has zero vector. Choose distinct numbers $a_j=2^{-2^{j-1}}$ in $(0,1)$ and set $z_{jr}=a_j^{2^{r-1}}$. Then $v_j$ is equal to $a_j^i$ on $J_i$ and to one on $J_0$. Since all intervals have length one, the matrix in (1) has entries

$$
a_j^i-1,\qquad 1\le i,j\le k.
$$

It is nonsingular. If a row combination vanished, its coefficients $u_i$ would give a polynomial

$$
Q(z)=\sum_{i=1}^k u_i(z^i-1)
$$

of degree at most $k$ with $k+1$ distinct roots $a_1,\ldots,a_k,1$. Hence $Q=0$ and all $u_i=0$. This is the ordinary Vandermonde argument with one additional node, $1$.

For these tests (1) is nonzero. If all the $B_r$ are translated by $t\ge k+1$, the translated sets are disjoint from $I$, so all $v_j=1$ on $I$ and the matrix of integrals in (1) is zero. The reference generating function has not changed. The $N$ generating functions before and after the shift therefore differ, and their count distributions cannot agree. This proves failure at order $p+1$. ◻

**Proposition 2**. *For each $p\ge1$ and every fixed $m\ge1$, there is a locally finite, finite-intensity, infinitely divisible $m$-variate point process (allowing multiplicities) with order-$p$ laws equal to those of a strictly stationary reference, but not stationary to order $p+1$.*

*Proof.* Start with the same two tuple intensities, but put $2^{j-1}$ copies of the point $x_j$ in a single counting measure. Local finiteness, finite intensity and infinite divisibility persist, since each weight is finite and fixed. In the generating formula the test factor for coordinate $j$ is now

$$
v_j(s)=\prod_r z_r^{2^{j-1}1_{A_r}(s)} .
$$

It is still constant on each membership cell. Thus (1) and the same zero-sum column proof establish equality of the full $p$-set laws with those of the strictly stationary reference.

For the $p+1$ sets $B_r$ above let $z_r=2^{-2^{r-1}}$. On $J_i$ the resulting factor is $2^{-2^{j-1}i}=a_j^i$, and on $J_0$ it is one. Hence the very same nonsingular difference-of-powers matrix appears. Translation outside $I$ again makes the determinant vanish. This proves the claimed separation for one mark.

For any $m>1$, append $m-1$ independent homogeneous Poisson counting measures to each single-mark construction, independent of the first component and with the same rates in both constructions. The product law gives equality of the full $p$-set laws and strict stationarity of the reference. If the appended process had order-$(p+1)$ stationarity, its first component would have it, contradicting the preceding witness. Independent products of locally finite, finite-intensity, infinitely divisible laws retain these properties. This proves the assertion for every fixed $m$. ◻

**Proposition 3**. *For a simple process on the marked space $\mathbb R\times\{1,\ldots,m\}$ (that is, simplicity at every marked location, even if different marks occur simultaneously), $m$-set stationarity implies strict stationarity.*

*Proof.* Every Borel set of the marked space has $m$ mark slices, and its void probability is determined by the joint count law of those $m$ Borel sets on $\mathbb R$: the event is that the $j$-th slice contains zero points of mark $j$ for every $j$. Stationarity of this law gives invariance of all such void probabilities. The classical avoidance-functional characterization of simple processes, due to Rényi, Mönch and Kallenberg [4; 8; 12] (see also [5, Theorem 6.11]), gives equality of the full process laws. Thus multiplicities are essential for the arbitrary-order fixed-$m$ statement. ◻

## Related work

Milne [7, §5.6, p. 87] suggests nonsymmetric bivariate intensities satisfying (6.9) but not (6.10) as a possible first-order counterexample; he states that second-order stationarity suffices in his infinitely divisible bivariate Poisson class. In the present construction, $p=1$ gives an antisymmetric perturbation on pairs of coordinates; its integral over $A\times A$ vanishes, but that over $J_1\times J_2$ does not. Milne's later paper [6] treats infinitely divisible bivariate Poisson processes. We make no priority claim for the bivariate case, nor for the first-order scalar case related to the question (attributed to Lawrance and Cox–Westcott) cited by Daley [3].

For tuple projections, Bäuerle and Grübel [1, Theorems 4–5, pp. 394–396] prove that the joint distribution with one separately selectable finite interval for each coordinate identifies the Poisson tuple intensity, and that time-shift stationarity of these distributions is equivalent to diagonal translation invariance of that intensity. The distinction here is that only $p<k$ common sets may be used, each producing counts of all marks. The determinant perturbation is designed to vanish for all such common-set tests, including their arbitrary overlaps, not just for interval counts.

Cox and Lewis [2, pp. 404–405] use interval-based notions. Szász [10] constructed non-Poisson processes matching counts on a fixed number of disjoint half-open intervals; Moran [9] extended that approach to disjoint convex sets in the plane. Neither restricted test family covers arbitrary overlapping Borel sets. Xia [11, Example 1.1, p. 468] gives non-simple processes with diffuse mean measure and identical one-set laws but different two-set laws (see also his later presentation [13, slides 19–22]); the same presentation [13, slides 24–27] addresses how many disjoint-set joint distributions determine compound Poisson and related processes. They are identification rather than consecutive-order translation invariance questions. The arbitrary-order hierarchy for $p\ge2$ follows here from the determinant perturbation, with no separate priority claim for the fixed-mark corollary or the classical avoidance and generating-function methods.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4f28e9c6752f9134021da40b48f25a6b7da8e0e1/results/probability-and-statistics/milne-finite-order-count-stationarity/lean) verifies the theorem and both companions on actual probability laws of Borel counting measures, including infinite divisibility, homogeneous Poisson marginals, extended counts, and the explicit nonsingular witness. It uses four established inputs: the general Poisson random-measure construction, mapping, superposition, Campbell, factorial-moment and Laplace formulas [5, Proposition 2.7, Theorems 3.3, 3.6, 3.9, 5.1, Corollary 4.10]; uniqueness of finite-vector Laplace transforms and monotone exhaustion [5, Proposition 2.10, Proposition B.4]; independent Poisson products [5, Theorem B.2, Corollary 3.7]; and simple-process avoidance uniqueness [5, Theorem 6.11]. The accompanying build proves the Haar projection step, not an additional premise. The determinant, cancellation, Vandermonde and shift witness are checked in Lean. All twelve modules were independently replayed, with 29 standard-only axiom reports.

The general Poisson random-measure [existence](https://github.com/lambdaclass/lean-extremevaluetheory/blob/97188239f14f8c367e4bb7b7af61d78b87c14825/ExtremeValueTheory/ForMathlib/Probability/PoissonRandomMeasure.lean#L913) and [Laplace functional](https://github.com/lambdaclass/lean-extremevaluetheory/blob/97188239f14f8c367e4bb7b7af61d78b87c14825/ExtremeValueTheory/ForMathlib/Probability/PoissonRandomMeasureLaplace.lean#L162) were separately formalized in Federico Carrone's ExtremeValueTheory library. Matteo Cipollina's SpinGlass library also formalizes the general [Poisson process law and Laplace functional](https://github.com/or4nge19/SpinGlass/blob/dc1d3820af6e443c09bd1177ec3e409cf0640d5c/Common/Mathlib/Probability/PointProcess/PoissonSuperposition.lean#L565), and the [second factorial moment formula](https://github.com/or4nge19/SpinGlass/blob/dc1d3820af6e443c09bd1177ec3e409cf0640d5c/Common/Mathlib/Probability/PointProcess/Mecke.lean#L782) for countable superpositions of finite-intensity processes. These components of the first input do not give the finite-order separation theorem and are not imported here.

## AI Usage

OpenAI Dot developed the construction, searched the related literature and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and formal correspondence, independently replaying twelve modules. This is not human peer review.

## Revision history

The proof now uses explicit binary-code and Vandermonde witnesses, with a direct enlarged-window integrability estimate and an explicit verification of the marginal rates. The theorem and fixed-mark scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/14410d99e99aa60267840a23c3f63229b36ba4db/results/probability-and-statistics/milne-finite-order-count-stationarity/note.pdf).

## References

[1] Nicole Bäuerle and Rudolf Grübel. “Multivariate counting processes: copulas and beyond.” *ASTIN Bulletin*, 35(2):379–408, 2005. [doi:10.2143/AST.35.2.2003459](https://doi.org/10.2143/AST.35.2.2003459)

[2] D. R. Cox and P. A. W. Lewis. “Multivariate point processes.” In *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability, Volume III: Probability Theory*, pages 401–448. University of California Press, 1972. [doi:10.1525/9780520375918-024](https://doi.org/10.1525/9780520375918-024)

[3] D. J. Daley. [Some problems in the theory of point processes](https://paperzz.com/doc/7419574/daley--d.j.%3B--1971-some-problems-in-the-theory-of-point-p...). Mimeo Series 772, Institute of Statistics, University of North Carolina at Chapel Hill, 1971.

[4] Olav Kallenberg. “Characterization and convergence of random measures and point processes.” *Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete*, 27(1):9–21, 1973. [doi:10.1007/BF00736004](https://doi.org/10.1007/BF00736004)

[5] Günter Last and Mathew Penrose. *Lectures on the Poisson Process*. Cambridge University Press, 2017. [doi:10.1017/9781316104477](https://doi.org/10.1017/9781316104477)

[6] R. K. Milne. “Infinitely divisible bivariate Poisson processes.” *Advances in Applied Probability*, 6(2):226–227, 1974. [doi:10.2307/1426264](https://doi.org/10.2307/1426264)

[7] Robin Kingsley Milne. *Stochastic Analysis of Multivariate Point Processes*. PhD thesis, Australian National University, 1971. [doi:10.25911/5d723c4caa862](https://doi.org/10.25911/5d723c4caa862)

[8] G. Mönch. “Verallgemeinerung eines Satzes von A. Rényi.” *Studia Scientiarum Mathematicarum Hungarica*, 6:81–90, 1971.

[9] P. A. P. Moran. “Another quasi-Poisson plane point process.” *Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete*, 33:269–272, 1976. [doi:10.1007/BF00534778](https://doi.org/10.1007/BF00534778)

[10] Domokos Szász. “Once more on the Poisson process.” *Studia Scientiarum Mathematicarum Hungarica*, 5:441–444, 1970.

[11] Aihua Xia. “Point processes characterized by their one dimensional distributions.” *Probability Theory and Related Fields*, 128(3):467–474, 2004. [doi:10.1007/s00440-003-0314-y](https://doi.org/10.1007/s00440-003-0314-y)

[12] Aihua Xia. “Acknowledgement of priority concerning Point processes characterized by their one dimensional distributions.” *Probability Theory and Related Fields*, 138(1–2):323, 2007. [doi:10.1007/s00440-006-0017-2](https://doi.org/10.1007/s00440-006-0017-2)

[13] Aihua Xia. [Point processes characterized by their one dimensional distributions](https://people.smp.uq.edu.au/YoniNazarathy/AUSTNZworkshop/2013/slides/Xia.pdf). Australia–New Zealand applied probability workshop presentation, 2013.
