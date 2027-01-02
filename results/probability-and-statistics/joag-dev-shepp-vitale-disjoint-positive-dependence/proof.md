Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1181

# Disjoint positive linear dependence does not imply positive linear dependence (1984)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 24 December 2026; revised 2 January 2027.

## Abstract

We construct a four-dimensional Bernoulli vector for which increasing functions of disjoint coordinate blocks have nonnegative covariance, yet upper-threshold indicators of two overlapping nonnegative linear combinations have negative covariance. This refutes the implication from disjoint positive linear dependence to positive linear dependence asked by Joag-Dev, Shepp and Vitale (1984). Weininger (2003) previously disproved the related implication for association; the exact overlap of his witness with the linear-form condition is unresolved here.

Joag-Dev, Shepp and Vitale [1] ask in Section 3, p. 125, of their [1984 paper](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Fkg-inequality.pdf#page=6) whether disjoint positive linear dependence implies positive linear dependence. Two random variables $U,V$ are positively quadrant dependent (PQD) if, for all real $s,t$,
$$
 \Pr(U>s,V>t)\ge\Pr(U>s)\Pr(V>t).
$$
This is equivalent to their lower distribution-function definition (p. 124, equation (3.2)), since the covariance of two event indicators equals that of their complements. Strict upper thresholds are thus appropriate also for distributions with atoms.

Disjoint positive linear dependence (DPLD) requires PQD of any two linear combinations of coordinates with nonnegative coefficients and disjoint supports. This is equivalent to the source's complementary-block definition: supports can be extended to complementary blocks by adding unused coordinates with coefficient zero, and constant forms cause no difficulty. Positive linear dependence (PLD) removes the disjointness restriction. The example below disproves the unrestricted implication. The source credits the two-variable case to Shaked (p. 124) and highlights three variables; our example has four variables and makes no minimum-dimension claim. We do not address the distinct lattice-order question on the same page.

**Theorem.** There exists a Bernoulli vector $X\in\{0,1\}^4$ satisfying DPLD but not PLD. In fact, every pair of coordinatewise nondecreasing real functions on disjoint coordinate blocks has nonnegative covariance, whereas two explicit nonnegative linear forms violate PQD.

**Proof.**

### The probability law

Let $X=(X_1,X_2,X_3,X_4)$ take values in $\{0,1\}^4$, with masses $w(x)/11$, where the sixteen numerators in lexicographic order from $0000$ to $1111$ are
$$
 (2,0,1,0,\;0,1,0,1,\;0,1,1,0,\;1,0,0,3).
$$
The sum of these nonnegative numerators is eleven, so this is a probability law.

We show that every pair $f,g$ of coordinatewise nondecreasing real functions depending on disjoint coordinate blocks has nonnegative covariance. This is stronger than DPLD: apply it to the indicators of strict upper-threshold events of the two nonnegative linear combinations. The indicators depend on disjoint coordinate sets, and nonnegative coefficients ensure monotonicity.

### Singleton blocks

Write $u$ for the other three coordinates in their natural order. For each $i$, the total weights of $X_i=0$ and $X_i=1$ are 5 and 6, respectively. Their conditional laws on $u$ thus have a common denominator 30. The following table specifies a coupling of those laws in units of $1/30$, listing the nonzero entries $u\to v:c$:
$$
\begin{array}{c|l}
 i & \text{coupling}\\ \hline
 1 & 000\to001:5,\ 000\to010:2,\ 000\to100:5,\ 010\to010:3\\
   & 010\to111:3,\ 101\to111:6,\ 111\to111:6\\
 2 & 000\to001:5,\ 000\to011:2,\ 000\to100:5,\ 010\to011:3\\
   & 010\to111:3,\ 101\to111:6,\ 110\to111:6\\
 3 & 000\to000:5,\ 000\to011:2,\ 000\to100:5,\ 011\to011:3\\
   & 011\to111:3,\ 101\to111:6,\ 110\to111:6\\
 4 & 000\to010:5,\ 000\to011:2,\ 000\to100:5,\ 001\to011:3\\
   & 001\to111:3,\ 101\to111:6,\ 110\to111:6
\end{array}
$$
To check the marginals, in row $i$ sum entries with fixed $u$. This gives $6w(x)$ for $x$ formed by inserting 0 at coordinate $i$. Similarly a fixed $v$ has sum $5w(y)$ with 1 inserted. Every listed pair satisfies $u\le v$ coordinatewise. Inserting the distinguished bit gives a coupling with the same coordinatewise order on the full four-bit outcomes.

Consequently any nondecreasing real function $g$ on the full four-bit space, even if it depends on $X_i$, satisfies
$$
 \mathbb E[g\mid X_i=0]\le\mathbb E[g\mid X_i=1].
$$
Indeed, each ordered pair in the coupling satisfies $g(x)\le g(y)$, and summation with the nonnegative coupling weights gives the displayed inequality. It follows that
$$
 \operatorname{Cov}(X_i,g)=\frac{5\cdot6}{11^2}
       \big(\mathbb E[g\mid X_i=1]-\mathbb E[g\mid X_i=0]\big)\ge0.
$$
Every increasing function of $X_i$ alone is a constant plus a nonnegative multiple of $X_i$, so this checks all singleton-versus-complement cases. Constants contribute zero covariance.

### Two-coordinate blocks

For a coordinate pair $\{i,j\}$, let $A_{ij}=X_iX_j$ (AND) and $O_{ij}=\max(X_i,X_j)$ (OR). Every increasing real function $f$ of those two bits has values
$$
 a=f(0,0),\quad b=f(1,0),\quad c=f(0,1),\quad d=f(1,1)
$$
satisfying $a\le b\le d$ and $a\le c\le d$. If $b\le c$,
$$
 f=a+(b-a)O_{ij}+(c-b)X_j+(d-c)A_{ij}.
$$
If $c\le b$, exchange the roles of $b,c$ and $i,j$. All three varying coefficients in either decomposition are nonnegative. Thus the singleton inequalities already proved reduce the $2+2$ problem to covariances of AND and OR on opposite pairs.

For any two events $H,K$, let $m(H)=\sum_{x\in H}w(x)$. The covariance of their indicators, multiplied by $121$, is $11m(H\cap K)-m(H)m(K)$. The sixteen weights give the following three matrices, with AND and OR in that order for both rows and columns:
$$
\begin{array}{c|c}
 12\mid34&\begin{pmatrix}17&1\\12&13\end{pmatrix}\$$2pt]
 13\mid24&\begin{pmatrix}13&5\\4&10\end{pmatrix}\$$2pt]
 14\mid23&\begin{pmatrix}17&1\\12&13\end{pmatrix}
\end{array}
$$
All entries are nonnegative. The single-bit terms introduced by either decomposition have nonnegative covariance with every increasing function by the preceding argument. Bilinearity of covariance and the nonnegative coefficients therefore imply the required inequality for two arbitrary increasing functions of complementary pairs.

Every nontrivial complementary partition of four coordinates has sizes $1+3$, $3+1$, or $2+2$; either block may be enlarged to cover any unused coordinates. The empty/full cases are constant. This proves the claimed disjoint covariance property and hence DPLD for all nonnegative real coefficient vectors and all real thresholds.

### Overlapping threshold events

Now consider the nonnegative linear combinations defining the events
$$
 E=\{2X_3+X_2+X_4>1\},\qquad
 F=\{2X_1+X_2+X_4>2\}.
$$
Because the coordinates are bits, these are exactly the events with weak thresholds 2 and 3, respectively. The two linear forms overlap in coordinates 2 and 4.

Direct summation of the weights gives $m(E)=7,\ m(F)=5,\ m(E\cap F)=3$. Therefore
$$
 \Pr(E\cap F)-\Pr(E)\Pr(F)
   =\frac{3}{11}-\frac{7}{11}\frac{5}{11}
   =-\frac{2}{121}<0.
$$
This violates PQD of the two nonnegative linear combinations, so PLD fails for the same law. □

## Related work and scope

Weininger [2] answered Pemantle’s separate question in 2003 by showing that positive correlation of increasing events on disjoint supports need not imply positive correlation of all increasing events. This is a prior result on association, not by itself a negative answer to the more specific implication for linear forms: arbitrary increasing events need not be thresholds of nonnegative linear forms. The full Weininger witness was unavailable to us, so we cannot determine whether it also violates PLD. We give the explicit four-bit construction and the two linear thresholds above without a firstness claim, without claiming the earlier association result as new, and without claiming any minimum dimension.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/666e9873d5b622759058f437d1530d3358c3b751/results/probability-and-statistics/joag-dev-shepp-vitale-disjoint-positive-dependence/lean) verifies an actual probability measure on the sixteen-point space of four Boolean coordinates, with real-valued measurable Bernoulli variables. It checks all coupling marginals and ordered pairs, the three covariance matrices and overlapping-event weights, and derives the disjoint-block covariance inequality for arbitrary real-valued increasing functions. It proves DPLD and failure of PLD with nonnegative real coefficients and real thresholds, in both strict upper-tail and lower-CDF formulations, including the complementary-block definition. No external mathematical theorem parameters remain (grade A). All nine accepted modules were independently replayed; the 32 audited declarations use standard Lean axioms. The exact table checks and two-bit decomposition replace the earlier exhaustive event enumeration, which the formalization does not use.

## AI Usage

OpenAI Dot developed the four-bit probability law and proof, revised the finite covariance argument using monotone couplings and the two-bit decomposition, checked the literature, and formalized the stated results.

## AI Reviewers

A separate OpenAI Dot review reconstructed the proof, checked the exact original question and available earlier association result, independently verified the coupling and covariance arithmetic, and replayed all nine accepted modules. This is AI review.

## Revision history

The revised proof preserves the law and overlapping-threshold witness, but replaces the earlier general layer-cake and finite enumeration with explicit coupling marginals and a two-bit decomposition. It clarifies strict upper versus lower-CDF thresholds, complementary blocks and the unresolved overlap with the earlier Weininger witness.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/joag-dev-shepp-vitale-disjoint-positive-dependence/note.pdf) remains available.

## References

[1] Kumar Joag-Dev, L. A. Shepp, and Richard A. Vitale. Remarks and Open Problems in the Area of the FKG Inequality. In *Inequalities in Statistics and Probability*, IMS Lecture Notes–Monograph Series, vol. 5, pp. 121–126. Institute of Mathematical Statistics, 1984.
[doi:10.1214/lnms/1215465638](https://doi.org/10.1214/lnms/1215465638)

[2] Nicholas Weininger. Positive correlation for increasing events with disjoint dependencies does not imply positive correlation for all increasing events. *Electronic Communications in Probability*, 8:99–101, 2003.
[doi:10.1214/ECP.v8-1078](https://doi.org/10.1214/ECP.v8-1078)
