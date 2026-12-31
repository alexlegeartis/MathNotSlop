# A polynomial-time test for approximate monotone interpolation (2014)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 23 December 2026; revised 31 December 2026.

## Abstract

We prove that the minimum vertical perturbation needed for higher-order monotone interpolation of rational data can be approximated in polynomial bit complexity, including when the order is part of the input. The dual characterization of interpolability gives a bounded convex set of spline coefficients with an explicit interior ball and an exact rational separation oracle. This answers the approximate decision question of Cibulka, Matoušek and Paták (2014), without deciding exact interpolability.

For $k\ge2$, a function $f:\mathbb R\to\mathbb R$ is $k$-monotone if its derivative of order $k-2$ exists and is convex; for $k=1$ it is nondecreasing. A finite set $P$ of points is interpolable if its points lie on the graph of such a function. Cibulka, Matoušek and Paták ask, in [Future work, p. 6 of arXiv:1404.4731v1](https://arxiv.org/pdf/1404.4731v1#page=6), for a test despite the difficulty of exact semidefinite feasibility arising in their formulation.

> Given $k$, a point set $P$ and $\varepsilon>0$, is there a polynomial-time YES/NO test in $k$, the input size and $\log(1/\varepsilon)$, such that NO excludes $k$-monotone interpolation and YES permits vertical perturbations of at most $\varepsilon$ to an interpolable set? (Paraphrased.)

Rather than bound the interior radius of their semidefinite feasible region, we work directly with the separating splines furnished by the interpolation characterization of Kopotun and Shadrin (2003), Corollary 6.5.

**Theorem.** Let $k\ge1$, let $x_1<\cdots<x_n$ and $y_1,\ldots,y_n$ be rational, and let $C_X$ denote the cone of height vectors attained by $k$-monotone functions at the abscissae $X=(x_1,\ldots,x_n)$. For every integer $s\ge0$, one can compute a rational approximation to

$$\delta=\inf_{z\in C_X}\|y-z\|_\infty$$

with absolute error at most $2^{-s}$ in time polynomial in the binary input size, $k$ and $s$. In particular the requested YES/NO test exists. Its precision dependence is polynomial in $1+\max(0,\log(1/\varepsilon))$ when the accuracy is specified in dyadic bits.

*Proof.* The empty data set has distance zero. For $k=1$, put $d=\tfrac12\max(\{0\}\cup\{y_i-y_j:i<j\})$. Any nondecreasing height vector within distance $r$ satisfies $y_i-y_j\le2r$ for $i<j$. Conversely $z_j=\max_{i\le j} y_i-d$ is nondecreasing and lies within $d$ of $y_j$ for every $j$; it extends as a nondecreasing step function on $\mathbb R$. Thus $\delta=d$. For $k\ge n$ and $k\ge2$, ordinary polynomial interpolation gives an interpolating polynomial of degree at most $n-1$, whose derivative of order $k-2$ is affine or constant. Here $\delta=0$. These distances are computable by rational arithmetic in polynomial time.

### A normalized dual body

Suppose $2\le k<n$. Set $m=n-k$, $p=k-1$, and define a rational $m$-by-$n$ matrix $D$ by

$$D_{ij}=\frac{x_{i+k}-x_i}{\prod_{i\le l\le i+k,\ l\ne j}(x_j-x_l)}\quad (i\le j\le i+k),\qquad D_{ij}=0\quad\text{otherwise}.$$

Every denominator is nonzero. The first $m$ columns form an upper triangular matrix $M$ with nonzero diagonal. Define the scaled splines

$$B_i(t)=\sum_j D_{ij}(x_j-t)_+^p,\qquad S_a(t)=\sum_i a_i B_i(t),\qquad A=\{a\in\mathbb R^m:S_a(t)\ge0\ \forall t\}.$$

With $v_i=[x_i,\ldots,x_{i+k}]z$ the usual divided differences, $(Dz)_i=(x_{i+k}-x_i)v_i$. The splines $M_i(t)$ in Cibulka–Matoušek–Paták, pp. 7–8, are $k[x_i,\ldots,x_{i+k}](x-t)_+^p$, hence $B_i=(x_{i+k}-x_i)M_i/k$. In particular, $B_i$ is nonnegative, vanishes off $[x_i,x_{i+k}]$, and is a polynomial of degree at most $p$ on each consecutive knot interval.

The exact characterization (their Lemma 2.2, due to Kopotun–Shadrin, Corollary 6.5) says that $z$ is interpolable if and only if $\sum a'_i v_i\ge0$ for every $a'$ such that $\sum a'_i M_i(t)\ge0$ on $[x_1,x_n]$. Substitution $a'_i=a_i(x_{i+k}-x_i)/k$ is invertible and gives

$$C_X=H^*,\qquad H=\{D^\top a:a\in A\},$$

where $H^*=\{z:c\cdot z\ge0\ \forall c\in H\}$. This characterizes actual functions, not a relaxation. The cone $A$ is closed and convex. The map $D^\top$ has continuous left inverse $M^{-\top}$ applied to the first $m$ coordinates, so $H$ is a closed convex cone: if $D^\top a_j\to c$, then $a_j\to M^{-\top}(c_1,\ldots,c_m)\in A$. By the bipolar theorem $C_X^*=H$.

Consequently the distance is the maximum of a rational linear objective over the normalized dual body:

$$\delta=\max_{a\in K}(-a\cdot Dy),\qquad K=\{a:S_a(t)\ge0\ \forall t,\ \|D^\top a\|_1\le1\}.\tag{1}$$

Indeed, every $c\in H$ with $\|c\|_1\le1$ gives $-c\cdot y\le\|y-z\|_\infty$ for all $z\in C_X$. Conversely, for $0<r<\delta$, separate the open $\ell_\infty$-ball of radius $r$ about $y$ from $C_X$ by a nonzero linear functional $c$, oriented to be bounded below on the cone. Since $C_X$ is a cone containing zero, $c\in C_X^*$ and $c\cdot y+r\|c\|_1\le0$. Normalize $\|c\|_1=1$. The bipolar identity supplies $a\in K$ with $c=D^\top a$, giving objective at least $r$. Taking $r\uparrow\delta$ proves equality of suprema; the case $\delta=0$ uses $a=0$. The compactness established next gives the maximum.

To apply separation–optimization in the bit model, both an inner and an outer Euclidean ball with polynomially describable radii are needed. Set

$$U=1+\sum_{i,j}|D_{ij}|,\qquad \rho=1/(4U),\qquad a_0=2\rho(1,\ldots,1),\qquad R=m(1+\max_{i,j}|(M^{-\top})_{ij}|).$$

If $\|a-a_0\|_2\le\rho$, then $\rho\le a_i\le3\rho$; the splines are nonnegative and

$$\|D^\top a\|_1\le3\rho\sum_{i,j}|D_{ij}|<1.$$

Thus the entire closed ball of radius $\rho$ about $a_0$ lies in $K$. For every $a\in K$, the first $m$ coordinates $c$ of $D^\top a$ have $\|c\|_1\le1$ and $a=M^{-\top}c$. It follows that $\|a\|_2\le R$. These bounds prove compactness and provide $K\subseteq\overline B(a_0,2R)$, since $a_0\in K$. Neither radius requires a lower bound on the separation of adjacent nodes in real magnitude.

### Exact separation by rational queries

Given a rational vector $a$, first compute $w=D^\top a$. If $\|w\|_1>1$, let $\sigma_j$ be the sign of $w_j$, taking sign zero to be zero. Then $(D\sigma)\cdot b\le1$ for every $b\in K$ but $(D\sigma)\cdot a=\|w\|_1>1$. This gives a rational separating inequality.

Otherwise, use the polynomial restrictions of $S_a$ to the knot intervals. On $[x_l,x_{l+1}]$ the restriction is

$$S_a(t)=\sum_{r=0}^{p}(-1)^r\binom pr\left(\sum_i\sum_{j\ge l+1} a_iD_{ij}x_j^{p-r}\right)t^r.\tag{2}$$

This identity holds also at the endpoints because $p\ge1$. Clear denominators in this rational univariate polynomial and use exact real-root isolation (Emiris–Mourrain–Tsigaridas, Theorem 5.1) to determine whether it is strictly negative somewhere on the closed interval. In detail, skip the identically zero polynomial, isolate the distinct roots after including the rational endpoint factors, and evaluate rational samples in the intervening open subintervals; evaluate the endpoints themselves as well. If a negative value exists, continuity ensures a rational witness $t$, and root isolation with rational separating intervals supplies such a witness with polynomial binary length. The rational inequality $-\sum_i B_i(t)b_i\le0$ then holds throughout $K$ but fails at $a$. If no interval has a negative value, $S_a$ is nonnegative everywhere, because it vanishes outside $[x_1,x_n]$; hence $a\in K$. The procedure is an exact strong separation oracle, not a test on a fixed sampling grid.

### Binary complexity and the YES/NO margin

Let $L$ be the total binary length of the rational input data, and let $B$ bound the bit lengths of the numerators and denominators of the input rationals; $B\le L$. All the following bounds refer to exact binary rational arithmetic. A difference of two input nodes has numerator and denominator lengths $O(B)$; a product of $k$ such differences has lengths $O(kB)$. Each entry of $D$ therefore has polynomial bit length and is computable by a polynomial number of arithmetic operations. A common denominator for all entries of $M$ has polynomial length (multiply the $m^2$ denominators). After clearing it, the determinant and cofactors have polynomial length by Hadamard's inequality. Rational Gaussian elimination, or fraction-free elimination, computes $M^{-\top}$ in polynomial bit time. Sums of polynomially many rationals of polynomial length have polynomial length by taking a product of their denominators. Thus $U,\rho,a_0,R$ and $Dy$ also have polynomial binary lengths.

For a query of binary length $L_q$, the dot products, norm and sign calculations have polynomial time and length bounds in $L,k,L_q$. In (2), each power has exponent at most $p<k$, each binomial coefficient has at most $p+1$ bits, and each summand is a product of polynomial-length rationals. There are polynomially many terms and coefficients, computed by repeated multiplication and addition; intermediate numerator and denominator lengths are bounded by the corresponding products of denominators and sums of the resulting numerators. Clearing the denominators of the polynomial and adjoining endpoint factors therefore preserves polynomial binary length. The standard univariate root-isolation bound is polynomial jointly in degree and coefficient bit length. Rational interval samples can be taken between the certified disjoint isolating intervals, whose endpoint lengths are also polynomial. Evaluating $B_i(t)$ to give the separating coefficients uses only the same polynomially bounded exact arithmetic. There are $n-1$ intervals. This proves polynomial time and polynomial output length for the actual oracle, uniformly in $k$ as well as in the data and query length.

If $m=1$, the single spline is strictly positive in its support interior, so $K=[0,1/\sum_j|D_{1j}|]$ and the optimum is obtained by comparing its endpoints. This handles dimension one directly. For $m\ge2$, the known separation–optimization theorem for well-bounded convex bodies (Grötschel–Lovász–Schrijver 1981, Theorem 3.1, and 1988) now applies to (1), using the explicitly supplied rational balls and exact strong separation just proved. It approximates the optimal value to $2^{-s}$ in time polynomial in the data and objective lengths, dimension, oracle complexity bounds and $s$ (equivalently one can scale the objective by $1+\|Dy\|_1$ and increase the requested precision by polynomially many bits). The bit lengths of the radii, rather than their magnitudes, enter this theorem. This establishes the distance assertion for all orders.

For the proposed test choose a dyadic tolerance $\eta=2^{-s}\le\varepsilon$, taking the least nonnegative integer $s$ with this property. Compute $q$ with $|q-\delta|\le\eta/4$. Return NO if $q>\eta/2$, and YES otherwise. In the first case $\delta>\eta/4>0$, so no exact interpolant exists; in the second, $\delta\le3\eta/4<\eta$, so by the definition of the infimum some genuine interpolable height vector lies within $\eta\le\varepsilon$ of $y$. This strict margin does not require the algorithm to output a distance minimizer. The number of precision bits is $O(1+\max(0,\log(1/\varepsilon)))$. For an explicitly encoded rational tolerance one also accounts for reading its encoding; dyadic accuracy is the ordinary precision parameter.

Finally, arbitrary enumerations of rational points are handled by sorting the abscissae using exact comparisons. Identical points can be discarded. Conflicting ordinates at one abscissa exclude exact interpolation, so NO is valid in that case under the requested implications. Otherwise the sorted distinct-node answer transfers to all original points. Sorting and grouping use at most quadratically many comparisons and polynomial bit time. This completes the test. □

## Related work

Kopotun and Shadrin's spline duality is the known interpolation criterion, not a new characterization here. Mehrotra and Papp (Theorem 11) also use a bounded coefficient dual and an ellipsoid separation oracle for approximate moment matching. The specific contribution here is the distance formulation, explicit interior and exterior radii and a uniform-in-order exact rational oracle for these spline constraints. Gribling, Polak and Slot (Assumption 4 and Theorem 8) establish related polynomial bounds for moment-SOS optimization under explicit geometric hypotheses, at fixed degree and hierarchy level. We do not require such a bound for the original interpolation semidefinite program. We do not address exact feasibility, Ramsey or certificate-size questions.

## Verification

Eighteen exact Lean modules were independently replayed using Lean 4.33.1 and Mathlib. The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c72bb911e824a34d8ad57083904549b91aec6e95/results/analysis/cibulka-matousek-patak-approximate-interpolation/lean) checks the interpolation-criterion rescaling, nonsingular minor, exact cone duality, distance maximum, both rational ball estimates, and the separation inequalities and polynomial restrictions. It also checks rational expression trees for the preprocessing and oracle computations, the bit bounds for their intermediate values and their composed primitive costs, and the sorting normalization, small-order cases and final error margin. The known spline characterization, ordinary polynomial interpolation, the generic exact univariate root-isolation contract, rational inverse and arithmetic contracts, and the general separation–optimization theorem are explicit typed hypotheses. Thus this is a checked reduction and complexity bound in the classical rational primitive and oracle bit model (grade B), not a formally extracted implementation of the root isolator, Gaussian eliminator, sorter or ellipsoid algorithm. The source question and the distance bound have the stated polynomial dependence; no new complexity assumption about spline feasibility is used.

## AI Usage

OpenAI Dot selected the question and derived the dual separation argument. The revised proof follows the checked rescaling of the known interpolation characterization and makes the bit bounds and tolerance cases explicit.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, mathematical proof and the external premises. An independent reviewer replayed all eighteen Lean modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/cibulka-matousek-patak-approximate-interpolation/note.pdf) obtained the dual description by the spline representation theorem. This revision instead uses the source's exact dual characterization, explicates the bit-model reasoning and edge cases, and records the independent replay. The conclusion is unchanged.

## References

- Cibulka, J., Matoušek, J., and Paták, P. Three-Monotone Interpolation. *Discrete & Computational Geometry* 54(1), 3–21 (2015). [DOI](https://doi.org/10.1007/s00454-015-9695-9); [arXiv:1404.4731v1](https://arxiv.org/abs/1404.4731v1).
- Kopotun, K., and Shadrin, A. On $k$-Monotone Approximation by Free Knot Splines. *SIAM J. Math. Anal.* 34(4), 901–924 (2003). [DOI](https://doi.org/10.1137/S0036141002358514).
- Grötschel, M., Lovász, L., and Schrijver, A. The Ellipsoid Method and Its Consequences in Combinatorial Optimization. *Combinatorica* 1, 169–197 (1981). [DOI](https://doi.org/10.1007/BF02579273).
- Grötschel, M., Lovász, L., and Schrijver, A. *Geometric Algorithms and Combinatorial Optimization*. Springer, Algorithms and Combinatorics 2 (1988). [DOI](https://doi.org/10.1007/978-3-642-97881-4).
- Emiris, I. Z., Mourrain, B., and Tsigaridas, E. P. Real Algebraic Numbers: Complexity Analysis and Experimentation. In *Reliable Implementation of Real Number Algorithms: Theory and Practice*, LNCS 5045, 57–82 (2008). [DOI](https://doi.org/10.1007/978-3-540-85521-7_4).
- Mehrotra, S., and Papp, D. Generating Moment Matching Scenarios Using Optimization Techniques. *SIAM J. Optim.* 23(2), 963–999 (2013). [DOI](https://doi.org/10.1137/110858082).
- Gribling, S., Polak, S., and Slot, L. A Note on the Computational Complexity of the Moment-SOS Hierarchy for Polynomial Optimization. *ISSAC 2023*, 280–288. [DOI](https://doi.org/10.1145/3597066.3597075); [arXiv:2305.14944v1](https://arxiv.org/abs/2305.14944v1).
