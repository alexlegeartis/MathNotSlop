# The vertical perturbation problem

A function $f:\mathbb R\to\mathbb R$ is $k$-monotone if $f^{(k-2)}$ exists and is convex ($k\ge2$). Fix $x_1<\cdots<x_n$ and let $C_X$ be the convex cone of all possible height vectors of these functions. In 2014 Cibulka, Matoušek and Paták (Cibulka, Matoušek, and Paták 2015, Future work, p. 6 of the preprint) asked for a polynomial-time YES/NO test: NO must imply noninterpolability; YES must permit vertical displacements of at most $\varepsilon$ to interpolable data. In particular, they required that the running time be:

> polynomial in $k$, the input size of $P$, and $\log \frac1\varepsilon$. *Cibulka, Matoušek and Paták, [Future work](https://arxiv.org/pdf/1404.4731#page=6), p. 6 (2014).*



**Theorem 1**. *For rational input $x_1<\cdots<x_n$, $y\in\mathbb Q^n$, and accuracy $2^{-s}$ with $s\ge1$, one can compute a rational approximation to $\delta=\inf_{z\in C_X}\|y-z\|_\infty$ with absolute error at most $2^{-s}$, in time polynomial in the binary size of the data, $k$ and $s$.*



# The dual body

Put $p=k-1$. If $k\ge n$, ordinary polynomial interpolation gives $\delta=0$. Otherwise put $m=n-k$ and define the rational $m$-by-$n$ matrix $D$ by $$D_{ij}=\frac{x_{i+k}-x_i}{\prod_{i\le l\le i+k,\,l\ne j}(x_j-x_l)}
 \quad(i\le j\le i+k),\qquad D_{ij}=0\quad\text{otherwise}.$$ These scaled divided differences annihilate all sampled polynomials of degree $<k$. The first $m$ columns form an invertible triangular matrix $M$, so the rows of $D$ span the entire annihilator of that polynomial subspace. The normalized B-splines are $B_i(t)=\sum_jD_{ij}(x_j-t)_+^p$. In particular they are nonnegative, vanish outside $[x_i,x_{i+k}]$, and are polynomials of degree at most $p$ on each knot interval.

Use the positive-dual convention $C_X^*=\{c:c\cdot z\ge0\text{ for every }z\in C_X\}$. Then $$C_X^*=\{D^\top a:S_a(t)=\textstyle\sum_i a_i B_i(t)\ge0\text{ for all }t\}.$$ Indeed, both signs of every polynomial of degree $<k$ and every positive truncated power $(x-t)_+^p$ are permitted tests, proving necessity. Conversely $f^{(k)}$ is a nonnegative measure on the interior of a compact interval containing the nodes. Restricted to a slightly smaller interval still containing all nodes, $f$ is a polynomial of degree $<k$ plus the integral of $(x-t)_+^p/p!$ against that measure restricted to the compact interval. This follows by taking $k$ distributional derivatives, or by integrating the convex $(k-2)$nd derivative twice and then integrating back. Thus every such $D^\top a$ is nonnegative on $C_X$.

Distance to a cone equals distance to its closure. By separation of an open $\ell_\infty$ ball about $y$ from this closed cone, or standard norm duality, $$\delta=\max_{a\in K}-(Dy)\cdot a,\qquad
 K=\{a\in\mathbb R^m:S_a\ge0,\ \|D^\top a\|_1\le1\}.$$ The goal is now a linear optimization in $m$ variables, without any matrix-lifting constraints.

# The bit bounds and the separation oracle

Let $U=1+\sum_{ij}|D_{ij}|$, $\rho=1/(4U)$, and let $a_0$ have every coordinate equal to $2\rho$. For any $a\in B_2(a_0,\rho)$ all coordinates lie in $[\rho,3\rho]$. Thus $S_a\ge0$ and $\|D^\top a\|_1\le3\rho U<1$. Conversely, the first $m$ coordinates of $D^\top a$ are $M^\top a$; hence for $a\in K$, $$\|a\|_\infty\le \max_{ij}|(M^{-\top})_{ij}|,\qquad
 K\subset B_2(0,R),\quad R=m\big(1+\max_{ij}|(M^{-\top})_{ij}|\big).$$ The displayed data, including the center and both radii, have polynomial binary length and are computable in polynomial time: each divided-difference entry uses $O(k)$ differences and products, and rational Gaussian elimination has polynomial bit complexity (clear denominators and bound minors by Hadamard’s inequality).

A rational query $a$ to the separation oracle first faces the $\ell_1$ test. If it fails, $\sigma=\operatorname{sign}(D^\top a)$ furnishes the strict separating inequality $\sigma^\top D^\top b\le1$ valid for all $b\in K$. Otherwise expand $S_a$ on each knot interval using the explicit formula above. This takes polynomially many bit operations: the degree is $<k\le n$, and each coefficient is a sum of polynomially many products of rationals of polynomial binary length in the data and query. Decide whether this univariate polynomial is negative anywhere in the interval. If so, return a rational point $t$ of strict negativity and the exact separating inequality $\sum_i b_iB_i(t)\ge0$. If no interval fails, the query belongs to $K$.

For clarity, the rational witness does not require resolving an arbitrarily small sign numerically. Clear denominators and isolate the distinct real roots of the polynomial together with the two rational endpoints (include their linear factors and take the square-free part). Sample the open complementary intervals between successive roots with rational points. Identically zero pieces can be skipped. Continuity means that strict negativity is detected on an open interval. Deterministic univariate real-root isolation yields the ordered disjoint isolating intervals and separating rational samples in bit complexity polynomial in the degree and coefficient length (Emiris, Mourrain, and Tsigaridas 2008). Values of the $B_i$ at such a sample have polynomial binary length as well.

The separation–optimization equivalence for well-bounded convex bodies (Grötschel, Lovász, and Schrijver 1981) now computes the optimal value within $2^{-s}$. Its hypotheses hold by the two ball bounds and exact polynomial-time oracle just given. For formulations returning a point within distance $\xi$ of $K$ and objective error $\xi$, it suffices to take $\xi\le2^{-s}/(1+\|Dy\|_1)$. A one-dimensional body can instead be optimized by bisection. The elementary order-one case, under the convention of nondecreasing data, has distance $\frac12\max_{i\le j}(y_i-y_j)$. This proves the theorem.

For the requested YES/NO test one may first discard identical duplicates and return NO if a repeated abscissa carries two distinct heights: exact interpolation is then impossible. Otherwise approximate $\delta$ to absolute error $<\varepsilon/4$. Return NO if the computed value exceeds $\varepsilon/2$; then $\delta>0$. Otherwise $\delta<3\varepsilon/4$, so there are actual interpolable heights within $\varepsilon$, even without assuming that $C_X$ is closed. The finiteness of the tolerance, not an exact decision on its boundary, is essential.

# Related Work and limits

Kopotun and Shadrin (Kopotun and Shadrin 2003) characterized higher-order monotone interpolation using positivity in a spline space. Cibulka, Matoušek and Paták (Cibulka, Matoušek, and Paták 2015) gave three-monotone examples whose natural semidefinite noninterpolability certificate has doubly exponentially large entries. The bit bound above concerns vertical distance, not the size of that certificate or the exact membership problem. The ellipsoid algorithm and polynomial-time univariate sign tests are classical. The useful choice here is the normalized body in the B-spline coefficient space: its interior ball survives positivity without requiring a positive definite lift.

# AI Usage

OpenAI Dot derived the normalized dual body, its inner and outer radii and the separating oracle, and wrote the proof. No implementation, timing or formal verification is claimed.

# AI Reviewers

A separate OpenAI Dot instance checked the original vertical displacement requirement, the dual identity and radius estimates, rational separating certificates, polynomial bit complexity, and the decision margin without a closedness assumption.





Cibulka, Josef, Jiří Matoušek, and Pavel Paták. 2015. “Three-Monotone Interpolation.” *Discrete & Computational Geometry* 54: 3–21. <https://doi.org/10.1007/s00454-015-9695-9>.





Emiris, Ioannis Z., Bernard Mourrain, and Elias P. Tsigaridas. 2008. “Real Algebraic Numbers: Complexity Analysis and Experimentation.” In *Reliable Implementation of Real Number Algorithms: Theory and Practice*, 5045:57–82. Lecture Notes in Computer Science. Springer.





Grötschel, Martin, László Lovász, and Alexander Schrijver. 1981. “The Ellipsoid Method and Its Consequences in Combinatorial Optimization.” *Combinatorica* 1: 169–97. <https://doi.org/10.1007/BF02579273>.





Kopotun, Kirill, and Alexei Shadrin. 2003. “On $k$-Monotone Approximation by Free Knot Splines.” *SIAM Journal on Mathematical Analysis* 34 (4): 901–24.




