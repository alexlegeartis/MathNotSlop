# The question

Strauch (Strauch 2013, sec. 1.23.2, p. 160) asks to solve the moment problem $$X=(\int_0^1g,\ \int_0^1xg,\ \int_0^1x^2g,\ \int_0^1g^2)$$ for distribution functions $g:[0,1]\to[0,1]$. The preceding three-coordinate problem was solved in (Strauch 1994). The question is reposed in (Strauch and Porubský 2018, 2–24). As usual distribution functions are identified almost everywhere, with endpoint conventions not affecting these integrals. Write $m_j=1-jX_j$ for $j=1,2,3$; integration by parts identifies $m_j$ with the $j$th moment of the corresponding probability measure on $[0,1]$. Let $m_0=1$, and put $$A=\begin{pmatrix}m_1&m_2\\m_2&m_3\end{pmatrix},\qquad
 B=\begin{pmatrix}1-m_1&m_1-m_2\\m_1-m_2&m_2-m_3\end{pmatrix}.$$



**Theorem 1**. *The first three coordinates are feasible if and only if $A,B\succeq0$. If either is singular, their distribution function is unique. If both are positive definite, the fourth coordinate ranges over a closed interval with unique lower extremizer, every upper extremizer supported on at most four atoms, and infinitely many solutions at every strictly intermediate value.*



Necessity of the matrix test follows by integrating $x$ and $1-x$ times squares of linear polynomials. For sufficiency set $H=A+B$. If $H$ is positive definite, $T=H^{-1}A$ is self-adjoint in the $H$ inner product and $0\le T\le I$. For standard coordinate vectors $e_0,e_1$, $Te_0=e_1$. The spectral probability measure of $e_0$ for $T$ has moments $m_1=\langle e_0,Te_0\rangle_H$, $m_2=\langle e_1,e_1\rangle_H$ and $m_3=\langle e_1,Te_1\rangle_H$. If $H$ is singular, its determinant forces $m_2=m_1^2$. A kernel vector $(-m_1,1)$ is in the kernel of $A$ as well, forcing $m_3=m_1^3$; the point mass at $m_1$ gives the moments. Singularity of either $A$ or $B$ forces support on the zeros of a nonzero polynomial $x\ell(x)^2$ or $(1-x)\ell(x)^2$. There are at most two such points, with masses determined by the first moment. The positive definite case is precisely the interior of the ordinary three-moment body.

# Lower and upper extremizers

The fiber of the first three moments is a convex compact subset of $L^2[0,1]$. Indeed the corresponding measures form a weakly compact set, and weak convergence on the interval implies almost-everywhere convergence of the distribution functions and hence $L^2$ convergence. The continuous functional $J(g)=\int_0^1g^2$ has an attained maximum and minimum, with unique minimum by strict convexity.

At an interior moment point the minimum value of $J$ as a function of the first three linear moments is finite and convex, so it admits a subgradient. Therefore its unique optimizer is the $L^2$ projection of some quadratic $q(x)=a+bx+cx^2$ onto the nondecreasing functions with values in $[0,1]$. This follows by subtracting the corresponding linear functional from $J$ and completing the square. We give the projection explicitly.

First project onto unbounded nondecreasing functions. If $q$ is increasing, its projection $Q$ is $q$; if decreasing, it is the constant mean. For a U-shaped quadratic, $c>0$, $b<0<b+2c$, let $t=-3b/(4c)$. If $t<1$, replace $q$ on $[0,t]$ by the constant $q(t)$ and leave it unchanged elsewhere; if $t\ge1$, use its constant mean. A hump-shaped quadratic is handled by reflecting $q$ to $-q(1-x)$ and reversing the transformation. The justification is the projection inequality: the primitive of $q-Q$ starts and ends at zero and is nonnegative on every flat block, and $Q$ is constant there. In the U-shaped case for a prefix block, $$\int_0^x(q(u)-q(t))\,du=cx(x-t)^2/3
 \quad(0\le x\le t).$$ In the constant-mean case it is $x(1-x)[-b/2-c(x+1)/3]\ge0$ by $t\ge1$. For decreasing $q$, positivity follows from comparing prefix and full means. Integrating by parts against a nondecreasing test function yields $\langle q-Q,g-Q\rangle\le0$. Clipping $Q$ to $[0,1]$ preserves this inequality against every bounded monotone $g$ (the clipped function is constant on each residual block); the additional term $\langle Q-\operatorname{clip}Q,g-\operatorname{clip}Q\rangle$ is nonpositive pointwise. Thus the lower optimizer is the clipped $Q$. It has one quadratic interval and at most two constant pieces.

A maximizer of a strictly convex functional on a convex set must be an extreme point. If the corresponding measure had at least five distinct support points, choose five disjoint Borel sets of positive measure. There is a nonzero linear combination of their restricted measures whose first four moments, including total mass, vanish (four linear equations on five coefficients). A sufficiently small positive or negative multiple preserves positivity and moments, contradicting extremality. Hence every maximizer has at most four atoms. The corresponding $g$ is piecewise constant with at most five pieces.

# Exact finite tests



**Theorem 2**. *Feasibility of the four coordinates is equivalent to feasibility of the following polynomial system with seven pieces: choose $0=t_0\le\cdots\le t_7=1$ and quadratics $q_i=a_i+b_i x+c_i x^2$ on $[t_{i-1},t_i]$. Require each endpoint value in $[0,1]$, each endpoint derivative nonnegative, and no downward jump at the knots. Require the four moment integrals of the resulting function to equal the prescribed coordinates. Nonuniqueness is equivalent to the existence of two such witnesses, now with eleven pieces each, whose squared $L^2$ distance is positive.*



The seven-piece feasibility assertion follows by interpolating between the minimum and maximum on the fiber. Their union of internal knots has at most six elements; the line segment stays on the fiber and continuously covers every value between the extremal norms. All four integrals are polynomials in the coefficients and knots: expand and integrate each polynomial over its interval. The endpoint and derivative conditions imply exactly the required monotonicity and value constraints on each piece. Repeated knots allow fewer pieces by repeating an adjacent polynomial.

On a boundary first-three-moment fiber, the function is unique, and on the lower endpoint of an interior fiber strict convexity gives uniqueness. At the upper endpoint every solution is an at-most-four-atom measure, so any two such solutions already supply the bounded-complexity witnesses.

For strict intermediate values, the fiber is not contained in a line. To see this, choose a small simplex in the inner moment body containing $m$ strictly. Represent its vertices by finite atomic measures and approximate these by smooth densities in the interval. The perturbed simplex still encloses $m$, so a convex combination realizes $m$ exactly. Applying this first to $(m-\epsilon m_{\mathrm{unif}})/(1-\epsilon)$ and adding a small uniform component gives a density bounded away from zero. Its CDF permits arbitrarily many small smooth compactly supported perturbations satisfying the three homogeneous moment conditions. Hence the fiber is not a line.

Let $g_-,g_+$ be the minimum and some maximum. A continuous linear functional constant on their line but larger at an off-line point attains a maximum on a face disjoint from that line. Maximize $J$ on this compact face; the maximizer is an extreme point of the full fiber, hence gives an at-most-four-atom function $h$ off the line. For small $\epsilon>0$, $(1-\epsilon)g_++\epsilon h$ has squared norm larger than the given strictly intermediate value. Interpolating from $g_-$ to this new endpoint gives a witness for the value, distinct from the one on $[g_-,g_+]$. Varying $\epsilon$ gives a continuum of distinct witnesses: the segments have different directions and intersect only at $g_-$. Each uses at most $2+4+4$ internal knots, or eleven pieces. This proves both Theorems.

To express squared distance in the polynomial uniqueness test, split the two witnesses at their common ordered refinement; finitely many knot-order cases cover all possibilities. Thus for algebraic inputs standard real-closed-field decision procedures determine existence, recover a witness, and determine uniqueness. For the upper endpoint, all solutions are represented by at most four ordered atoms of strictly positive masses; one can decide finite cardinality versus positive-dimensional continuum by the same semialgebraic methods. On the interior of the ordinary moment body both extremal values are continuous: compactness gives subsequential bounds, and any point in one fiber is approximated by points of nearby fibers by convex mixing with an interior simplex. More explicitly, for nearby $m_n$ mix the given function with a function of moment $m+(m_n-m)/\sqrt{\|m_n-m\|}$ with weight $\sqrt{\|m_n-m\|}$. This moment remains in the body for all large $n$. The boundary of the four-moment body is therefore exactly the two extremal graphs over the interior plus the first-three-moment boundary. The finite polynomial characterization supplies a complete exact decision, not a table of elementary boundary expressions or a numerical approximation.

# AI Usage

An OpenAI Dot research agent derived the moment reduction, isotonic extremizer and finite polynomial criterion; OpenAI Dot prepared the manuscript.

# AI Reviewers

A separate OpenAI Dot mathematical review checked the primary question, PSD characterization, projection, extreme-support bound and uniqueness witnesses. No human peer review or formal verification is claimed.





Strauch, Oto. 1994. “A New Moment Problem of Distribution Functions in the Unit Interval.” *Mathematica Slovaca* 44 (2): 171–211.





———. 2013. “Unsolved Problems.” *Tatra Mountains Mathematical Publications* 56: 109–229. <https://doi.org/10.2478/tmmp-2013-0029>.





Strauch, Oto, and Štefan Porubský. 2018. “Distribution of Sequences: A Sampler.” <https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf>.




