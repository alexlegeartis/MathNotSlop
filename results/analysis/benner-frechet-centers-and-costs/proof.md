# The identification question

For a probability law $P$ on a metric space $(S,d)$, let $$V_p(P)=\inf_{y\in S}\int d(y,x)^p\,dP(x),\qquad C_p(P)=\arg\min_{y\in S}\int d(y,x)^p\,dP(x).$$ Benner (Benner 2016, Appendix A.3, p. 113) asks about the identity observation $X$, not all its measurable transformations:

> *Whether the sequence $(\mathbb E_1 X,\operatorname{var}_1 X),(\mathbb E_2 X,\operatorname{var}_2 X),\ldots$ uniquely characterizes the distribution of $X$ seems to be an open problem.*

Here $V_p$ is the minimum itself, not its $p$th root. The following counterexample has unique minimizers, so recording either the full minimizing set or a chosen center gives the same answer.

# A geometric obstruction

Suppose $\{a,b\}\ne\{a',b'\}$ are endpoint pairs of length $2r$ with common midpoint $o$. Let $0<t<1$. The two laws $$t\delta_o+(1-t)(\delta_a+\delta_b)/2,\qquad
 t\delta_o+(1-t)(\delta_{a'}+\delta_{b'})/2$$ have $C_p=\{o\}$ and $V_p=(1-t)r^p$ for every *real* $p\ge1$. Indeed the average of $d(y,a)^p$ and $d(y,b)^p$ is at least $\big((d(y,a)+d(y,b))/2\big)^p\ge r^p$. Equality is attained at $o$ and the atom there adds a strictly positive cost anywhere else. Two perpendicular unit-diameter segments through the origin suffice, even in a bounded Euclidean square.

# What can be recovered on the line?



**Theorem 1**. *For a law on a real interval with a finite $2k$th moment, the even-order center–cost pairs up to $2k$ are equivalent to its ordinary moments through degree $2k$. Hence the complete integer-order data determine every Hamburger moment-determinate law, in particular every compactly supported real law.*





*Proof.* Set $M_0=1$, $M_j=\mathbb EX^j$. At each even order $p$, the minimizing center $c$ of the strictly convex objective satisfies $\mathbb E(X-c)^{p-1}=0$. Its unconstrained minimizer belongs to the interval: it lies strictly between the endpoints of the convex hull of a nonconstant law, and equals the observation for a point mass. In the expanded stationarity identity the coefficient of $M_{p-1}$ is one, with all earlier moments known. Similarly $V_p=\mathbb E(X-c)^p$ determines $M_p$. Conversely the moments through degree $p$ determine the entire objective polynomial, hence its minimum and minimizer. Compactly supported laws are determined by their moments. ◻



Without a determinacy hypothesis the full integer profile can fail even in $\mathbb R$. Let $R>0$ have density $g(r)(1+s\sin(2\pi\log r))$, $|s|<1$, where $g$ is the standard lognormal density. In this classical Stieltjes family (Heyde 1963), the perturbation to the $j$th moment is proportional to $\Im\exp((j+2\pi i)^2/2)=0$ for every integer $j\ge0$. Give $R$ an independent fair sign. The resulting signed laws have different densities but the same costs $\mathbb ER^p$ and unique center zero for every positive integer $p$: for $p>1$ use symmetry and strict convexity, and for $p=1$ use positive mass in every interval about zero. This argument does not assert that every moment-indeterminate law has a nonidentifying full profile.

#### Consequences for the ambient space.

On a real tree, the profile identifies all compactly supported laws exactly when the tree is isometric to a real interval (including a point). Three positive arms of a tripod give two centered pairs by cutting the arms at equal radii. Without a tripod there are at most two directions from any basepoint $o$, and segments from $o$ in the same direction are nested, since a split would create a tripod. Signed distance from $o$ therefore embeds the tree in the line with interval image. Apply Theorem <a href="#thm:mom" data-reference-type="ref" data-reference="thm:mom">1</a>. In a CAT(0) space where every segment extends to a two-sided line, the answer is precisely a line or a point: a point outside a chosen line gives, from a basepoint on it, a second line and two distinct pairs at the distance of that point. In a convex subset of a Hilbert space the answer is affine dimension at most one; a nondegenerate triangle otherwise contains a small relative planar disk. No classification of general nonextendable CAT(0) spaces is asserted.

# How much do finitely many orders determine?



**Theorem 2**. *Among laws on $[-1,1]$ whose profiles coincide for integer orders $1,\ldots,m$, the supremum of their Wasserstein-$1$ distance is $\Theta(1/m)$.*





*Proof.* For $m\ge2$ the moments through $k=2\lfloor m/2\rfloor$ agree by Theorem <a href="#thm:mom" data-reference-type="ref" data-reference="thm:mom">1</a>. Jackson’s polynomial approximation theorem (Jackson 1930) approximates every $1$-Lipschitz function on $[-1,1]$ by a degree-$k$ polynomial to uniform error $O(1/k)$. Integrals of this polynomial agree, so the Kantorovich dual formula gives the upper bound. The case $m=1$ is bounded by the diameter.

For the converse put $h=m+1$. Let $R_+,R_-$ be the laws of $B/h$ for $B\sim\operatorname{Bin}(h,1/2)$ conditioned on even and odd $B$, respectively. Their signed difference has mass $(-1)^j\binom hj/2^{h-1}$ at $j/h$ and annihilates all polynomials of degree less than $h$ by finite differences. For $0\le j<h$ its cumulative mass at $j/h$ is $(-1)^j\binom{h-1}{j}/2^{h-1}$. Integrating the absolute cumulative difference gives $W_1(R_+,R_-)=1/h$.

Give each radius law an independent fair sign. Their distance is still $1/h$: taking absolute values gives one bound, and coupling the signs to agree gives the reverse. Finally mix each law equally with $\delta_0$. The signed difference is halved, hence so is the $W_1$ distance by duality. Both new laws have unique center zero for all orders (the common atom fixes the median), and have matching costs through order $m$. Their separation is $1/(2(m+1))$. ◻



# Related Work

Benner asks the question in discussing descriptive statistics for metric-space data. The lognormal moment counterexample, compact moment determinacy and the polynomial approximation bound are classical. Here the link to those results is the triangular recovery of raw moments from even-order minimizers and costs. The signed grid example shows that adding the odd orders does not improve the order of the finite-data bound.

# AI Usage

OpenAI Dot developed the geometric counterexample, interval recovery and the finite-order construction, and checked the original question and the classical inputs.

# AI Reviewers

An independent OpenAI Dot review checked the source, the geometric hypotheses, the moment recursion, the lognormal construction and both Wasserstein bounds. No human or formal verification is claimed.





Benner, Philipp F. 2016. “Combining Prior Information for the Prediction of Transcription Factor Binding Sites.” PhD thesis, Universität Leipzig.





Heyde, C. C. 1963. “On a Property of the Lognormal Distribution.” *Journal of the Royal Statistical Society, Series B* 25 (2): 392–93. <https://doi.org/10.1111/j.2517-6161.1963.tb00521.x>.





Jackson, Dunham. 1930. *The Theory of Approximation*. Vol. 11. American Mathematical Society Colloquium Publications. American Mathematical Society.




