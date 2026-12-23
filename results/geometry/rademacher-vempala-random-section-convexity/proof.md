# The question

In [Section 5 of *Testing Geometric Convexity*](https://www.math.ucdavis.edu/~lrademac/convex.pdf#page=12), Rademacher and Vempala (Rademacher and Vempala 2004, 479–80) take independent uniform points $X,Y$ in a compact set $S\subset\mathbb R^n$ of positive volume with centroid at the origin. They conjecture that if $S\cap\operatorname{span}\{X,Y\}$ is convex with probability greater than $1-\varepsilon$, then $S$ is $O(n\varepsilon)$-convex. Here the relative distance to convexity is $$D(S)=\inf_{K}\frac{|S\mathbin{\triangle}K|}{|S|},$$ where $K$ ranges over compact convex sets, including the empty set. The same assertion is stated as Vempala’s Problem 2 in the [AIM workshop problem list](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=1) (Goyal, n.d.). It asks about the actual section through the origin determined by the two sampled points, not just the segment joining them.



**Theorem 1**. *For $n\ge5$, $0<\delta\le1$, let $$R_\delta(s)=\frac{1+\sqrt{1+4\delta s^2}}{2},\qquad
 S_\delta=\{(s,z)\in\mathbb R\times\mathbb R^{n-1}: |s|\le1,\ |z|\le R_\delta(s)\}.$$ For independent uniform samples $X,Y$ in $S_\delta$, put $$p_n(\delta)=\Pr(S_\delta\cap\operatorname{span}(X,Y)\ \text{is not convex}).$$ For each fixed $n$, $$D(S_\delta)\asymp_n\delta,\qquad
 p_n(\delta)\asymp_n\delta^{(n-2)/2}.$$ Moreover, for $\delta=1/n$, $$D(S_{1/n})\ge\frac{1}{640e},\qquad
 \log p_n(1/n)=-\tfrac12 n\log n+O(n).$$*



The bodies are compact and origin-symmetric. Taking $\varepsilon=2p_n(\delta)$ for small $\delta$ contradicts the conjecture even with a constant allowed to depend on the fixed dimension $n\ge5$.

# Which planes detect the narrowing?

Write $R=R_\delta$, $e_1=(1,0,\ldots,0)$. The set is the intersection of the slab $|s|\le1$ with the zero sublevel set of $F(s,z)=|z|^2-R(s)^2$. The identity $R^2=R+\delta s^2$ gives $$(R^2)''(s)=2\delta+2\delta(1+4\delta s^2)^{-3/2}\le4\delta .$$ For a plane direction $P$, put $a=|\operatorname{proj}_P e_1|$ and $b^2=1-a^2$. Along a vector $v=(v_s,v_z)$ of $P$, $$D^2F[v,v]\ \ge\ 2|v|^2-(2+4\delta)v_s^2\
 \ge\ 2(b^2-2\delta a^2)|v|^2 .$$ Thus if $b^2\ge2\delta a^2$, the section by any plane parallel to $P$ is convex.

For a central two-plane this condition is necessary. If $b^2<2\delta a^2$, take a unit basis $u,v$ of $P$ with $u=\operatorname{proj}_P e_1/a$. Then $u_s=a,\ v_s=0$, and their transverse projections are orthogonal with norms $b,1$. Choose $0<\eta<2\delta a^2-b^2$. For small $t>0$, the points $\pm t u+\sqrt{1+\eta t^2}\,v$ have $|s|=at<1$ and $$|z|^2=1+(b^2+\eta)t^2
 <1+2\delta a^2t^2+O(t^4)=R(at)^2.$$ Their midpoint has $s=0$ and $|z|^2=1+\eta t^2>R(0)^2$, so it is not in $S_\delta$. The bad plane event is exactly $b^2<\theta=2\delta/(1+2\delta)$.

To bound its probability under the prescribed sampling, $S_\delta$ is star-shaped about the origin (along a ray the inequalities are homogeneous upon using $|z|-\delta s^2/|z|\le1$ when $z\ne0$). It contains the unit ball and lies in the ball of radius $\sqrt5$. Polar integration shows that the direction of a uniform sample has density proportional to the $n$-th power of the radial function. This density with respect to uniform spherical probability thus lies between $5^{-n/2}$ and $5^{n/2}$. The pair law is bounded by the squares of these constants. Two independent uniform spherical directions span a Haar-uniform two-plane. For that plane $b^2$ has the $\operatorname{Beta}((n-2)/2,1)$ law, by representing a uniform spherical vector as a normalized standard Gaussian and summing its last $n-2$ squared coordinates. Consequently $$5^{-n}\theta^{(n-2)/2}\ \le\ p_n(\delta)\
       \le\ 5^n\theta^{(n-2)/2}.$$ For $\delta=1/n$, the upper and lower bounds have logarithm $-\frac12n\log n+O(n)$.

# Distance from every convex set

Let $m=n-1$ and $\kappa_m=|B^m|$. The elementary bounds $$\tfrac12\delta s^2\le R(s)-1\le\delta s^2\qquad (|s|\le1)$$ follow by rationalizing the square root. In particular, $R\ge1+9\delta/32$ on each interval $I_-=[-1,-3/4]$, $I_+=[3/4,1]$, while $R\le1+\delta/16$ on $[-1/4,1/4]$.

Suppose $|S_\delta\triangle K|<\kappa_m m\delta/256$ for a convex set $K$. By Fubini, in each $I_\pm$ there is a slice $K_{s_\pm}$ with absolute volume error less than $\kappa_m m\delta/64$ relative to the slice of $S_\delta$. Since $$(1+9\delta/32)^m-(1+\delta/4)^m\ge m\delta/32,$$ each $K_{s_\pm}$ has volume at least $\kappa_m(1+\delta/4)^m$. Between $s_-$ and $s_+$, Brunn–Minkowski gives the same lower bound on all intermediate slice volumes. Hence on $[-1/4,1/4]$ the difference in slice volumes is at least $3\kappa_m m\delta/16$, by the analogous comparison with $1+\delta/16$. Integration contradicts the assumed total error. Thus the infimum of the absolute error is at least $\kappa_m m\delta/256$. Comparing with the cylinder $[-1,1]\times B^m$ gives a matching $O_n(\delta)$ upper bound for fixed $n$. Finally $|S_{1/n}|\le2\kappa_m(1+1/n)^m\le2e\kappa_m$ and $m/n\ge4/5$, yielding the stated dimension-independent lower bound.

# Other interpretations and prior work

The same Hessian inequality applies to directions of dimension $k\ge2$. For a central $k$-plane it is exact since the above obstruction uses only the projection of $e_1$ and one perpendicular direction. For the span of $k$ independent uniform samples in $S_\delta$, comparison with Haar measure and the law $\operatorname{Beta}((n-k)/2,k/2)$ give bad probability of order $\delta^{(n-k)/2}$ for fixed $n,k$. In particular this version fails whenever $n\ge k+3$.

Blais and Bommireddi (Blais and Bommireddi 2020, 18:3) paraphrase the conjecture using three points spanning a two-dimensional space. If interpreted as their affine plane, the counterexample also works: against three independent points in the ball of radius $\sqrt5$, the joint law of three points uniform on $S_\delta$ is bounded above by $5^{3n/2}$ times the reference law. The reference affine plane has Haar-uniform direction by rotation invariance, and the sufficient Hessian condition applies regardless of its offset. Thus the bad-section probability is at most $5^{3n/2}\theta^{(n-2)/2}$. This likewise refutes the linear comparison, without asserting an exact convexity criterion for offset planes. If interpreted as the linear span of three samples, the preceding $k=3$ result applies in $n\ge6$.

Rademacher and Vempala’s earlier, different negative result concerns a line determined by two sample points. Blais and Bommireddi use two truncated cones joined at their smaller bases and prove a lower bound for tests based on the convex hull of sampled points. Their hourglass is a geometric precedent; their convex-hull test does not test the whole affine or central section. The curved profile here supplies a uniform Hessian bound and an exact central-section criterion. The high-dimensional probability bound concerns independent tests that reject upon witnessing a nonconvex section, not general oracle complexity.

# AI Usage

OpenAI Dot found the disk-slice hourglass family, derived the exact section criterion and sampling probability, and proved the lower bound on distance from all convex sets. It checked the original formulations and drafted this note.

# AI Reviewers

A separate OpenAI review verified the exact source scope, central-plane criterion, actual sampling law, and Brunn–Minkowski error estimates. It also checked the affine-plane extension and located the Blais–Bommireddi precedent.





Blais, Eric, and Abhinav Bommireddi. 2020. “On Testing and Robust Characterizations of Convexity.” In *Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques (APPROX/RANDOM 2020)*, 176:18:1–15. Leibniz International Proceedings in Informatics. Schloss Dagstuhl–Leibniz-Zentrum für Informatik. <https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.18>.





Goyal, Navin. n.d. “Problems from the AIM Workshop on Algorithmic Convex Geometry.” <https://aimath.org/WWN/convexgeometry/convexgeometry.pdf>.





Rademacher, Luis, and Santosh Vempala. 2004. “Testing Geometric Convexity.” In *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2004)*, 3328:469–80. Lecture Notes in Computer Science. Springer. <https://doi.org/10.1007/978-3-540-30538-5_39>.




