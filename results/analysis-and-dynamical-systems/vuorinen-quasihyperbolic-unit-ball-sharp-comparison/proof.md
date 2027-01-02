# Sharp quasihyperbolic distance bounds in the unit ball (2010)

Note 2467. First published 30 December 2026; revised 2 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that, for the quasihyperbolic metric on the Euclidean unit ball in every dimension at least two, the exact range of distances at fixed positive ratio $t=|x-y|/(2\min\{1-|x|,1-|y|\})$ is $[\log(1+2t),2\operatorname{arsinh}t)$. This answers Vuorinen's Problem 6.3 (2010) negatively at every positive ratio and determines the optimal uniform distance-ratio ball inclusion radii. In dimension one the proposed inequality holds.

Matti Vuorinen's Problem 6.3 in *Geometry of metrics* (Journal of Analysis 18 (2010), 399–424; [arXiv:1101.4293v1 p. 21](https://arxiv.org/pdf/1101.4293v1#page=21) and [v2 p. 20](https://arxiv.org/pdf/1101.4293v2#page=20)) asks whether $k_B(x,y)\le m_B(x,y)$ for all $x,y$ in the Euclidean unit ball. Write $B=\{x\in\mathbb R^n:|x|<1\}$, where $|\cdot|$ is the Euclidean norm, and $d(x)=1-|x|$: the reverse triangle inequality gives this lower bound on distance to the unit sphere, attained by the radial projection (any unit vector if $x=0$). For interior points set
$$
t(x,y)=\frac{|x-y|}{2\min(d(x),d(y))},\quad
j_B(x,y)=\log(1+2t(x,y)),\quad
m_B(x,y)=2\log(1+t(x,y)).
$$
The quasihyperbolic metric is the infimum of $\int_\gamma |dz|/d(z)$ over rectifiable curves in the ball joining the endpoints.

**Theorem.** In every dimension $n\ge2$, for every $t>0$, the values of $k_B(x,y)$ for interior pairs with $t(x,y)=t$ form exactly
$$
[\log(1+2t),\,2\operatorname{arsinh}t).
$$
In particular there are counterexamples to Vuorinen's inequality at every positive ratio. In dimensions at least two, the optimal uniform inner and outer distance-ratio ball radii for a quasihyperbolic ball of radius $r>0$ are respectively $\log(1+2\sinh(r/2))$ and $r$. In dimension one the proposed inequality holds.

Use the following equivalent path representation to work directly with the quasihyperbolic metric. For a continuous positive boundary distance $d$ on an open domain $G$, take paths $p:[0,T]\to G$, $T\ge0$, joining $x$ to $y$ with Lipschitz constant at most one, and cost $\int_0^T d(p(s))^{-1}\,ds$. Their infimum is the same metric: each rectifiable curve has its arc-length parametrization, which is 1-Lipschitz and has cost equal to the original weighted length (see Stefan Müller, *Analysis on metric spaces*, Bonn, winter 2019/20, [§8.1 p. 37](https://www.iam.uni-bonn.de/fileadmin/iam/analysis_on_metric_spaces19.pdf#page=37)). Conversely, a 1-Lipschitz path is rectifiable and its cumulative arc length $\ell$ is nondecreasing and 1-Lipschitz. Its weighted length is $\int_0^{\ell(T)} d(p_{\rm arc}(s))^{-1}ds$. Partition $[0,T]$ and bound this integral on each image interval $[\ell(s_i),\ell(s_{i+1})]$ by the supremum of the continuous weight on the corresponding time interval times $\ell(s_{i+1})-\ell(s_i)\le s_{i+1}-s_i$. Those upper sums converge to the weighted time cost. Thus replacing arc length by an arbitrary slower parametrization cannot decrease the infimum. The constant path handles coincident endpoints.

### The two comparisons
Let $L=|x-y|$, $R=\max(|x|,|y|)$, $d=1-R$ and $a=(1+R)/2$. For a path starting at the point of smaller boundary distance $d$, the boundary distance at time $s$ is at most $d+s$: the reverse triangle inequality for norms shows that $d(\cdot)$ is 1-Lipschitz. Also $T\ge L$. The cost is at least $\int_0^T ds/(d+s)=\log(1+T/d)\ge\log(1+L/d)$. Reversing a path preserves cost, so this lower bound applies in either order. The straight radial path from $0$ to $y$ with speed one gives
$$
k_B(0,y)=j_B(0,y)=\log\frac1{1-|y|}.
$$

For the upper comparison, Klén, Vuorinen and Zhang, *Quasihyperbolic metric and Möbius transformations* (Proc. AMS 142 (2014), 311–322), [arXiv:1108.2967v1](https://arxiv.org/abs/1108.2967v1), Lemma 2.9 (2.10), pp5–6, give
$$
k_B(x,y)\le a\rho_B(x,y),\qquad
\rho_B(x,y)=2\operatorname{arsinh}\frac{L}{\sqrt{(1-|x|^2)(1-|y|^2)}}.
$$
Here the second equation is (2.2), p3, solved for the nonnegative distance. The first is obtained by taking the hyperbolic geodesic between the two points in the centered radius-$R$ ball and comparing its line density with the quasihyperbolic density; the ratio of those densities is $(1+|z|)/2\le a$. The hypotheses hold for all our interior pairs, including arbitrary dimension $n\ge2$. Since the denominator is at least $1-R^2=2da$, for distinct points
$$
k_B(x,y)\le2a\operatorname{arsinh}(t/a)<2\operatorname{arsinh}t.
$$
Indeed $0<a<1$, and the derivative of $f(s)=\operatorname{arsinh}s-a\operatorname{arsinh}(s/a)$ is $(1+s^2)^{-1/2}-(1+s^2/a^2)^{-1/2}>0$ for $s>0$, while $f(0)=0$.

### Why the strict bound is the best possible and the whole interval is attained
To approach the upper bound, fix $t>0$ and choose $0<d<1/(1+t)$. Set $R=1-d$, $q=\sqrt{R^2-(td)^2}$ and
$$
X(d)=(q,td,0,\ldots,0),\qquad Y(d)=(q,-td,0,\ldots,0).
$$
The inequality on $d$ ensures $0<td<R$ and $q>0$. Both norms equal $R$, and their chord length is $2td$, so their ratio is precisely $t$. As $d$ shrinks, the two points approach the same point of the sphere, with their separation scaled to the boundary distance. The tangent half-space $H=\{z:z_1<1\}$ contains the unit ball; its Euclidean boundary distance $1-z_1$ (attained by perpendicular projection onto the boundary plane) dominates $1-|z|$. For each admissible ball path, its half-space cost is no larger, and it is an admissible half-space path. Hence $k_H(X,Y)\le k_B(X,Y)$.

For the half-space with positive height $h$, the quasihyperbolic metric is the hyperbolic metric, by Vuorinen §3.4(1), and §4.1 (4.3) describes the hyperbolic ball of radius $M$ at a point of height $h$ as a Euclidean ball with vertical center height $h\cosh M$ and radius $h\sinh M$. Translation parallel to the boundary and reflection identify this with our $H$. For a second point of height $h'$ at distance $M>0$, apply the open-ball formula at radii just larger and smaller than $M$ and pass to $M$. The point lies on the resulting Euclidean sphere. Expanding its sphere identity gives
$|X-Y|^2=2hh'(\cosh M-1)=4hh'\sinh^2(M/2)$. Thus
$$
k_H(X,Y)=2\operatorname{arsinh}\frac{|X-Y|}{2\sqrt{(1-X_1)(1-Y_1)}}.
$$
This holds for equal points too. In our pair the heights agree, giving
$$
2\operatorname{arsinh}\frac{td}{1-q}\le k_B(X(d),Y(d)).
$$
Now $R^2-q^2=t^2d^2$, hence $1-q=d(1+t^2d/(R+q))$. As $d\downarrow0$, $R,q\to1$, and
$$
\frac{td}{1-q}=\frac{t}{1+t^2d/(R+q)}\longrightarrow t .
$$
Together with the strict upper comparison this proves convergence of $k_B(X(d),Y(d))$ to the unattained endpoint. The limit exceeds $2\log(1+t)$: $\sqrt{1+t^2}>1$ gives $t+\sqrt{1+t^2}>1+t$, and $\operatorname{arsinh}t=\log(t+\sqrt{1+t^2})$. Therefore for each $t>0$, sufficiently small $d$ gives a counterexample.

We still need to connect this limiting family to the other endpoint without changing $t$. The radial pair from zero to a point of radius $R_0$ has ratio $R_0/(2(1-R_0))$, so prescribe $R_0=2t/(1+2t)$ and $d_0=1-R_0=1/(1+2t)$. Then $td_0=R_0/2$ and $q(d_0)=\sqrt3R_0/2$. Keep $Y=Y(d_0)$ fixed and take, for $1/2\le c\le1$,
$$
A(c)=R_0\left(\frac{\sqrt3(1-c)+\sqrt{1-c^2}}2,
\frac{-(1-c)+\sqrt{3}\sqrt{1-c^2}}2,0,\ldots,0\right).
$$
This is the arc of radius $R_0$ centered at $Y$: direct squaring gives $|A(c)-Y|=R_0$ and $|A(c)|^2=2R_0^2(1-c)\le R_0^2$, so $t(A(c),Y)=t$. At $c=1$, the arc starts at $0$, attaining the lower endpoint by radial equality; at $c=1/2$ it ends exactly at $X(d_0)$.

To apply the intermediate value theorem we verify continuity of the actual path metric. Concatenation of 1-Lipschitz paths is 1-Lipschitz on the joined parameter interval by the triangle inequality at their joining point, and the two time integrals add. Taking infima gives the triangle inequality for $k_B$. A straight segment from $u$ to $v$ stays in the centered ball of radius $\max(|u|,|v|)$, so
$$
k_B(u,v)\le\frac{|u-v|}{\min(d(u),d(v))}.
$$
With both endpoints staying in the interior, the triangle inequality bounds the change in $k_B$ under perturbation of both endpoints by the sum of two such segment bounds, which tends to zero. Consequently $k_B(A(c),Y)$ and $k_B(X(d),Y(d))$ are continuous on their parameter intervals. For any requested value between the lower endpoint and $k_B(X(d_0),Y(d_0))$, apply the intermediate value theorem on $[1/2,1]$. For any larger value strictly below $2\operatorname{arsinh}t$, choose $0<d_1<d_0$ with $k_B(X(d_1),Y(d_1))$ above it, then use the intermediate value theorem on $[d_1,d_0]$. This proves the claimed half-open range in every dimension $n\ge2$.

### A rational-coordinate witness and the ball inclusions
For $x=(3/4,1/16,0,\ldots,0)$ and $y=(3/4,-1/16,0,\ldots,0)$, the common norm is $\sqrt{145}/16<1$ and the chord length $1/8$. The tangent half-space gives $k_B(x,y)\ge2\operatorname{arsinh}(1/4)$; the proposed upper bound is $2\log(1+1/(16-\sqrt{145}))$. By squaring positive numbers, $\sqrt{17}>41/10$ and $\sqrt{145}<121/10$. Hence
$$
\frac{1+\sqrt{17}}4>\frac{51}{40}>\frac{49}{39}>
1+\frac1{16-\sqrt{145}}.
$$
The logarithm is strictly increasing on positive arguments, proving the counterexample exactly.

For any $r>0$, write $B_j(x,s)=\{y\in B:j_B(x,y)<s\}$ and similarly $B_k$. Then
$$
B_j(x,\log(1+2\sinh(r/2)))\subset B_k(x,r)\subset B_j(x,r).
$$
The left follows because $j_B$ below the displayed radius implies $t<\sinh(r/2)$ and $k_B<2\operatorname{arsinh}t<r$ for distinct endpoints (equal endpoints have distance zero). The right is $j_B\le k_B$. If a uniform inner radius $s$ were larger, continuity of $\log(1+2t)$ permits $t>\sinh(r/2)$ with $\log(1+2t)<s$. The tangent-half-space sharpness family then has $j_B<s$ and $k_B>r$, contradicting the inclusion. For any smaller outer radius $s<r$, choose $z$ with $\max(0,s)<z<r$ and a radial pair from the origin of Euclidean radius $1-e^{-z}$. Both metrics equal $z$, so this pair lies in $B_k(0,r)$ but not $B_j(0,s)$. No claim is made about optimal radius at a prescribed nonzero center.

### Dimension one
On $(-1,1)$, reflection and reversal preserve both metrics. For $0\le a\le b<1$, the straight segment from $b$ to $a$ shows $k(a,b)\le\log((1-a)/(1-b))$ and the distance-ratio lower bound is exactly this logarithm. Thus $k=j\le m$, because $1+2t\le(1+t)^2$. By reflection the same holds on the negative side. For an opposite-side pair, reflect and reverse as necessary to write it as $-b,a$ with $0\le b\le a<1$. Every path from $-b$ to $a$ crosses zero by continuity; splitting there gives cost at least $k(-b,0)+k(0,a)$. The concatenated radial paths attain that sum. Put $d=1-a$, $e=1-b$, so $0<d\le e\le1$. Then
$$
k=-\log(de),\qquad m=2\log\frac{2+d-e}{2d}.
$$
The desired inequality is equivalent to $4d\le e(2+d-e)^2$. In fact
$$
e(2+d-e)^2-4d=(e-d)(e^2-(4+d)e+4)
=(e-d)((1-e)(4-e)+(1-d)e)\ge0 .
$$
This proves the dimension-one assertion, including zero and coincident points.

### Earlier results
The original source also records the antipodal equality $k_B(x,-x)=m_B(x,-x)$. The hyperbolic formulas, $j_B\le k_B$, radial equality, and the known comparison $k_B\le((1+R)/2)\rho_B$ are prior. Klén and Vuorinen, *Inclusion relations of hyperbolic type metric balls II*, [arXiv:1105.1231v3](https://arxiv.org/abs/1105.1231v3), Theorem 1.3, gave the smaller uniform inner radius $\log(1+2\sinh(r/4))$ for k-balls, and Corollaries 3.4–3.5 give center-dependent bounds. Gao, Hakanen, Rasila and Vuorinen, *Shortest paths in planar domains with hyperbolic type metrics*, [arXiv:2512.17211v2](https://arxiv.org/abs/2512.17211v2) (2026), §4.1 explore numerical approximation of quasihyperbolic geodesics in the disk. The contribution of the current proof is the precise fixed-ratio range, its consequent negative answer, and optimal radii uniformly over all centers. No claim is made that the basic comparisons are new. A 2020 monograph by Hariri, Klén and Vuorinen contains a chapter on ball inclusions; its precise theorem statements were not independently accessible here, so the comparisons above rely on the verified earlier primary sources.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b121bc202245b7c6a7cdb044ea2407942ba21f17/results/analysis-and-dynamical-systems/vuorinen-quasihyperbolic-unit-ball-sharp-comparison/lean) verifies the actual path-infimum metric on Euclidean spaces, the fixed-ratio range and its strict upper endpoint, counterexamples at every positive ratio and the explicit rational witness, both uniform ball inclusions and sharpness across centers, and the dimension-one assertions. Two established results are explicit theorem parameters: the unit-ball upper comparison of Klén, Vuorinen and Zhang (Lemma 2.9) and the classical half-space distance formula in Vuorinen (§3.4 and §4.1). The equality of the 1-Lipschitz time-cost model with the original weighted rectifiable length is justified in the proof at paper level, not separately formalized. All 22 accepted modules were independently replayed successfully; the 18 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the limiting equal-radius pair, sharp interval argument, explicit witness and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the mathematical argument, exact question, established inputs, formal scope and independently replayed the accepted Lean sources.

## Revision history

The present version matches the formalized proof. It states the equivalent path model explicitly, uses a fixed-coordinate connecting arc instead of an additional orthogonal transformation, and replaces the dimension-one derivative argument with a nonnegative factorization. The theorem and original problem scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/vuorinen-quasihyperbolic-unit-ball-sharp-comparison/note.pdf).


## References

[1] Shuliang Gao, Anni Hakanen, Antti Rasila, and Matti Vuorinen. Shortest paths in planar domains with hyperbolic type metrics. *Journal of Mathematical Analysis and Applications*, 563:130801, 2026.
[DOI 10.1016/j.jmaa.2026.130801](https://doi.org/10.1016/j.jmaa.2026.130801) · [arXiv:2512.17211v2](https://arxiv.org/abs/2512.17211v2)

[2] Parisa Hariri, Riku Klén, and Matti Vuorinen. *Conformally Invariant Metrics and Quasiconformal Mappings*. Springer Monographs in Mathematics. Springer, 2020.
[DOI 10.1007/978-3-030-32068-3](https://doi.org/10.1007/978-3-030-32068-3)

[3] Riku Klén and Matti Vuorinen. Inclusion relations of hyperbolic type metric balls II. *Publicationes Mathematicae Debrecen*, 83(1–2):21–42, 2013.
[DOI 10.5486/PMD.2013.5363](https://doi.org/10.5486/PMD.2013.5363) · [arXiv:1105.1231v3](https://arxiv.org/abs/1105.1231v3)

[4] Riku Klén, Matti Vuorinen, and Xiaohui Zhang. Quasihyperbolic metric and Möbius transformations. *Proceedings of the American Mathematical Society*, 142:311–322, 2014.
[DOI 10.1090/S0002-9939-2013-11765-X](https://doi.org/10.1090/S0002-9939-2013-11765-X) · [arXiv:1108.2967v1](https://arxiv.org/abs/1108.2967v1)

[5] Stefan Müller. [Analysis on metric spaces](https://www.iam.uni-bonn.de/fileadmin/iam/analysis_on_metric_spaces19.pdf). University of Bonn, lecture notes, winter 2019/20, 2020.

[6] Matti Vuorinen. Geometry of metrics. *Journal of Analysis*, 18:399–424, 2010.
[arXiv:1101.4293v2](https://arxiv.org/abs/1101.4293v2)
