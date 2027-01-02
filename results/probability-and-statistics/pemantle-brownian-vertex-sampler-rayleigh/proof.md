# Brownian vertex sampling need not be strongly Rayleigh (2015)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 524

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 2 January 2027

## Abstract

We prove that the continuous Brownian vertex sampler can fail the Rayleigh property even for the uniform rank-two matroid on four elements, whose ordinary uniform basis law is strongly Rayleigh. At an explicit family of starts, a positive external field produces positive correlation between two inclusion indicators. The symmetric Fano case of Pemantle's question (2015) already follows from the earlier Fano instability result. Neither example refutes unweighted negative association.

Pemantle asks whether the Brownian sampler for matroid bases is strongly Rayleigh [9], [slide 115, Problem 3](https://www2.math.upenn.edu/~pemantle/alderbrook150824.pdf#page=115); the question is repeated in his Minerva lectures [10], [slide 36](https://www.math.columbia.edu/department/probability/seminar/pemantle-minerva-4.pdf#page=36). The continuous model starts at a point of the base polytope, moves by intrinsic Brownian motion until reaching a smaller face, and repeats until a vertex is reached. Slide 33 of the Minerva lectures attributes the idea to Lovett and Meka and the sampling proposal to Mohit Singh; slide 34 restricts attention to matroids, and slide 35 credits Peres and Singh (2014) with negative association. The continuous process and its exact marginals and negative association are also described in the remark of Peres, Singh and Vishnoi [11, p. 50:5], distinct from their discrete rounding algorithm.

For a law on subsets with multiaffine generating polynomial $f$, strong Rayleigh means that $f$ does not vanish when all variables have positive imaginary parts. The Rayleigh property is nonpositive pairwise correlation after every positive external field, i.e., reweighting each set by the product of the fields of its elements [2, Definitions 2.5 and 2.10].

## Theorem 1

At the base barycenter of the Fano matroid, the Brownian sampler gives the ordinary uniform basis law, which is not strongly Rayleigh by the earlier Fano obstruction.

On the uniform matroid $U_{2,4}$, take the starting point

$$
\begin{gathered}
 p=(1-u,1-v,u,v),\\
 u=\left(\tfrac12+\tfrac{\sqrt2}{8}\right)\epsilon,\quad
 v=\left(\tfrac12-\tfrac{\sqrt2}{8}\right)\epsilon,\qquad
 0<\epsilon\le2^{-160}.
 \end{gathered}
$$

The Brownian output law is not Rayleigh: some positive external field gives strictly positive correlation between inclusion of elements $1$ and $4$. Its generating polynomial has a zero with all four variables in the open upper half-plane. In contrast, the ordinary uniform basis law of $U_{2,4}$ is strongly Rayleigh.

## Proof

### The sampler and its stochastic properties.
We record the classical probability facts used below, including the precise interfaces supplied to the formal proof. None asserts a local cone estimate or a Rayleigh inequality.

For a finite family of subsets, take the convex hull of their binary indicator vectors. Every distinct indicator is a vertex: a convex combination equal to a binary point has every positively weighted term equal to that point coordinatewise. At a point $p$ of the hull, the active vertices are those occurring with positive coefficient in some convex representation of $p$. These are exactly the vertices of the minimal face containing $p$. Indeed, a tight supporting hyperplane at $p$ must be tight at every positively weighted vertex. Conversely, $p$ lies in the relative interior of its minimal face, so for each vertex $v$ of that face, $p=tv+(1-t)y$ for some small $t>0$ and $y$ in the face. Express $y$ as a convex combination of the face vertices.

Project an independent ambient standard Brownian path onto the linear span of the differences $v-p$ of the active vertices and add $p$. The result, by isotropy and independence of Gaussian increments, is standard Brownian motion in the affine span of the face, with generator one half of the intrinsic Laplacian. Stop at first exit from the bounded relative interior; the exit time is finite almost surely (by comparison with a containing ball), and continuity gives a boundary point in a strictly smaller face. Thus at most $n$ nontrivial stages in $\mathbb R^n$ suffice, stopping permanently at a vertex. One may use $n+1$ independent path samples and let absorbing stages leave the point unchanged.

The faces have finitely many relative-interior strata, which are Borel. On each stratum the direction is fixed. First exit by time $t$ is determined by the minimum, over $[0,t]$, of the relative distance of the projected path to the closed complement of that face interior; continuity permits computing this minimum from a countable dense set of times. This makes first exit jointly measurable in the starting point and the path. The finite recursion and integration therefore give Borel vertex probabilities. For starting points outside the hull, the model has no active vertices and leaves the point unchanged, so each mass is just a singleton indicator there. When Brownian motion is initially given with almost surely continuous trajectories and a.e.-measurable evaluations, choose measurable versions on a countable dense set of times and extend continuously on a common measurable conull set, resetting the paths on its null complement. The resulting indistinguishable jointly measurable version has the same pushforward laws, also for the finite collection of independent stages.

Each stopped coordinate martingale is bounded and retains its expectation; this follows by optional sampling at bounded times followed by dominated convergence [6, Theorem 16.36, p. 186]. Conditional expectations through the stages give probability one on the vertices, with inclusion marginals equal to their starting coordinates. Coordinate permutations preserving the binary family commute with the isotropic Brownian projection and face exits, giving equivariance of the final law. These facts are the normalization, marginal, measurability and equivariance properties of the actual projected path construction, justified from ordinary Brownian motion and the continuous sampler described in [10, slide 33] and [11, p. 50:5].

For ordinary Brownian motion $B$ in Euclidean three-space starting at $p$, let $D$ be a relatively compact open set containing $p$, with first exit time $\tau$. Write $\mu_D$ and $\nu_D$ for the exit and occupation measures, respectively:

$$
\mu_D(C)=\Pr(B_\tau\in C),\qquad
 \nu_D(C)=\mathbb E\int_0^\tau {\bf1}_C(B_t)\,dt .
$$

Continuity makes $\mu_D$ a probability supported on $\partial D$, and $\nu_D$ is concentrated on $D$. The occupation measure is finite, since $\tau$ is bounded by the exit time from a containing ball with finite expected exit time [8, section 7.4, Example 7.4.2]. If $D'\subset D$ contains the same start, the smaller-domain exit occurs no later on each continuous path, so $\nu_{D'}\le\nu_D$. For any $f$ of class $C^2$ on an open neighborhood of $\overline D$, Dynkin's formula gives

$$
\int f\,d\mu_D=f(p)+\frac12\int \Delta f\,d\nu_D .\tag{1}
$$

The integrals exist by compactness, boundedness of $f,\Delta f$ there, and finite mean exit time; a smooth cutoff supported in the neighborhood and equal to one near $\overline D$ localizes the usual compact-support formula [8, section 7.4, Theorem 7.4.1 and Remark (i)].

Suppose an affine isometric chart has range containing the polytope and maps $\overline D$ into it. Because the image of nonempty open $D$ spans the affine range, the affine span of the polytope is that range, and the image of $D$ is relatively interior. Its charted Brownian motion is standard intrinsic Brownian motion. By the strong Markov property at first exit (see [8, section 7.2, Theorem 7.2.4] and [6, section 16.9, Theorem 16.51]), continuation from the exit point gives the same remaining sampler law, including if the exit is already on a face boundary. If $w_T$ denotes the probability of final vertex $T$ in chart coordinates, conditioning on exit gives

$$
w_T(p)=\int w_T(z)\,d\mu_D(z).\tag{2}
$$

The post-exit Brownian increments at an interior exit are fresh, and a boundary exit reduces the face immediately. A restart uses at most one extra partial stage and at most $n$ nontrivial face exits, so $n+1$ path stages suffice. This is a general restart identity, not an input specific to our cone.

### The symmetric Fano start.
The elements of the Fano matroid are the seven nonzero vectors of $\mathbb F_2^3$. Its bases are the triples with nonzero binary sum; the seven excluded triples are the lines $\{a,b,a+b\}$. Each element belongs to twelve of the 28 bases. The barycenter $(3/7,\ldots,3/7)$ is in the relative interior as a positive average of every vertex. Invertible binary linear transformations permute the coordinates and act transitively on bases (any ordered vector-space basis can be sent to any other). They fix the barycenter. Equivariance and normalization give uniform basis probabilities $1/28$.

Choe, Oxley, Sokal and Wagner [5, Example 11.1, pp. 76–77 of arXiv v2] already obtained the Fano specialization used here. On a distinguished line use $x$, and off it $y$. Among all triples the counts meeting the line in $0,1,2,3$ points are $4,18,12,1$. Exclude the line itself and the other six lines meeting it once. The basis polynomial, up to scale, becomes

$$
4y(y^2+3xy+3x^2).
$$

At $x=1$ this is their polynomial $4y^3+12y^2+12y$. Its homogeneous form gives a zero with positive imaginary parts by taking

$$
y=1+i/4,\qquad x=y\left(-\tfrac12+\tfrac{i}{2\sqrt3}\right).
$$

Brändén [3, Theorem 6.6] establishes the stronger obstruction that no stable polynomial has Fano support; Brändén and González D'León [4, Theorem 1.3] extend the failure of the weak half-plane property to projective geometries. Thus the symmetric sampler example follows from earlier results, not a new Fano instability theorem.

### The uniform matroid and local coordinates.
The convex hull of the six indicators of pairs in four elements is the hypersimplex

$$
\{p\in[0,1]^4:\ \textstyle\sum_i p_i=2\}.
$$

This usual description appears in [11, p. 50:5]. For an explicit convex-hull certificate, temporarily number coordinates $z_0,z_1,z_2,z_3$, set $P=\max(0,z_0+z_1-1)$, $Q=\max(0,z_0+z_2-1)$ and $R=z_0-P-Q$, and assign weights

$$
P,\ Q,\ R,\ P+1-z_0-z_1,\ Q+1-z_0-z_2,\ R+1-z_0-z_3
$$

in edge order $01,02,03,23,13,12$. According as neither, only the first, only the second, or both maxima are positive, $R$ takes the values $z_0,1-z_1,1-z_2,z_3$ and the last weight takes $1-z_3,z_2,z_1,1-z_0$. All weights are nonnegative, their sum is one and their marginals equal $z$. The reverse inclusion holds by convexity.

Write a point near basis $\{1,2\}$ as $(1-u,1-v,a,b)$, where $u+v=a+b=r$. Set $x=(u-v)/\sqrt2$ and $y=(a-b)/\sqrt2$. The chart

$$
\begin{array}{ll}
 u=(r+\sqrt2x)/2,& v=(r-\sqrt2x)/2,\\
 a=(r+\sqrt2y)/2,& b=(r-\sqrt2y)/2
 \end{array}
$$

is an affine isometry: the squared differences in the four original coordinates sum to those in $r,x,y$. Its range is the sum-two affine hyperplane. For $0<r<1/2$ the local interior is $|\sqrt2x|<r,\ |\sqrt2y|<r$. The start in the theorem is $p_\epsilon=(\epsilon,\epsilon/4,\epsilon/4)$ in this chart.

Write $P_{ij}$ for the actual vertex probabilities, $F=P_{23}$ and $q=P_{34}$, all functions of the start. The marginal identities are

$$
\begin{aligned}
 P_{23}+P_{24}+q&=u,& P_{13}+P_{14}+q&=v,\\
 P_{23}+P_{13}+q&=a,& P_{24}+P_{14}+q&=b .
 \end{aligned}\tag{3}
$$

Hence $0\le q\le\min(u,v,a,b)$ and $0\le F\le\min(u,a)$. All four transfer coordinates belong to $[0,r]$ in the closed cone.

### A rare opposite basis.
For $0<\delta<\epsilon$ let $D_\delta$ be the open cone cut off by $\delta<r<1/2$. It has compact closure, and the chart meets the hypotheses of (1) and (2). Define

$$
h=r^{9/4}-\tfrac34 r^{1/4}(x^2+y^2).
$$

Since $x^2+y^2\le r^2$ on its closure,

$$
\begin{gathered}
 r^{9/4}/4\le h\le r^{9/4},\\
 \Delta h=-\tfrac3{16}r^{1/4}
      +\tfrac9{64}r^{-7/4}(x^2+y^2)\le0.
 \end{gathered}\tag{4}
$$

The function is smooth near the truncated closure, so (1) bounds its exit expectation by $h(p_\epsilon)$.

On any cone side one of $u,v,a,b$ is zero, giving $q=0$. On the inner cap $q\le\delta$; on the outer cap $q\le1/2$ and $h\ge (1/2)^{9/4}/4\ge1/20$. Thus at every exit $q\le\delta+20h$. Integrating with (2) and (4) gives $q(p_\epsilon)\le\delta+20\epsilon^{9/4}$ for every such $\delta$. Letting $\delta\downarrow0$ yields

$$
q(p_\epsilon)\le20\epsilon^{9/4}.\tag{5}
$$

### The neighboring transfer marginals.
Set

$$
g=\frac{ua}{r}=\frac r4+\frac{\sqrt2(x+y)}4+\frac{xy}{2r},
 \qquad W=F-g+q/2 .
$$

Here $\Delta g=xy/r^3$. On the facets $u=0,v=0,a=0,b=0$, both $F,g$ equal $0,a,0,u$, respectively, by (3), and $q=0$. When $x=0$, swapping $u,v$ fixes the start and exchanges $P_{23},P_{13}$, so $F=(a-q)/2$ and $g=a/2$. Similarly on $y=0$, $F=(u-q)/2$ and $g=u/2$. Thus $W=0$ on the sides and symmetry planes. Throughout the closed cone $0\le q,F,g\le r$, hence $|W|\le3r$.

Now stop at the boundary of the sector $D_\delta^+=D_\delta\cap\{x>0,y>0\}$. Equation (2) applies to $F,q$, while (1) applies to $g$, giving

$$
W(p_\epsilon)=\int W\,d\mu_{D_\delta^+}
          +\frac12\int \frac{xy}{r^3}\,d\nu_{D_\delta^+}.\tag{6}
$$

At the inner cap $W\ge-3\delta$, on sides and symmetry planes $W=0$, and at the outer cap $W\ge-3/2$, $h\ge1/20$. Hence $W\ge-3\delta-40h$ at all exits; by (4) the first integral is at least $-3\delta-40\epsilon^{9/4}$.

For $0<\epsilon\le1/4$ and $0<\delta\le\epsilon/2$, the open ball $T$ of center $p_\epsilon$ and radius $\epsilon/16$ lies in the sector, since its closure has

$$
15\epsilon/16\le r\le17\epsilon/16,\qquad
 3\epsilon/16\le x,y\le5\epsilon/16 .
$$

On $T$, $xy/r^3\ge144/(4913\epsilon)$. Its occupation measure is dominated by that of the sector. By (1) for squared distance from the center (Laplacian six, exit value the squared radius), $\nu_T$ has mass $(\epsilon/16)^2/3=\epsilon^2/768$. The integrand in (6) is nonnegative throughout the sector, so half its occupation integral is at least

$$
\frac12\frac{144}{4913\epsilon}\frac{\epsilon^2}{768}
      >\frac{\epsilon}{60000}.
$$

Combine (6), the exit bound and (5) for every small $\delta>0$. Removing $\delta$ by the real order inequality, without a moving-exit limit, gives

$$
F(p_\epsilon)-g(p_\epsilon)\ge \epsilon/60000-50\epsilon^{9/4}.\tag{7}
$$

### A specific pair violates positive-field negative correlation.
All quantities now refer to $p_\epsilon$. Put $A_0=P_{12}q$, $B_0=P_{13}P_{24}$ and $C_0=P_{14}F$. By (3), the determinant of the four-entry cross table obeys

$$
C_0-B_0=rF-ua+q(P_{13}+P_{24}+q).\tag{8}
$$

Since $r=\epsilon\le2^{-160}$, $r^{9/4}\le r^2/2^{40}$. Equations (5) and (7) give

$$
\sqrt{A_0}\le r/200000,\qquad
 \sqrt{B_0}\le r,\qquad r(F-ua/r)\ge r^2/65000.
$$

Indeed, $P_{12}\le1$ and $20/2^{40}<1/200000^2$; the four cross probabilities sum to $r-2q\le r$; and $r\le1$ and $1/60000-50/2^{40}>1/65000$. By (8), $C_0-B_0\ge r^2/65000$, which exceeds $A_0+2\sqrt{A_0B_0}$ since $1/65000>1/200000^2+2/200000$. Thus $\sqrt{C_0}>\sqrt{A_0}+\sqrt{B_0}$.

The Rayleigh difference $\partial_1 f\,\partial_4 f-f\,\partial_{14}f$ for the actual generating polynomial $f(z)=\sum_{i<j}P_{ij}z_i z_j$, at fields $z_2=t,z_3=1$, is

$$
(P_{12}t+P_{13})(P_{24}t+q)-P_{14}Ft
       =\alpha t^2-\beta t+\gamma ,\tag{9}
$$

where $\alpha=P_{12}P_{24}$, $\gamma=P_{13}q$, $\beta=C_0-A_0-B_0>2\sqrt{A_0B_0}\ge0$. Both $\alpha,\gamma$ are nonnegative and $4\alpha\gamma=4A_0B_0<\beta^2$. Taking $t=\beta/(2\alpha)$ if $\alpha>0$, or $t=(\gamma+1)/\beta$ if $\alpha=0$, makes (9) strictly negative. Reweight the six probabilities by products of the fields $(1,t,1,1)$ and let $N$ be their total mass. A negative Rayleigh difference implies $P_{14}>0$, hence $N>0$. The normalized covariance of inclusion indicators $1$ and $4$ is

$$
\frac{P_{14}Ft-(P_{12}t+P_{13})(P_{24}t+q)}{N^2}>0 .
$$

Thus a positive field witnesses non-Rayleigh behavior of a genuine probability law.

For completeness, construct a complex zero directly. Fix $z_1=i$, initially $z_2=t,z_3=1$, and write $f=P+Qz_4$, where

$$
P=Ft+i(P_{12}t+P_{13}),\qquad
 Q=P_{24}t+q+iP_{14}.
$$

The strict inequality (9) gives $\operatorname{Im}P\,\operatorname{Re}Q<\operatorname{Re}P\,\operatorname{Im}Q$. Perturb $z_2,z_3$ to $t+i\eta,1+i\eta$ for a sufficiently small $\eta>0$. The inequality persists by continuity and implies $Q\ne0$. Taking $z_4=-P/Q$ now gives $\operatorname{Im}z_4>0$ and $f(z)=0$.

Finally, the ordinary uniform basis law on $U_{2,4}$ has polynomial $e_2/6$. The law is exchangeable, and its diagonal polynomial is $t^2$, which has only real zeros. Hence it is real stable by the exchangeable-law criterion of Borcea, Brändén and Liggett [2, Theorem 3.8(a),(b)]. This comparison concerns the ordinary uniform law rather than the asymmetric Brownian-start law. Neither instability witness asserts failure of the known unweighted negative association of the Brownian sampler.

∎

## Related work
Huang, Pemantle and Poudvigne-Auboiron [7, p. 3] distinguish the Brownian sampler from other negatively dependent laws and list strong Rayleigh status as unsettled. The Fano support obstruction and exact polynomial already precede that question. The $U_{2,4}$ example instead concerns the sampler's particular weights on a family whose ordinary uniform law is strongly Rayleigh. No historical priority claim is made. The Gaussian-threshold models analyzed by Alishahi, Barzegar and Zamani [1, arXiv v2, Corollary 3.10] are a different process.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c21633e8c03f8abfe2face24820a0fd13c15dea7/results/probability-and-statistics/pemantle-brownian-vertex-sampler-rayleigh/lean) uses genuine independent real Brownian coordinate processes and the actual finite projected-face walk on their independent product path measure. Output probabilities are singleton masses of its pushforward; first-exit and occupation measures are explicit pushforwards, the latter restricted to times before exit. The four explicit classical theorem inputs are:

- **ExitFacts**: bounded-domain Brownian exit support, finite occupation supported inside, monotonicity and Dynkin's formula [8, section 7.4];
- **SamplerFacts**: normalization, marginals, measurability and permutation equivariance of the actual projected-face walk, by the finite-face and bounded-martingale arguments above [6, 10, 11];
- **ChartRestart**: the ordinary strong Markov restart identity in any admissible affine isometric chart [8, section 7.2] and [6, Theorem 16.51];
- **ExchangeableSR**: the exchangeable-law stability criterion [2, Theorem 3.8], used only for the ordinary uniform comparison.

The stochastic calculus and general probability interfaces are supplied mathematically, not proved in Lean. Conditional on these established results the formalization verifies the exact two sampler witnesses, the geometric chart and all new analytic bounds, the actual original starting range, the normalized positive field and the upper-half-plane zero, and the ordinary uniform comparison (grade B). All twenty accepted modules independently replayed successfully; the 18 audited statements have only the standard Lean axioms.

## AI Usage
OpenAI Dot developed the hypersimplex cone argument and positive-field calculation. The revision formalizes a direct integrated cap estimate and determinant comparison, with explicit normalized-field and complex-zero witnesses. The Fano polynomial is credited to Choe–Oxley–Sokal–Wagner.

## AI Reviewers
An independent OpenAI reviewer reconstructed the matched proof, checked the source question, prior stability results and classical probability inputs, and replayed the accepted Lean sources. This is AI review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/pemantle-brownian-vertex-sampler-rayleigh/note.pdf) used a far-exit event estimate and a two-pair Rayleigh comparison. The present proof keeps both witnesses and replaces those steps by an integrated barrier and a direct one-sided determinant bound, with explicit complex and positive-field witnesses.

## References

1. Kasra Alishahi, Milad Barzegar, and Mohammadsadegh Zamani. On tail triviality of negatively dependent stochastic processes. *Annals of Probability*, 51(4):1548–1558, 2023.
   [doi:10.1214/23-AOP1626](https://doi.org/10.1214/23-AOP1626) [arXiv:2203.03935v2](https://arxiv.org/abs/2203.03935v2)

2. Julius Borcea, Petter Brändén, and Thomas M. Liggett. Negative dependence and the geometry of polynomials. *Journal of the American Mathematical Society*, 22(2):521–567, 2009.
   [doi:10.1090/S0894-0347-08-00618-8](https://doi.org/10.1090/S0894-0347-08-00618-8) [arXiv:0707.2340v2](https://arxiv.org/abs/0707.2340v2)

3. Petter Brändén. Polynomials with the half-plane property and matroid theory. *Advances in Mathematics*, 216(1):302–320, 2007.
   [doi:10.1016/j.aim.2007.05.011](https://doi.org/10.1016/j.aim.2007.05.011) [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4)

4. Petter Brändén and Rafael S. González D'León. On the half-plane property and the Tutte group of a matroid. *Journal of Combinatorial Theory, Series B*, 100(5):485–492, 2010.
   [doi:10.1016/j.jctb.2010.04.001](https://doi.org/10.1016/j.jctb.2010.04.001) [arXiv:0906.1071v2](https://arxiv.org/abs/0906.1071v2)

5. Young-Bin Choe, James G. Oxley, Alan D. Sokal, and David G. Wagner. Homogeneous multivariate polynomials with the half-plane property. *Advances in Applied Mathematics*, 32(1–2):88–187, 2004.
   [doi:10.1016/S0196-8858(03)00078-2](https://doi.org/10.1016/S0196-8858(03)00078-2) [arXiv:math/0202034v2](https://arxiv.org/abs/math/0202034v2)

6. Bruce K. Driver. [Probability Theory](https://mathweb.ucsd.edu/~bdriver/285_S2016/Lecture%20Notes/285notes.pdf). Lecture notes, University of California, San Diego, 2016.

7. Xiangying Huang, Robin Pemantle, and Rémy Poudvigne-Auboiron. [Two Counterexamples in Strong Rayleigh Theory](https://www2.math.upenn.edu/~pemantle/papers/Preprints/two-counterexamples.pdf). Author-hosted preprint.

8. Bernt Øksendal. *Stochastic Differential Equations: An Introduction with Applications*. Springer-Verlag Berlin Heidelberg, fifth edition, 1998.
   [doi:10.1007/978-3-662-03620-4](https://doi.org/10.1007/978-3-662-03620-4)

9. Robin Pemantle. [Negatively Dependent Boolean Variables: Concepts and Problems](https://www2.math.upenn.edu/~pemantle/alderbrook150824.pdf). UW–MSR Summer Institute, Alderbrook, 24 August, slides, 2015.

10. Robin Pemantle. [Applications: Random Trees, Determinantal Measures and Sampling](https://www.math.columbia.edu/department/probability/seminar/pemantle-minerva-4.pdf). Minerva Lectures at Columbia University, Lecture 4, slides, 2016.

11. Yuval Peres, Mohit Singh, and Nisheeth K. Vishnoi. Random Walks in Polytopes and Negative Dependence. In *8th Innovations in Theoretical Computer Science Conference (ITCS 2017)*, volume 67 of *Leibniz International Proceedings in Informatics*, pages 50:1–50:10, 2017.
   [doi:10.4230/LIPIcs.ITCS.2017.50](https://doi.org/10.4230/LIPIcs.ITCS.2017.50)
