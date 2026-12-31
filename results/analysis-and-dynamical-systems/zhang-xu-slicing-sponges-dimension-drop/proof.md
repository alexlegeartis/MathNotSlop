# Strict dimension drop in slicing self-affine sponges (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Passing to any nonempty proper digit subsystem of a slicing self-affine sponge strictly decreases both its Hausdorff dimension and its box dimension. This answers a question posed by Zhang and Xu in 2021, including deletions from any fixed iterate of the defining system. For Hausdorff dimension, a missing digit is inserted at independently chosen positions into codes sampled from an arbitrary Frostman measure on the smaller sponge. For box dimension, the insertion is a finite injection on geometric stopping rectangles. Both arguments yield strictly positive dimension gaps without a variational formula for Hausdorff dimension.

## Original question

Zhang and Xu [Zhang and Xu (2021), p. 4, Eq. (1.4)](https://arxiv.org/pdf/2110.09711v1#page=4) pose the following question for the slicing IFS $\Phi(D)$ indexed by a set of digits $D$:
> if $D'$ is a proper subset of $D$, is it true that
> $$
> \dim_H\Lambda_{\Phi(D')}<\dim_H\Lambda_{\Phi(D)}
> \quad\text{and}\quad
> \dim_B\Lambda_{\Phi(D')}<\dim_B\Lambda_{\Phi(D)}?
> $$

Their article appeared in 2022 [Zhang and Xu (2022)](https://doi.org/10.1016/j.jmaa.2021.125903). In the original definition, each coordinate has a finite alphabet of contracting similarities of $[0,1]$ whose half-open images partition $[0,1)$. The authors explain that both inequalities are known for planar Barański carpets, using dimension formulae, but leave the case $d\geq3$ open. The question also concerns proper sub-IFSes of iterates. We prove both inequalities for all dimensions, with no requirement that the selected digit set use every coordinate symbol.


## Theorem and stopping rectangles

**Theorem.** Let $d\geq1$. For each $i=1,\ldots,d$, let $\{\varphi_{a,i}:a\in A_i\}$ be a finite collection of strictly contracting similarities of $[0,1]$ into itself, with pairwise disjoint images of $(0,1)$. For a full digit $a=(a_1,\ldots,a_d)$, let $\varphi_a(x)_i=\varphi_{a_i,i}(x_i)$. For a nonempty digit set $E\subseteq\prod_i A_i$, write $K_E$ for its attractor. If $\varnothing\ne D'\subsetneq D$, then
$$
\dim_H K_{D'}<\dim_H K_D,\qquad
\dim_B K_{D'}<\dim_B K_D.
$$
In fact the two box dimension inequalities hold separately for the lower and upper box dimensions. The result also holds for every proper nonempty sub-IFS of a fixed iterate.

Fix a missing full digit $z\in D\setminus D'$ and use natural logarithms. Put
$$
c_i(a)=-\log|\varphi_{a_i,i}'|,\qquad
m=\min_{i,a}c_i(a)>0,\qquad M=\max_{i,a}c_i(a)<\infty .
$$
Here the minimum and maximum can be taken over the common full coordinate alphabets.

Given an infinite word $\omega=(a^{(1)},a^{(2)},\ldots)\in E^{\mathbb N}$ and a real scale $B>0$, let $n_i(\omega,B)$ be the least $n$ such that $\sum_{j=1}^n c_i(a^{(j)})\geq B$. The stopping tuple consists of the $d$ coordinate prefix words of their respective lengths $n_i$. Its geometric rectangle is the product of the closed coordinate intervals given by composing those words. Let $C_E(B)$ count the distinct stopping tuples realized in $E^{\mathbb N}$.

Every stopping interval has length between $e^{-B-M}$ and $e^{-B}$. In each coordinate the stopping words are prefix-free: at their first differing symbol their open images are disjoint, even if some similarities reverse orientation. Thus distinct product tuples give rectangles with disjoint interiors. Any interval of length $2e^{-B}$ intersects at most $4+\lceil2e^M\rceil$ coordinate stopping intervals: at most four can cross or just touch its endpoints, and the remaining intervals lie within it and have length at least $e^{-B-M}$. A Euclidean ball of radius $e^{-B}$ therefore meets at most
$$
C=(4+\lceil2e^M\rceil)^d
$$
stopping rectangles. Conversely, every rectangle has sides at most $e^{-B}$ and can be covered by at most a constant $c_d$ balls of that radius. Since every realized rectangle contains at least one coded point of $K_E$, its covering number $N_E(r)$ satisfies
$$
C^{-1}C_E(B)\leq N_E(e^{-B})\leq c_d C_E(B).
\tag{1}
$$
The lower bound counts how many realized rectangles each covering ball can meet; it does not require distinct coded points for rectangles sharing a boundary. The upper bound follows by covering every rectangle. In particular the lower and upper box dimensions are the respective limits inferior and superior of $B^{-1}\log C_E(B)$.


## Hausdorff dimension: a random insertion

Write $h=\dim_H K_{D'}$. For $0\leq s<h$, take a Frostman probability $\mu$ on $K_{D'}$ with
$$
\mu(B(x,r))\leq C_s r^s
\tag{2}
$$
for all centers and radii. One can extend a bound stated only for centers in its support and small radii to this form by doubling the radius and enlarging $C_s$. If $h=0$, instead take $s=0$ and any probability on the nonempty attractor.

Let $\pi_{D'}:(D')^{\mathbb N}\longrightarrow K_{D'}$ denote the continuous coding map. A Borel right inverse is obtained by selecting, at each length $n$, the lexicographically least word $w$ with $x\in\pi_{D'}([w])$. Each cylinder image is compact, and the choices at successive lengths are compatible because cylinder images are unions of their finitely many child images. Their diameters tend to zero. The inverse image of a cylinder under the selection is its compact image minus the finitely many earlier images at the same length, so the selection is Borel. Pushing $\mu$ forward by this selection gives a probability $\widetilde\mu$ on $(D')^{\mathbb N}$ with $(\pi_{D'})_*\widetilde\mu=\mu$.

Fix an integer $L>\max(2,M/m)$. Independently in each block of $L$ output symbols, choose one of the $L$ positions uniformly for the missing digit $z$, and fill the remaining $L-1$ positions with the next $L-1$ symbols of an old word, in their original order. Write $J(\omega,\eta)$ for the resulting word, where $\eta\in\{1,\ldots,L\}^{\mathbb N}$ is the sequence of chosen positions and $\omega\in(D')^{\mathbb N}$ is the original word. The insertion map $J$ is continuous in the product topologies. With $P$ the uniform product probability on $\eta$, define
$$
\widetilde\nu=J_*(\widetilde\mu\otimes P),\qquad
\nu=(\pi_D)_*\widetilde\nu .
$$
Thus $\nu$ is a probability on $K_D$.

Fix $B$ and an output stopping tuple $Q$, writing $n_1,\ldots,n_d$ for its coordinate lengths. Let $E_Q$ be the cylinder event of all output words giving this tuple. By the bounds on the coordinate exponents,
$$
B/M\leq n_i\leq B/m+1.
\tag{3}
$$
All coordinates of $Q$ are visible through the first $uL$ positions, with $u=\lfloor B/(ML)\rfloor$. They therefore determine the full digits over the first $u$ complete blocks. Since old words never use $z$, a full digit is $z$ precisely at an inserted position. At most one pattern of choices in the first $u$ blocks is compatible with $Q$. The event $\Omega_Q$ of such patterns has probability at most $L^{-u}$, taking it empty if no choice fits.

Now condition on an entire pattern $\eta\in\Omega_Q$, including those positions beyond the first visible blocks. In the first $n_i$ positions at most
$$
k_i\leq n_i/L+1\leq B/(mL)+1+1/L
$$
are markers. Delete the known marker positions from each coordinate word of $Q$. Every old word producing $Q$ under this pattern has these same prescribed coordinate prefixes, of lengths $n_i-k_i$. Their rectangle $R_{Q,\eta}$ contains the coded point of every such old word. Its coordinate exponents are at least
$$
B-Mk_i\ \geq\ b(B):=\left(1-\frac{M}{mL}\right)B-M(1+1/L).
\tag{4}
$$
Consequently its diameter is at most $\sqrt d\,e^{-b(B)}$ for sufficiently large $B$. The lift property and (2) give, uniformly in the pattern,
$$
\widetilde\mu\{\omega:J(\omega,\eta)\in E_Q\}
\leq \mu(R_{Q,\eta})
\leq C_s d^{s/2}e^{-s b(B)} .
$$
If no old word fits, the left-hand side is zero. This argument conditions on the entire pattern precisely so that a single coordinate symbol need not distinguish $z$ from an old digit.

The event $\{(\omega,\eta):J(\omega,\eta)\in E_Q\}$ is Borel. Integration over patterns of probability at most $L^{-u}$ now yields
$$
\begin{aligned}
\widetilde\nu(E_Q)
&\leq C_s d^{s/2} e^{-s b(B)} L^{-u}\\
&\leq C_{s,L}\exp\left[-B\left(s\left(1-\frac{M}{mL}\right)
+\frac{\log L}{ML}\right)\right].
\end{aligned}
\tag{5}
$$
Every code that projects into a given Euclidean ball of radius $e^{-B}$ has a stopping rectangle meeting that ball. There are at most $C$ such rectangles by the geometric estimate, so summing (5) over their symbolic events proves
$$
\nu(B(x,e^{-B}))\leq C C_{s,L}
(e^{-B})^{\,s(1-M/(mL))+\log L/(ML)}.
\tag{6}
$$
This is a ball estimate for every sufficiently large real $B$, including points with multiple codings: (5) controls symbolic stopping events, not the mass of closed geometric rectangles.

By the mass distribution principle, $\dim_H K_D\geq s(1-M/(mL))+\log L/(ML)$. Taking $s\uparrow h$ with $L$ fixed (or $s=0$ for $h=0$) gives
$$
\dim_H K_D\geq h+\frac{\log L/M-hM/m}{L}.
\tag{7}
$$
Choose $L>\max(2,M/m,\exp(dM^2/m))$. Since $h\leq d$, the last summand is strictly positive, indeed bounded below by
$$
\eta_H=\frac{\log L/M-dM/m}{L}>0.
$$
The first asserted inequality follows.


## Box dimension: a finite insertion

For large real $B>0$, let $L=\lfloor B/M\rfloor$ and $k=\lfloor\varepsilon L\rfloor$ with $0<\varepsilon<1/2$. Every old stopping tuple has coordinate lengths $n_i\geq L$. Choose one infinite word realizing each old tuple. Insert exactly $k$ copies of $z$ into the prefix of its first $L$ digits, requiring that the final symbol of the resulting length-$L+k$ prefix is the $L$th old digit. The remaining tail of the word is unchanged. For each old tuple there are exactly $\binom{L+k-1}{k}$ choices.

Set $B'=B+kM$. For each coordinate, the first $n_i+k-1$ new symbols consist of the first $n_i-1$ old ones and all $k$ insertions. Their exponent sum is strictly less than $B+kM$; the stipulation about the last old digit makes this true also when $n_i=L$. Hence the new stop in every coordinate has length at least $n_i+k$.

All $d$ new coordinate stopping words determine the full first $L+k$ digits. They reveal the inserted positions, since exactly those full digits equal $z$. Delete these positions from each coordinate word and truncate it at the first exponent crossing of $B$. This reconstructs the original stopping tuple, as well as the chosen pattern. The insertion is therefore an injection, even when individual coordinates of $z$ coincide with those of old digits. In particular,
$$
C_D(B+kM)\geq C_{D'}(B)\binom{L+k-1}{k}.
\tag{8}
$$
For $k\geq1$, the binomial coefficient equals $\prod_{j=0}^{k-1}(L+j)/(j+1)$, which is at least $(L/k)^k\geq (1/\varepsilon)^k$. Since $k/B\to\varepsilon/M$ and $(B+kM)/B\to1+\varepsilon$, (1) and (8) imply for either box dimension $s'$ of $K_{D'}$ that the corresponding box dimension of $K_D$ is at least
$$
\frac{s'+(\varepsilon/M)\log(1/\varepsilon)}{1+\varepsilon}.
\tag{9}
$$
For the upper dimension, use a subsequence realizing the old upper limit. For the lower dimension, take every integer $B=j$: the resulting scales $j+M\lfloor\varepsilon\lfloor j/M\rfloor\rfloor$ increase to infinity with bounded gaps, since consecutive values of $\lfloor j/M\rfloor$ differ by at most $1+1/M$. Monotonicity of $N_D(e^{-t})$ and the estimate $\log N_D(e^{-t})=O(t)$ extend the lower bound to all intermediate real scales; the old lower limit can likewise be taken at integers. The comparison (1) has only a bounded logarithmic error. Taking $\log(1/\varepsilon)>dM$ makes (9) strictly larger than $s'$.

For existence of the common box dimension we use Kolossváry [Kolossváry (2023), Definition 3.1 and Theorem 3.3](https://arxiv.org/pdf/2205.01043v3#page=10). The coordinate disjoint-open-interval condition implies his separation of principal projections: projected maps either coincide or have disjoint open images, since some coordinate symbol differs. There is also a face-avoidance condition in his Eq. (1.1). For each $E=D,D'$ separately, first drop any coordinate in which $E$ uses only one map. This coordinate is constant on $K_E$ at the map's fixed point, so the projection onto the remaining coordinates is isometric, and distinct digits remain distinct as maps. If no coordinate remains the attractor is a singleton. In each remaining coordinate at least two used intervals have disjoint interiors; for each given endpoint at most one touches it, so some used map avoids the corresponding face by a positive distance. Thus the hypotheses of Theorem 3.3 apply to the reduced system, with any strictly positive probability vector on its digits. The known box dimension exists, and (9) proves its strict decrease.

Finally, an iterate of a fixed length replaces the coordinate alphabets by words of that length, with disjoint open interval images by the first differing symbol. The full words in $D$ give an injectively indexed digit set in the product of these new coordinate alphabets. The attractor of the full iterate is unchanged; every nonempty proper sub-IFS is again a proper digit subset. This proves the iterated claim.


## Context

The argument addresses the actual Hausdorff and box dimensions of arbitrary fixed slicing systems. Earlier strict monotonicity results for affinity dimension and almost every choice of appropriate self-affine parameters [Käenmäki and Morris (2018)](https://arxiv.org/abs/1609.07360); [Käenmäki and Li (2017)](https://arxiv.org/pdf/1611.00496v2#page=2) do not in themselves give both inequalities for all such deterministic placements.

The original question invokes Das and Simmons [Das and Simmons (2017)](https://arxiv.org/abs/1604.08166v3) concerning pseudo-Bernoulli variational principles in dimension at least three. Their correction [Das and Simmons (2025), correction, p. 1141](https://doi.org/10.1007/s00222-025-01395-0) specifies that the upper bound in Eq. (3.2) of their Theorem 3.3, and hence Theorems 2.9 and 2.11, remain conjectural; the other direction and specified subsequent results are unaffected. More recently Barral and Brunet [Barral and Brunet (2025), Definition 1.4, Theorem 1.6 and Remark 1.8](https://arxiv.org/pdf/2505.11721v3#page=9) established variational principles in the good-sponges class, using a broader family of inhomogeneous Mandelbrot measures which includes deterministic inhomogeneous Bernoulli measures. Their Remark 1.8 leaves the exponentially continuous periodic subclass open. The direct insertion proof above uses none of these variational principles. In particular it does not settle the corrected periodic variational question. Kolossváry's box-dimension formula and existence theorem are also antecedents; the new counting proof concerns strict monotonicity, not the existence or formula themselves.

Related work on connected components includes Zhang and Huang [Zhang and Huang (2022), Proposition 4.3](https://arxiv.org/pdf/2011.10929v2#page=7) and Zhang and Yang [Zhang and Yang (2024), Remark 1.3](https://arxiv.org/pdf/2302.12934v1#page=4), which use the original Zhang–Xu results about trivial points; their results count components under their respective hypotheses. As an immediate consequence of the present Hausdorff inequality, the inclusion in Zhang and Xu's Theorem 1.3 bounds the Hausdorff dimension of the connected part strictly below that of the full sponge when the stated trivial-point hypothesis applies: the inclusion is in a countable union of similarity images of a smaller attractor, and Hausdorff dimension is countably stable. If the connected part is empty and the full dimension is positive, the strict bound is immediate. The same countable-union argument does not give a box-dimension conclusion, and none is asserted here.

## AI Usage

OpenAI Dot developed the proof and examined the literature. During development, an AI reviewer identified that the earlier variational approach depended on a withdrawn theorem direction and proposed a direct Frostman insertion argument. Another OpenAI Dot researcher independently developed the same approach, which underlies the present proof.

## AI Reviewers

A separate OpenAI Dot researcher checked the revised proof, exact original question and related literature within the stated scope. No formalization or human review is claimed.
