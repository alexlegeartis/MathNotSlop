# The sharp polar billiard diameter bound in every dimension (2023)

Alexey Kravatskiy

Research led by OpenAI Dot

For every convex body $K$ in Euclidean space and every center $z$, the length of a shortest closed generalized billiard trajectory in the polar $K^z$ is at least $8/\operatorname{diam}(K)$. Equality is attained when $z$ is the midpoint of a diameter. This proves the higher-dimensional lower bound posed by Tsodikovich in 2023 and extends his planar billiard-product formula to all finite dimensions. The argument combines normalized polar contacts with a covariance identity and a geodesic distance-energy bound on the arclength circle.

## Original question and theorem

Tsodikovich ([Tsodikovich 2024](https://doi.org/10.1007/s11856-024-2634-9)) introduced the billiard product of a convex body $K\subset\mathbb R^n$ (compact, convex, with nonempty interior). For $z\in\mathbb R^n$, the polar with center $z$ is
$$
 K^z=\{q\in\mathbb R^n:\langle q,x-z\rangle\le1
                  \text{ for all }x\in K\}.
$$
It may be unbounded. For a closed convex set $P$, write $\alpha(P)$ for the shortest nonconstant closed generalized Euclidean billiard length, or $+\infty$ if such a trajectory does not exist. Then the billiard product is $\beta(K)=\inf_{z\in\mathbb R^n}\alpha(K)\alpha(K^z)$.

The first version of the paper (April 2022) proves the planar formula and establishes the all-dimensional upper bound. In the revised January 2023 preprint ([Tsodikovich 2024, p. 3, Theorem 2, Remark (2)](https://doi.org/10.1007/s11856-024-2634-9)), and in the published 2024 version (pp.~431--432), the author asks whether $8/\operatorname{diam}(K)$ remains a lower bound for $\alpha(K^z)$ in arbitrary dimension. This is the second condition in that remark. The other condition, concerning shortest trajectories in constant-width bodies, is not addressed here.

We use the standard genuine reflection convention employed in the original paper's equation (2.4) and the preceding velocity law: at a bounce the difference of the incoming and outgoing unit velocities is a positive multiple of an outward supporting normal. In particular a tangential reversal along a supporting plane is not a billiard reflection. This convention agrees with the variational reflection law in ([Akopyan et al. 2016](https://arxiv.org/abs/1401.0442); [Bezdek–Bezdek 2009](https://doi.org/10.1007/s10711-009-9353-6)).

**Theorem.**
For every convex body $K\subset\mathbb R^n$, $n\ge1$, of diameter $D>0$, and every $z\in\mathbb R^n$,
$$
 \alpha(K^z)\ge\frac8D.
$$
Equality holds at every midpoint $z_0$ of a diameter of $K$. Consequently
$$
 \inf_{z\in\mathbb R^n}\alpha(K^z)=\frac8D,\qquad
 \beta(K)=\frac{8\alpha(K)}D.
$$


## Normalized contacts

Set $C=K-z$ and $P=C^\circ=K^z$. Compactness of $C$ implies that $0$ lies in the interior of $P$, even when $z\notin K$. Consider any nonconstant closed generalized billiard trajectory in $P$, with successive genuine bounce points $q_1,\ldots,q_m$ after removing redundant collinear continuations and zero-length edges. All indices are cyclic. Put
$$
 v_i=\frac{q_{i+1}-q_i}{|q_{i+1}-q_i|}.
$$
At bounce $q_i$, the reflection law gives an outward nonzero supporting normal $n_i$ and a positive scalar $a_i$ such that
$$
 v_{i-1}-v_i=a_i n_i,\qquad \sum_i a_i n_i=0.
$$
The balancing identity is classical and is used in the original paper ([Tsodikovich 2024, Eq. (2.4)](https://doi.org/10.1007/s11856-024-2634-9)).

Let $s_i=\langle n_i,q_i\rangle=h_P(n_i)>0$; it is finite since the hyperplane supports $P$ at $q_i$, and positive since $P$ contains a neighborhood of the origin. Define $x_i=n_i/s_i$. Then $x_i\in P^\circ$ and $\langle x_i,q_i\rangle=1$. The bipolar theorem gives $P^\circ=\operatorname{conv}(C\cup\{0\})$, regardless of whether $0\in C$. Write $x_i=t_i y_i$ with $y_i\in C$, $0\le t_i\le1$. Since $\langle q_i,y_i\rangle\le1$, equality at $x_i$ forces $t_i=1$. Thus $x_i\in C$ and
$$
 |x_i-x_j|\le D.
$$
Finally, the weights
$$
 \lambda_i=\frac{a_i s_i}{\sum_j a_j s_j}
$$
are positive, sum to one, and satisfy $\sum_i\lambda_i x_i=0$. In particular such an orbit cannot exist when $0\notin C$, that is, when $z\notin K$. The argument also covers $z\in\partial K$, without assuming $P$ bounded.

## An arclength-circle bound

Let $L=\sum_i |q_{i+1}-q_i|>0$ be the length of the trajectory and mark the arclength positions $t_i$ of its vertices on the circle $\mathbb R/L\mathbb Z$. Write $\delta(t_i,t_j)$ for the shorter circular distance. Since each of the two polygonal arcs joins $q_i$ and $q_j$,
$$
 |q_i-q_j|\le \delta(t_i,t_j).
$$
This does not require the trajectory to be simple.

Let $I,J$ be independent samples of the law $(\lambda_i)$. We claim
$$
 \mathbb E\delta(t_I,t_J)\le L/4.
$$
This is the circle case of the hemisphere Stolarsky principle of Bilyk, Dai and Matzke ([Bilyk–Dai–Matzke 2018, Theorem 4.1 and Corollary 4.3](https://arxiv.org/abs/1611.04420)); see also the independent antecedent of Skriganov ([Skriganov 2015](https://arxiv.org/abs/1512.00364)). For completeness, choose a half-open semicircle $H$ by choosing its initial point uniformly on the circle. The probability that $t_i,t_j$ lie on opposite sides of $H$ is $2\delta(t_i,t_j)/L$, the normalized length of the symmetric difference of their containment sets. Conditional on $H$, the probability of separation of $t_I,t_J$ is $2p_H(1-p_H)\le1/2$, where $p_H=\sum_{i:t_i\in H}\lambda_i$. Averaging proves the claim.

## Covariance and sharpness

Expanding the double sum and using $\sum_i\lambda_i x_i=0$ gives
$$
\begin{aligned}
 1&=\sum_i\lambda_i\langle x_i,q_i\rangle\\
  &=\frac12\sum_{i,j}\lambda_i\lambda_j
                  \langle x_i-x_j,q_i-q_j\rangle\\
  &\le\frac D2\sum_{i,j}\lambda_i\lambda_j|q_i-q_j|\\
  &\le\frac D2\,\mathbb E\delta(t_I,t_J)
  \le\frac{DL}{8}.
\end{aligned}
$$
Hence every relevant trajectory has length $L\ge8/D$. If none exists the lower bound is automatic by convention.

The matching upper bound is already in Tsodikovich's paper ([Tsodikovich 2024, Lemma 3.2 and Eq. (3.1)](https://doi.org/10.1007/s11856-024-2634-9)). To see it explicitly, choose $a,b\in K$ with $|a-b|=D$, put $z_0=(a+b)/2$, and $u=(a-b)/D$. The translated body $K-z_0$ contains $\pm(D/2)u$, and each of its points $x$ satisfies $|\langle u,x\rangle|\le D/2$: otherwise its distance to the opposite endpoint of the diameter would exceed $D$. Thus
$$
 q_\pm=\pm(2/D)u\in K^{z_0}.
$$
These two points attain the parallel supporting hyperplanes orthogonal to $u$, since the diameter endpoints give the inequalities $\pm\langle u,q\rangle\le 2/D$ on the polar. Their joining segment lies in the polar by convexity. Traversing it twice, with reflections in these hyperplanes, gives a genuine two-bounce billiard of length $8/D$. The lower bound forces equality, and the product formula follows by definition.

## Related results and scope

The earlier planar theorem and the all-dimensional midpoint upper bound are due to Tsodikovich ([Tsodikovich 2024](https://doi.org/10.1007/s11856-024-2634-9)). His proof of (3.2) already covers the two-bounce case in arbitrary dimension. What was missing is the lower bound for an arbitrary finite closed trajectory, addressed by the covariance argument above. In particular the proof does not rely on the number-of-bounces restriction of Bezdek and Bezdek ([Bezdek–Bezdek 2009](https://doi.org/10.1007/s10711-009-9353-6)).

The inradius lower bound of Ghomi ([Ghomi 2004](https://ghomi.math.gatech.edu/Papers/billiards.pdf)) is different; it cannot give the claimed reciprocal primal diameter in general. Artstein-Avidan and Ostrover ([Artstein-Avidan–Ostrover 2014](https://arxiv.org/abs/1111.2353v2)) study bounds for Minkowski billiards and symplectic capacities, and Akopyan, Balitskiy, Karasev and Sharipova ([Akopyan et al. 2016](https://arxiv.org/abs/1401.0442)) develop their variational approach and normal balancing. The arclength-circle energy bound is also prior; Bilyk, Dai and Matzke credit Skriganov's simultaneous hemisphere identity and recall earlier finite-point circle inequalities of Fejes Tóth. The new ingredient here is the application of the weighted distance bound to the covariance of polar contacts. The separate constant-width two-bounce conjecture in Remark (2), and hence its proposed characterization by $\beta(K)=16$, are not proved by this argument.


## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the mathematical proof, and related literature.
