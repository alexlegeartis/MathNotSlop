# Independence properties of affine-equivariant scatter (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## 1. Statement

In [Nordhausen–Tyler, 2014 preprint, Definition 1 p.2](https://arxiv.org/pdf/1404.0860v1#page=2) a scatter functional assigns a symmetric positive semidefinite matrix to a probability law and satisfies $S(AX+b)=AS(X)A^\top$ for each invertible square matrix $A$ and vector $b$. In Definitions 5 and 7, *joint independence* means a diagonal scatter for mutually independent coordinates, and *block independence* means that mutually independent coordinate blocks have a block diagonal scatter. A function of pair differences depends only on the distribution of $X-X'$ for an independent copy $X'$; this includes the symmetrized scatters in Definition 6. Their explicit questions on [p.8](https://arxiv.org/pdf/1404.0860v1#page=8) and [p.10](https://arxiv.org/pdf/1404.0860v1#page=10) ask whether a scatter having joint independence can fail to be a function of pair differences, and whether joint independence implies block independence. The concluding conjecture p.19 is the same family. The final publication is Biometrika 102(3), 573–588 (2015), [doi:10.1093/biomet/asv022](https://doi.org/10.1093/biomet/asv022).

**Theorem.** On the class of all full-affine-dimensional probability laws, there is a positive definite affine-equivariant scatter having the block independence property which is not determined by the law of $X-X'$; and there is a positive definite affine-equivariant scatter having the joint independence property without the block property. Dimension three is the smallest dimension for the latter distinction.

The decisive mechanism is that the third central moments of independent centered blocks do not mix the blocks, whereas those same moments can distinguish distributions having identical difference laws. We construct two scatter matrices from different contractions of this tensor, then exhibit smooth positive-density witnesses. A fallback scatter makes these constructions applicable without moment assumptions.

## 2. A scatter determined by pair differences, available without moment assumptions

Write $\mathcal P_d$ for the laws of random vectors in $\mathbb R^d$, $d\ge1$, whose supports are not contained in any affine hyperplane. This is the natural nondegenerate domain. Let $D=X-X'$ for independent identically distributed copies. For any unit vector $u$ write


$$
m=\sup_{\|u\|=1}\mathbb P(u^\top D=0),\qquad \alpha=(1+m)/2.
$$


We have $m<1$. In fact each summand is $<1$: equality implies the two independent real variables $u^\top X,u^\top X'$ coincide almost surely, hence their common distribution is concentrated at a point. This contradicts full affine dimension. The supremum is attained since $u\mapsto\mathbb P(u^\top D=0)$ is upper semicontinuous on the unit sphere: for $u_n\to u$, the pointwise upper limit of $\mathbf 1_{\{u_n^\top D=0\}}$ is bounded by $\mathbf 1_{\{u^\top D=0\}}$, and reverse Fatou gives the conclusion. Thus $\alpha\in(0,1)$.

For a nonnegative random variable $Y$, let $q_\alpha(Y)=\inf\{t\ge0:\mathbb P(Y\le t)\ge\alpha\}$, its lower quantile. It is finite and satisfies $\mathbb P(Y\le q_\alpha(Y))\ge\alpha$ by right continuity. Define a centrally symmetric convex body


$$
B(X)=\bigcap_{\|u\|=1}\{x\in\mathbb R^d:|u^\top x|\le q_\alpha(|u^\top D|)\}.
$$


It is compact and has nonempty interior. The quantiles are uniformly bounded above by $q_\alpha(\|D\|)<\infty$, hence $B(X)$ lies inside the ball of that radius (test $u=x/\|x\|$ when $x\ne0$). They are uniformly bounded away from zero: otherwise, choose unit $u_n\to u$ along a subsequence and quantiles $q_n\to0$. The pointwise upper limit of $\mathbf 1_{\{|u_n^\top D|\le q_n\}}$ is bounded by $\mathbf 1_{\{u^\top D=0\}}$, so $\alpha\le\mathbb P(u^\top D=0)\le m$, a contradiction. Thus $B(X)$ contains a positive-radius Euclidean ball. Define $S_0(X)$ to be the covariance of the uniform law on $B(X)$, which is finite and strictly positive definite.

For any nonsingular $A$, the supremum defining $m$ (and hence $\alpha$) is invariant under $D\mapsto AD$, because $A^\top u$ ranges up to nonzero scaling through all directions. Projection quantiles are positively homogeneous in their direction. Consequently the inequalities in the definition of $B$ can be taken over every nonzero $u$, giving


$$
B(AX+b)=A B(X).
$$


The pushforward of a uniform law on a full-dimensional convex body under $A$ is uniform on the image (constant Jacobian). Therefore $S_0(AX+b)=AS_0(X)A^\top$, proving affine equivariance and exact positive definiteness.

Finally, if $X$ has independent blocks, so does $D$, and every block of $D$ is symmetric about zero because the copies can be exchanged. Each transformation that independently changes the sign of one entire block preserves the law of $D$, so preserves $B(X)$, since the latter is a function only of this law and its defining half-space bounds. Thus it preserves the uniform law on $B(X)$ and its covariance. Changing one block sign changes the sign of every off-diagonal cross-block entry; they must all be zero. In particular $S_0$ has the block and the joint independence properties on all of $\mathcal P_d$. This is a convenient reference scatter to use when moments do not exist; the general idea of using the differenced law for block independence is the source's known Corollary 1, not a new independence implication.

## 3. Whitened tensor notation and the first two scatter functionals

Suppose $X\in\mathcal P_d$ has finite third absolute moment $\mathbb E\|X\|^3<\infty$. Let $\mu=\mathbb E X$, $\Sigma=\operatorname{Cov}(X)$ (strictly positive definite, by full affine dimension) and let $Z=\Sigma^{-1/2}(X-\mu)$ using the symmetric positive definite square root. Thus $\mathbb E Z=0$, $\operatorname{Cov}(Z)=I_d$. Define the symmetric third-moment tensor (equal to the third cumulant tensor of $Z$),


$$
T_{ijk}=\mathbb E(Z_i Z_j Z_k),\qquad 1\le i,j,k\le d,
$$


its trace vector $v$, and two symmetric contractions $M,N$ by


$$
v_i=\sum_{j=1}^d T_{ijj},\quad
 M_{ij}=\sum_{k,l=1}^d T_{ikl}T_{jkl},\quad
 N_{ij}=\sum_{k=1}^d T_{ijk}v_k .
$$


The matrix $M$ is a Gram matrix (of the rows of the tensor arranged as a $d\times d^2$ matrix), so $M$ is positive semidefinite. Put $w=(M-N)v$, a vector in $\mathbb R^d$. Define


$$
S_1(X)=\Sigma^{1/2}(I_d+M)\Sigma^{1/2},\qquad
 S_2(X)=\Sigma^{1/2}\big(I_d+\|w\|^2vv^\top\big)\Sigma^{1/2}.
$$


If the third absolute moment is infinite, use $S_1(X)=S_2(X)=S_0(X)$ from §2. The condition on moments is invariant under nonsingular affine transformations because the transformation and its inverse are bounded linear maps up to a finite translation. Both functionals are defined on every full-affine-dimensional law and take strictly positive definite values.

We check affine equivariance on the finite-moment case. For $Y=AX+b$ its centered, whitened vector has law $OZ$ where


$$
O=(A\Sigma A^\top)^{-1/2}A\Sigma^{1/2};
 \qquad OO^\top=I_d .
$$


Under this orthogonal transformation the tensor has entries $\sum_{a,b,c}O_{ia}O_{jb}O_{kc}T_{abc}$. Orthogonality in the summed indices proves successively that $v\mapsto Ov$, $M\mapsto OMO^\top$, $N\mapsto ONO^\top$, $w\mapsto Ow$. For the first vector contraction, for example, summation over $j$ in $\sum_{abc}O_{ia}O_{jb}O_{jc}T_{abc}$ gives $\sum_a O_{ia}v_a$; the other contractions use the same identity $\sum_j O_{jb}O_{jc}=\mathbf1_{b=c}$. Both matrices inside the parentheses in $S_1,S_2$ consequently transform by $O(\cdot)O^\top$. Since $(A\Sigma A^\top)^{1/2}O=A\Sigma^{1/2}$, this proves $S_i(Y)=AS_i(X)A^\top$. The infinite-moment case follows from §2, because both distributions then fall into it.

If $X$ has mutually independent blocks, $\Sigma$ and $\Sigma^{1/2}$ are block diagonal, so the whitened blocks of $Z$ are independent and centered. Every tensor entry with indices from more than one block vanishes: at least one of the block factors contains only a single centered coordinate. For indices $i,j$ in different blocks, every product in $M_{ij}$ vanishes, and $N_{ij}=0$ as well. Hence $M,N$ are block diagonal. This establishes that $S_1$ has the block independence property, before considering $S_0$ which already has it.

When all coordinates of $X$ are independent, the tensor $T$ is diagonal in the stronger sense that its entries vanish except $T_{iii}$. Then $v_i=T_{iii}$ and $M=N=\operatorname{diag}(v_1^2,\ldots,v_d^2)$, so $w=0$. Thus $S_2(X)=\Sigma$ is positive diagonal. This proves the joint independence property (including the infinite-moment fallback case).

## 4. A scatter with block independence which is not a function of pair differences

Take $d=2$. Let $E$ be a unit exponential variable, $G$ a standard normal independent of $E$, $A=E-1+G$, and let $B$ be independent with the same law as $A$. Let $H$ be an independent standard normal. Consider the two laws of $X_+=(A+B,H)$ and $X_-=(A-B,H)$. These random vectors are centered, have identical covariance $\Sigma=\operatorname{diag}(4,1)$, and possess everywhere positive smooth densities (Gaussian convolutions) and finite moments of all integer orders.

The distributions of $X_+-X_+'$ and $X_--X_-'$ for independent copies are identical. Indeed after writing the first coordinates as $A-A'+B-B'$ and $A-A'-(B-B')$, the law is the same since $B-B'$ is symmetric and independent of $A-A'$, and the other coordinates have the same independent law in each case.

On the other hand, because $A$ is centered with variance two and third moment two (the normal contributes zero and the cross terms vanish), $A+B$ has third moment four and $A-B$ has third moment zero. Their whitened third moments are respectively $4/2^3=1/2$ and zero. The normal coordinate contributes zero and all mixed third moments vanish. Thus $M(X_+)=\operatorname{diag}(1/4,0)$, while $M(X_-)=0$, giving


$$
S_1(X_+)=\operatorname{diag}(5,1),\qquad
 S_1(X_-)=\operatorname{diag}(4,1).
$$


These even differ up to multiplication by a scalar. A functional determined only by the distribution of $X-X'$ cannot distinguish these two laws; $S_1$ does. In particular there is no underlying $V$ for which $S_1(X)=V(X-X')$ for every $X$. This answers original question 1 affirmatively as an existence question and refutes the more general conjecture of §8 about both joint and block independence.

## 5. Joint independence does not imply block independence; dimension three suffices

Let $U$ be uniform on $[-\sqrt3,\sqrt3]$ and define


$$
V=(U^2-1)/(2/\sqrt5).
$$


Then $(U,V)$ is centered with covariance $I_2$: $\mathbb E U^2=1$, $\mathbb E U^4=9/5$, $\mathbb E U^3=0$. Its third tensor has only two types of nonzero entries, $T_{112}=T_{121}=T_{211}=a_0$ and $T_{222}=b_0$, with


$$
a_0=\mathbb E U^2 V=2/\sqrt5,\qquad
 b_0=\mathbb E V^3=2\sqrt5/7.
$$


Indeed $\mathbb E(U^2-1)^3=27/7-27/5+2=16/35$, and division by $(2/\sqrt5)^3$ gives $b_0$. All odd powers of $U$ integrate to zero by symmetry. Add an independent two-dimensional standard normal $G$ and divide $(U,V)+G$ by $\sqrt 2$. Call the resulting block $Z_B$. It has covariance $I_2$, smooth everywhere positive density, and the same tensor form with $a=a_0/(2\sqrt2)$, $b=b_0/(2\sqrt2)$, because independent centered Gaussian additions do not change the unscaled third moment tensor. In particular $a>b>0$.

Choose an independent third coordinate $C=(E-1+G')/\sqrt2$ with $E$ unit exponential, $G'$ standard normal, independent; then $C$ is centered, has variance one and third moment $c=2/(2\sqrt2)>0$. The full vector $X=(Z_B,C)$ has covariance $I_3$ and two independent blocks of sizes 2 and 1. The mixed tensor entries across these blocks vanish.

Directly in the two-dimensional block, $v_B=(0,a+b)^\top$. The two tensor slices indexed by their first coordinate are the matrices $\begin{pmatrix}0&a\\a&0\end{pmatrix}$, $\begin{pmatrix}a&0\\0&b\end{pmatrix}$. Thus


$$
M_B=\operatorname{diag}(2a^2,a^2+b^2),\quad
 N_B=\operatorname{diag}(a(a+b),b(a+b)),\quad
 M_B-N_B=a(a-b)I_2 .
$$


In the independent one-dimensional block, $v_3=c$, $M_{33}=N_{33}=c^2$. Therefore


$$
v=(0,a+b,c)^\top,\qquad w=(0,a(a-b)(a+b),0)^\top .
$$


The second and third coordinates of $S_2(X)$, which are in different independent blocks, have the strictly positive cross entry


$$
(S_2(X))_{23}=\|w\|^2(a+b)c>0.
$$


This violates block independence, despite the joint independence property proved in §3. In dimensions one and two every nontrivial independent-block partition is a partition into singletons; hence joint independence automatically gives the block property there. The counterexample dimension three is minimal. The negative implication was asserted without proof in Miettinen et al. (2016), as discussed in §7; no novelty of the bare negative assertion is claimed. This explicit smooth positive-definite scatter construction and minimal-dimension witness supply a proof.

## 6. Companion: a nonproportional scatter with coordinatewise independence

The source's stronger property concerns continuous vectors with finite second moments, not necessarily all coordinates independent. Construct a third scatter on that full nondegenerate finite-second-moment domain as follows. If $d=1$ or the fourth absolute moment is infinite, set $S_3(X)=\Sigma$. For $d\ge2$ and finite fourth absolute moment use the preceding whitened quantities, and for all orthonormal pairs $u,v\in\mathbb R^d$ define the nonnegative invariant scalar


$$
\Delta(X)=
 \min_{\|u\|=\|v\|=1,\ u^\top v=0}
 \left[\operatorname{Cov}\big((u^\top Z)^2,(v^\top Z)^2\big)\right]^2 ,
 \qquad
 S_3(X)=\Sigma^{1/2}(I_d+\Delta(X) M)\Sigma^{1/2}.
$$


The minimum exists by compactness of the orthonormal-pair domain and continuity of the polynomial in $u,v$ given by the finite second and fourth moments. It is preserved by $Z\mapsto OZ$, since orthogonal maps permute the frame set. Thus the same whitening calculation as in §3 proves affine equivariance, and $S_3$ is strictly positive definite because $\Delta\ge0$, $M$ positive semidefinite. The fallback covariance respects both properties on all the remaining nondegenerate finite-second-moment laws. If a total affine-equivariant scatter on $\mathcal P_d$ is desired, use $S_0(X)$ for infinite-second-moment laws, without making the Lemma 1 property assertion outside its own finite-second-moment scope.

If two distinct coordinates $X_i,X_j$ are independent, then $\Sigma_{ij}=0$. Because $X-\mu=\Sigma^{1/2}Z$, their standardized versions are $u^\top Z,v^\top Z$ with $u=\Sigma^{1/2}e_i/\sqrt{\Sigma_{ii}}$, $v=\Sigma^{1/2}e_j/\sqrt{\Sigma_{jj}}$. These vectors have unit norms and inner product zero. The projections are independent, so their squared values have zero covariance whenever the fourth moments exist. Therefore $\Delta(X)=0$, and $S_3(X)=\Sigma$ has the required zero entry. If the fourth moment is infinite the conclusion holds immediately by the definition $S_3=\Sigma$. This proves the precise Lemma 1 property for every nondegenerate finite-second-moment law (not merely finite fourth moments).

It remains to show that $S_3$ need not be proportional to covariance. In dimension two let $Y=(Y_1,Y_2)$ have independent coordinates


$$
Y_1=(E-1+G)/\sqrt2,\qquad Y_2=H,
$$


with $E,G,H$ as in §4. Both are centered with variance one; $Y_1$ has third moment $2/(2\sqrt2)>0$ and excess fourth moment $6/4>0$, and the normal $Y_2$ has both zero. Take an independent positive variable $W$ with $W^2=1/2$ or $3/2$, each with probability $1/2$, so $\mathbb E W^2=1$, $\mathbb E W^4=5/4$. Put $X=WY$. It has covariance $I_2$, smooth everywhere positive density, and finite moments of all integer orders.

For every orthonormal $u,v$, independence and centering of $Y$ give by expansion


$$
\mathbb E[(u^\top Y)^2(v^\top Y)^2]
 =\|u\|^2\|v\|^2+2(u^\top v)^2
    +\sum_{j=1}^{2} (\mathbb E Y_j^4-3)u_j^2v_j^2
 \ge 1 .
$$


Here the terms with an index appearing only once vanish, and the remaining terms have either two pairs of equal indices or all four indices equal, yielding the formula. Thus for $X$ (already whitened), the covariance of the squared projections is at least $5/4-1=1/4$. Taking the coordinate axes gives equality, because $Y_1,Y_2$ are independent, so $\Delta(X)=1/16>0$. The only nonzero third tensor entry is $T_{111}=(\mathbb E W^3)\mathbb E Y_1^3>0$; indeed the others vanish by independence, centering and the normal symmetry. Consequently $M=\operatorname{diag}(T_{111}^2,0)$, and


$$
S_3(X)=\operatorname{diag}(1+T_{111}^2/16,1)
$$


is not proportional to $I_2=\Sigma$. This gives a nonproportional companion to the literal covariance-uniqueness conjecture. The literal statement is already refuted by scalar multiples and by Virta's nonconstant affine-invariant scalar multiplier. No second historical resolution is counted, and no claim of useful robustness or preserved additive structure is made.


## 7. Prior work and scope

The standard tensor operations in the proof are not new: see [De Lathauwer, De Moor and Vandewalle (2000), pp.132–133](https://www.math.ucdavis.edu/~saito/data/tensor/lathauwer-etal_intro-to-ICA.pdf), [Loperfido (2013)](https://doi.org/10.1016/j.spl.2012.08.032) for the third-cumulant Gram matrix, and [Loperfido (2021), Theorem 2](https://doi.org/10.3390/sym13101817) for the trace vector. [Oja, Sirkiä and Eriksson (2006)](https://doi.org/10.17713/ajs.v35i2%263.364) established the joint property for symmetrized scatter, and Nordhausen–Tyler Corollary 1 establishes the block property.

[Miettinen, Nordhausen, Taskinen and Tyler (2016), p.153](https://doi.org/10.1007/978-81-322-3643-6_8) already assert the negative converse joint-to-block, without an explicit construction in the relevant passage. The exact pair-difference question is reposed by [Virta (2018), p.8](https://arxiv.org/pdf/1810.01147v1#page=8). [Heinonen–Virta (2025 preprint), p.3](https://arxiv.org/pdf/2502.04046v3#page=3) and [Nordhausen et al. (2026), §2](https://doi.org/10.1007/s11634-026-00694-5) describe the conjectural state of joint-independent scatter beyond symmetrizations. [Virta (2016)](https://doi.org/10.1016/j.spl.2015.12.006) concerns the more restricted radial one-step M class. The [revised Virta covariance characterization (2026), Example 1 p.6](https://arxiv.org/pdf/1810.01147v2#page=6) explicitly gives affine-invariant scalar multiples of covariance, already enough to invalidate the literal third uniqueness conjecture; §6 here goes further only as a companion.

Both linked questions about joint and block independence are resolved by the explicit constructions above. The nonproportional covariance example is a companion to a literal uniqueness question with an earlier elementary negative answer. The constructions satisfy the original nonsingular square affine equivariance and do not claim robustness, convolution additivity, or full affine equivariance under rectangular maps. On the nondegenerate domain the scatter matrices are positive definite. The covariance fallback on rank-deficient finite-second-moment laws preserves the companion property.

## AI Usage

OpenAI Dot developed the constructions, proofs, and manuscript.

## AI Reviewers

Two independent OpenAI Dot research agents reviewed the frozen proof and source, including a blinded second review. All mathematical constructions were confirmed. Prior-work corrections identified by the reviews are credited above. No formal proof-assistant verification or absolute priority is asserted.
