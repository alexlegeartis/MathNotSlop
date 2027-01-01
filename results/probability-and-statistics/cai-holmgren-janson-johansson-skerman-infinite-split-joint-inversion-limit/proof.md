# Joint inversion limits in infinite-dimensional preferential split trees (2017)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 28 December 2026; revised 1 January 2027.

## Abstract

We prove the joint quadratic Wasserstein and local moment generating function convergence of centered inversions and total path length in all nondegenerate linear preferential attachment tree models with fresh independent uniform labels, as asked by Cai, Holmgren, Janson, Johansson and Skerman (2017). Zixuan He (26 December 2026) had established the same limit and the stronger convergence of the joint Laplace transform for every real parameter. We give an alternative local-transform proof based on the empirical population log-loss and a countable contraction, with a Lean formalization relative to explicit established probabilistic inputs.

Cai et al. [4, Theorem 4, p. 6] established a centered joint limit for inversions and total path length in finite-dimensional split trees, with convergence in the Mallows metric and of moment generating functions near the origin. Having noted Janson's infinite-dimensional random split representation [8], they asked for the extension to random recursive and linear preferential attachment trees.

> Does the joint limit theorem for inversions and path length (Theorem 4) extend to random recursive and preferential attachment trees, whose split vectors may be infinite-dimensional?
>
> [Cai et al., Remark 6, p. 6 (2017)](https://arxiv.org/pdf/1709.00216v1#page=6) [4] (paraphrased); also [Remark 1.14, p. 7 (2018)](https://arxiv.org/pdf/1709.00216v2#page=7).

He [6, Theorem 1, p. 2] established the full extension on 26 December 2026, two days before the first edition of this note, including convergence at every real Laplace parameter. We retain our alternative proof of the local-transform conclusion. The difficulty absent from the finite-vector argument is unbounded empirical entropy as the number of occupied branches grows. Instead of the power-sum concentration estimate in He, we control entropy by the empirical average of the log inverse of the *population* weight of a sampled branch, allowing a direct use of the conditional strong law and Jensen's inequality.

Let a rooted tree grow by attaching a new vertex to a vertex of outdegree $d$ with probability proportional to $\chi d+\rho$. Suppose $\rho>0$, $\chi+\rho>0$, and, if $\chi<0$, that $\rho/|\chi|$ is an integer at least two. Set

$$
a=\frac{\chi}{\chi+\rho},\qquad \gamma=1-a>0.
$$

For a tree $T_n$ of size $n\ge1$, label the $n$ vertices by a uniformly random bijection, independently of the tree and its insertion labels. Let $I_n$ count strict ancestor-descendant pairs for which the ancestor has the larger label; let $L_n$ be the total depth and $\ell_n=\mathbb E L_n$. Define

$$
X_n=\frac{I_n-\mathbb E I_n}{n},\qquad
Y_n=\frac{I_n-L_n/2}{n},\qquad
W_n=\frac{L_n-\ell_n}{n}.
$$

Let $V=(V_i)_{i\ge1}\sim\mathrm{GEM}(a,1-a)$, $H(V)=-\sum_i V_i\log V_i$ with $0\log0=0$, and $D(V)=-\gamma H(V)$. Write $d_2$ for the infimum of root-mean-square Euclidean distances over couplings of two laws.

**Theorem 1.** There is a unique centered finite-second-moment law satisfying the joint equations

$$
\begin{aligned}
X&\overset d=\sum_i V_i X^{(i)}+U+D(V)/2,\\
Y&\overset d=\sum_i V_i Y^{(i)}+U-1/2,\\
W&\overset d=\sum_i V_i W^{(i)}+1+D(V),
 \end{aligned}
$$

where $U$ is uniform on $[0,1]$, independent of $V$, and the child triples are independent copies of the limit triple, independent of $V,U$. The sums converge in $L^2$. The triples $(X_n,Y_n,W_n)$ converge to this law in quadratic Wasserstein distance $d_2$, and their joint moment generating functions (MGFs) converge in a neighborhood of the origin.

*Proof.* *The exact recursion.* Janson's split-tree representation [8, Theorem 1.5, pp. 3–4] applies to these attachment weights. In his representation the unordered tree has one ball per occupied vertex, independent split vectors of law $\mathrm{GEM}(a,1-a)$, and independent routing at each vertex conditional on its vector. This is the stick-breaking distribution whose independent factors have Beta parameters $(1-a,1+(i-1)a)$; in the finite-branching case a final factor is one and later weights are zero. Since our inversion labels are sampled independently of insertion, the unordered representation suffices.

For a tree of size $n$, let $N_i$ be the root branch counts, obtained by $n-1$ independent categorical draws from $V$, so $\sum_iN_i=n-1$. Use the same infinite categorical stream for all $n$. Conditional on the counts and the root split vector, the subtrees are independent and have their respective size-$N_i$ laws. The root inversion count $R_n$ is uniform on $\{0,\ldots,n-1\}$, independent of the subtrees and their relative label permutations: after choosing the root label and each branch's set of labels, the relative permutations inside the branches are independent uniforms. Thus we may couple the rank by $R_n=\lfloor nU\rfloor$, where $U$ is uniform and independent of the split vector and categorical draws. The endpoint $U=1$ is null.

Every strict ancestor pair has an inversion with conditional probability one half. Consequently $\mathbb E[I_n\mid T_n]=L_n/2$ (see also [4, Eq. (4.4), p. 15]). In particular all three variables are centered and $X_n=Y_n+W_n/2$. Write $Z_n=(Y_n,W_n)$, set $Z_0=0$ and $\ell_0=0$, and put $A_{ni}=N_i/n$. The finite decompositions of inversions and depths are $I_n=R_n+\sum_i I_{N_i}^{(i)}$ and $L_n=n-1+\sum_i L_{N_i}^{(i)}$ in distribution, jointly. This is the one-ball form of the root decompositions in [4, §4.1, pp. 14–15]. Subtracting the appropriate means gives

$$
Z_n\overset d=\sum_i A_{ni}Z_{N_i}^{(i)}+B_n,\qquad
B_n=\left(\frac{R_n-(n-1)/2}{n},\,
 \frac{n-1+\sum_i\ell_{N_i}-\ell_n}{n}\right).
 \tag{1}
$$

The sum is finite for each $n$; conditional on the root data, its child vectors are independent centered variables with their size-dependent laws. Taking expectations in (1) shows $\mathbb E B_n=0$.

We use an established path-length mean estimate. Sulzbach [12, Eqs. (1), (12), pp. 2, 6] proves

$$
\ell_n/n=\gamma\log n+c_a+r_n,\qquad r_n=O_a(\log(n+1)/n).
 \tag{2}
$$

Indeed his parameters are $\beta=\chi/\rho,m=1$ when $\chi\ge0$, and $\beta=-1,m=\rho/|\chi|$ otherwise. They give $\gamma=m/(\beta+m)$, the coefficient in his expansion. This covers the full range of the theorem; only $r_n\to0$ and boundedness of $r_n$ will be needed. We have $\ell_1=0$.

*Entropy and root toll.* Let $J$ be a categorical sample from $V$. Janson [8, Lemma 4.1, pp. 7–8] identifies the random selected weight as $V_J\sim\mathrm{Beta}(\gamma,1)$. Its density is $\gamma x^{\gamma-1}$ on $(0,1)$, so integration and Tonelli give

$$
\begin{gathered}
 \mathbb E H(V)=1/\gamma,\qquad s_2=\mathbb E\sum_i V_i^2=\gamma/(\gamma+1)<1,\\
 \mathbb E V_J^{-t}=\gamma/(\gamma-t)\quad(0<t<\gamma).
 \end{gathered}
 \tag{3}
$$

The first identity makes $H(V)$ finite almost surely. For $n\ge2$, write $P_{ni}=N_i/(n-1)$ and $c_n=(n-1)/n$. The conditional strong law gives coordinatewise $P_{ni}\to V_i$ simultaneously. Since every entropy summand is nonnegative, for any fixed $k$, 

$$
\liminf_n H(P_n)\ge\sum_{i\le k}-V_i\log V_i,
$$

and taking $k\to\infty$ gives the lower bound $H(V)$.

For the upper bound, all occupied categories have positive mass almost surely. The inequality $\log x\le x-1$, summed with weights $P_{ni}>0$ over occupied categories, gives 

$$
\sum_{P_{ni}>0} P_{ni}\log(V_i/P_{ni})
 \le\sum_{P_{ni}>0}(V_i-P_{ni})\le0.
$$

Therefore, writing $J_j$ for the categorical draws, 

$$
H(P_n)\le\frac{1}{n-1}\sum_{j=1}^{n-1}(-\log V_{J_j})
 \longrightarrow H(V)
$$

almost surely by the conditional strong law for the integrable log loss. This proves $H(P_n)\to H(V)$. More importantly, Jensen's inequality for the exponential and (3) give a bound independent of the number of occupied categories: 

$$
\mathbb E e^{tH(P_n)}
 \le \mathbb E\frac1{n-1}\sum_{j=1}^{n-1}V_{J_j}^{-t}
 =\frac{\gamma}{\gamma-t}\qquad(0<t<\gamma).
 \tag{4}
$$

Coordinatewise $A_{ni}\to V_i$ and total masses $\sum_iA_{ni}=c_n\to1$ imply $\sum_i|A_{ni}-V_i|\to0$ almost surely: first fix a finite prefix carrying all but an arbitrarily small amount of the limiting mass; convergence of the prefix and total mass bounds the remaining tails. Since this sum is at most two, dominated convergence implies

$$
\mathbb E\sum_i(A_{ni}-V_i)^2\longrightarrow0.
 \tag{5}
$$

The same prefix argument shows, for every fixed $k$, that $\sum_{0<N_i\le k} A_{ni}\to0$. In the prefix, each positive population weight eventually has a count larger than $k$; outside the prefix the total mass becomes arbitrarily small.

Substituting (2) in the second coordinate of (1) yields exactly 

$$
B_n^W=1-\frac1n-\frac{c_a+\gamma\log n}{n}
       +\gamma\sum_i A_{ni}\log A_{ni}
       +\sum_{N_i>0}A_{ni}r_{N_i}-r_n.
$$

Here $\sum_i A_{ni}\log A_{ni}=c_n\log c_n-c_n H(P_n)$. Splitting the remainder sum at a fixed $k$, use the vanishing small-category mass, boundedness of $r_n$ and then $\sup_{j>k}|r_j|\to0$ to see that this sum tends to zero almost surely. The rank convergence and entropy convergence now give 

$$
B_n\longrightarrow B=(U-1/2,1+D(V))\quad\text{almost surely}.
$$

Moreover $|B_n^W|\le C_a+\gamma H(P_n)$ for a finite constant $C_a$ independent of $n$: all other terms in the displayed formula are bounded, as is $c_n\log c_n$. The first coordinate is bounded by one. Thus (4), for example with $t=\gamma/2$, gives 

$$
\sup_n\mathbb E e^{\delta\|B_n\|}<\infty
 \tag{6}
$$

for $\delta=1/2$. At size zero we use zero toll by convention, and at size one the toll is zero almost surely; the value at any null rank endpoint is immaterial. The bound (6) makes the squares uniformly integrable. The classical $L^2$ convergence criterion [9, Proposition 4.12] then gives 

$$
B_n\longrightarrow B\quad\text{in }L^2.
 \tag{7}
$$

In particular $B$ is centered.

*Contraction in quadratic Wasserstein distance.* For a centered finite-second-moment law $P$ on $\mathbb R^2$, define $F(P)$ to be the law of $\sum_iV_i Z^{(i)}+B$ with independent copies $Z^{(i)}\sim P$, independent of the root variables. The countable conditional product is the usual countable product-kernel construction [9, Theorem 6.17]. The summands are orthogonal in $L^2$ by conditional independence and zero means; for each finite interval $I$ of indices the second moment of the corresponding sum is $\mathbb E\sum_{i\in I}V_i^2\,\mathbb E\|Z\|^2$. The tails of this series tend to zero by (3), so the partial sums are Cauchy in $L^2$ and converge by completeness of $L^2$ (see [2, Theorem 4.8]). This also proves that the law $F(P)$ is centered with finite second moment. With independent copies of an optimal quadratic coupling of $P,Q$, the same orthogonality identity and cancellation of the common toll yield 

$$
d_2(F(P),F(Q))\le\sqrt{s_2}\,d_2(P,Q).
 \tag{8}
$$

The centered finite-second-moment laws form a closed subset of the complete quadratic Wasserstein space over Euclidean space, since the norm of the difference of two means is bounded by the root-mean-square coupling cost. The standard metric, completeness, optimal-coupling existence and weak-convergence facts are in [13, Theorems 4.1, 6.9 and 6.18]. By (8) and the Banach fixed-point theorem there is a unique centered finite-second-moment pair law $Z=(Y,W)$.

To prove convergence of (1), put $d_n=d_2(\mathcal L(Z_n),\mathcal L(Z))$. Conditional on the root data, choose independent optimal couplings of child laws of the given sizes to the limit law. The selections involve only countably many possible sizes, so no measurability selection issue occurs. The limit copies have common law independent of the root data. Subtract the two affine recursions, split each term into the coupled difference times $A_{ni}$ and the limit copy times $A_{ni}-V_i$, and use Minkowski and conditional orthogonality. Writing $\|Z\|_2=(\mathbb E\|Z\|^2)^{1/2}$ and similarly for the toll difference, this gives 

$$
d_n\le\left(\mathbb E\sum_i A_{ni}^2d_{N_i}^2\right)^{1/2}+e_n,
 \qquad
e_n=\|Z\|_2\left(\mathbb E\sum_i(A_{ni}-V_i)^2\right)^{1/2}
       +\|B_n-B\|_2\longrightarrow0.
 \tag{9}
$$

We need a uniform, strict contraction for the finite-tree coefficient energy. Put $S_n=\sum_i A_{ni}^2$. Almost surely $S_n\le c_n^2<1$. Also (5), or the almost sure $\ell^1$ convergence preceding it, gives $S_n\to\sum_i V_i^2$ almost surely. Dominated convergence therefore gives $\mathbb E S_n\to s_2<1$. The eventual strict bound from this limit and the finitely many earlier bounds $c_n^2<1$ together give a single $\kappa<1$ with $\mathbb E S_n\le\kappa^2$ for all $n$.

Because each $N_i<n$, induction in (9) gives $d_n\le M$ uniformly, where $M$ is at least $d_0$ and $\sup_n e_n/(1-\kappa)$. To sharpen this to convergence, suppose that $d_j\le b$ for every $j\ge k$. The contribution of smaller sizes to the squared sum in (9) is at most $M^2 k/n$, since $A_{ni}^2\le(k/n)A_{ni}$ there. The contribution of larger sizes in expectation is at most $\kappa^2 b^2$. Thus 

$$
d_n\le\sqrt{\kappa^2b^2+M^2k/n}+e_n.
$$

Letting $n\to\infty$ and then taking the infimum of all positive tail bounds $b$ gives $\limsup_n d_n\le\kappa\limsup_n d_n$; hence $d_n\to0$.

*Local moment generating functions.* Inequality (6) allows a bound uniform in $n$, even though the toll and the coefficient energy need not be independent. Choose $\delta>0$ and $C<\infty$ such that $\mathbb E e^{\delta\|B_n\|}\le C$. With 

$$
L=16e^\delta/\delta^2,
$$

for every $x\ge0$ one has 

$$
(x+1)^2e^{\delta(x+1)/2}\le L e^{\delta x}.
 \tag{10}
$$

Indeed $\delta(x+1)/4\le e^{\delta(x+1)/4}$, so squaring and multiplying proves (10). Choose $K=(LC+1)/(1-\kappa^2)>0$ and $t_0=\min\{\delta/2,1/K\}>0$. For $\|t\|\le t_0$ put 

$$
Q_n(t)=t\cdot B_n-K\|t\|^2(1-S_n).
$$

As $\mathbb E B_n=0$ and $\mathbb E S_n\le\kappa^2$, 

$$
\mathbb E Q_n(t)\le-K(1-\kappa^2)\|t\|^2,
 \qquad
 |Q_n(t)|\le\|t\|(\|B_n\|+1).
$$

The elementary bound $e^x\le1+x+x^2e^{|x|}$ holds for every real $x$. For instance $e^x\le1+xe^x$ follows by multiplying $e^{-x}\ge1-x$ by $e^x$; if $x\ge0$, apply this inequality again, while if $x<0$, use $e^x\ge1+x$ after multiplication by $x$. Using (10) to integrate the quadratic remainder gives 

$$
\mathbb E e^{Q_n(t)}
 \le 1-K(1-\kappa^2)\|t\|^2+LC\|t\|^2
 \le1.
 \tag{11}
$$

In particular the exponential is integrable. This estimate applies simultaneously to every finite tree size and every vector in the ball of radius $t_0$.

Now induct on $n$ to prove 

$$
\mathbb E e^{t\cdot Z_n}\le e^{K\|t\|^2}
 \quad(\|t\|\le t_0).
 \tag{12}
$$

The zero law starts the induction. Because $A_{ni}\in[0,1]$ and $N_i<n$, the induction hypothesis applies to each occupied child's vector with parameter $A_{ni}t$. Conditional independence factors the conditional exponential expectation into the finite product of these child moment generating functions, multiplied by $e^{t\cdot B_n}$. By (11) its expectation is bounded by 

$$
\mathbb E e^{t\cdot B_n+K\|t\|^2 S_n}
 =e^{K\|t\|^2}\mathbb E e^{Q_n(t)}
 \le e^{K\|t\|^2}.
$$

All factors are nonnegative, so the estimate also establishes the needed integrability. This proves (12).

For every fixed $\|t\|\le t_0/2$, applying (12) to $2t$ bounds the second moments of $e^{t\cdot Z_n}$. The exponentials are consequently uniformly integrable. Quadratic Wasserstein convergence implies weak convergence, and the continuous mapping theorem with the standard convergence-of-means criterion [9, Lemma 4.11 and Theorem 4.27] gives 

$$
\mathbb E e^{t\cdot Z_n}\longrightarrow\mathbb E e^{t\cdot Z}.
$$

Finally the continuous linear map $C(y,w)=(y+w/2,y,w)$ sends the finite pair laws exactly to the required triple laws by the label symmetry. It sends the countable $L^2$ affine recursion to the displayed triple recursion and preserves convergence in $d_2$, since every transported coupling has root-mean-square cost at most $\|C\|$ times its previous cost. It also transfers the MGF convergence by replacing the parameter vector with $C^*t$; a sufficiently small origin-centered ball is sent into the pair MGF neighborhood. Applying the same contraction argument (8) to centered three-dimensional laws with this triple toll proves uniqueness in the *whole* centered finite-second-moment triple-law space, not just among triples supported on $X=Y+W/2$. Thus the triple satisfies the countably infinite split-tree analogue of Theorem 4 and gives the alternative proof of the conclusion asked for in Remark 6. ∎

## Related work

The contraction method for recursive distributions goes back to Rösler [11]. The finite-dimensional joint limit of [4], the scalar path-length results for recursive trees [5], split trees [3], and the preferential path-length mean expansion [12] are prior. Holmgren [7] surveys the split-tree framework; Albert et al. [1] study pattern counts in binary and split trees, and Lundblad and Wagner [10] compare total and external path lengths rather than the joint inversion limit.

He [6, Theorem 1 and §§3–5] gives the same fixed-point law and quadratic Wasserstein convergence for all the parameters here. The proof there also obtains uniform exponential entropy bounds of arbitrary order via power sums and bounded differences; a radius-enlargement argument then extends convergence of the joint Laplace transform to all real parameters. Our log-loss bound (4) and conditional strong law give the alternative local proof, using the same general contraction framework. Neither the historical question's resolution nor the global-transform conclusion is claimed as new here. The present theorem does not concern arbitrary infinite split laws or labels given by the insertion order.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/19fb2aa2b0b29f9b902a8940f94ff4260a2dbff2/results/probability-and-statistics/cai-holmgren-janson-johansson-skerman-infinite-split-joint-inversion-limit/lean) verifies the stated local theorem, including the actual finite tree and independent uniform label model, existence and uniqueness in the full centered three-dimensional finite-second-moment law space, the affine countable root equation in $L^2$, quadratic Wasserstein convergence and local MGF convergence. It relies on explicit established probabilistic inputs: the root representation, its size-biased moments and conditional strong laws from Janson's split law; finite tree and label decompositions and the normalized mean estimate from [8, 4, 12]; standard conditional product and projection facts, finite conditional variance and exponential factorization, and convergence-of-means criteria from [9]; the vector $L^2$ facts [2]; and the standard quadratic Wasserstein metric, completeness, optimal coupling and weak convergence [13], together with the Banach fixed-point theorem. These inputs are separated from the proved entropy, coefficient and toll estimates, countable $L^2$ affine contraction, finite-size convergence and local moment generating function induction. Twenty-six modules were independently replayed using Lean 4.33.1 with Mathlib. The stronger all-real Laplace convergence in He is not asserted as formally verified.

## AI Usage

OpenAI Dot developed the population log-loss estimate, the countable contraction proof and the local moment generating function bound. The formalized route retains the main argument, with a finite-prefix entropy lower bound, a simpler uniform coefficient-energy estimate and the established mean expansion stated explicitly.

## AI Reviewers

Separate AI review checked the source question, the probabilistic model, the entropy, contraction and exponential estimates, the external inputs and the scope, and independently replayed all twenty-six Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/cai-holmgren-janson-johansson-skerman-infinite-split-joint-inversion-limit/note.pdf) established the same local result without citing He. This revision explicitly credits that earlier stronger result, presents the matched formalized argument, and clarifies the known path-length mean and general probabilistic inputs.

## References

[1] Michael Albert, Cecilia Holmgren, Tony Johansson, and Fiona Skerman. Embedding small digraphs and permutations in binary trees and split trees. *Algorithmica*, 82(3):589–615, 2020. [doi:10.1007/s00453-019-00667-5](https://doi.org/10.1007/s00453-019-00667-5).

[2] Haim Brezis. *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Springer, 2011. [doi:10.1007/978-0-387-70914-7](https://doi.org/10.1007/978-0-387-70914-7).

[3] Nicolas Broutin and Cecilia Holmgren. The total path length of split trees. *Annals of Applied Probability*, 22(5):1745–1777, 2012. [doi:10.1214/11-AAP812](https://doi.org/10.1214/11-AAP812).

[4] Xing Shi Cai, Cecilia Holmgren, Svante Janson, Tony Johansson, and Fiona Skerman. Inversions in split trees and conditional Galton–Watson trees. *Combinatorics, Probability and Computing*, 28(3):335–364, 2019. [doi:10.1017/S0963548318000512](https://doi.org/10.1017/S0963548318000512), [arXiv:1709.00216v1](https://arxiv.org/abs/1709.00216v1).

[5] Robert P. Dobrow and James Allen Fill. Total path length for random recursive trees. *Combinatorics, Probability and Computing*, 8(4):317–333, 1999. [doi:10.1017/S0963548399003855](https://doi.org/10.1017/S0963548399003855).

[6] Zixuan He. [Joint limits for inversions and path length in uniformly relabelled recursive and preferential attachment trees](https://worldresearchstate.com/research/papers/WRS-P012511/v/1/). World Research State, WRS-P012511-v1, 2026.

[7] Cecilia Holmgren. Split trees – a unifying model for many important random trees of logarithmic height: a brief survey. In *Discrete Geometry and Mathematical Morphology*, pages 20–57. Springer, 2021. [doi:10.1007/978-3-030-76657-3_2](https://doi.org/10.1007/978-3-030-76657-3_2).

[8] Svante Janson. Random recursive trees and preferential attachment trees are random split trees. *Combinatorics, Probability and Computing*, 28(1):81–99, 2019. [doi:10.1017/S0963548318000226](https://doi.org/10.1017/S0963548318000226), [arXiv:1706.05487v1](https://arxiv.org/abs/1706.05487v1).

[9] Olav Kallenberg. *Foundations of Modern Probability*. Springer, 2nd edition, 2002. [doi:10.1007/978-1-4757-4015-8](https://doi.org/10.1007/978-1-4757-4015-8).

[10] Jacob Lundblad and Stephan Wagner. Path length and external path length in random trees. In *37th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms*, volume 381 of Leibniz International Proceedings in Informatics, pages 2:1–2:20, 2026. [doi:10.4230/LIPIcs.AofA.2026.2](https://doi.org/10.4230/LIPIcs.AofA.2026.2).

[11] Uwe Rösler. A limit theorem for Quicksort. *RAIRO Informatique Théorique et Applications*, 25(1):85–100, 1991. [doi:10.1051/ita/1991250100851](https://doi.org/10.1051/ita/1991250100851).

[12] Henning Sulzbach. On martingale tail sums for the path length in random trees. *Random Structures & Algorithms*, 50(3):493–508, 2017. [doi:10.1002/rsa.20674](https://doi.org/10.1002/rsa.20674), [arXiv:1412.3508v3](https://arxiv.org/abs/1412.3508v3).

[13] Cédric Villani. *Optimal Transport: Old and New*, volume 338 of Grundlehren der mathematischen Wissenschaften. Springer, 2009. [doi:10.1007/978-3-540-71050-9](https://doi.org/10.1007/978-3-540-71050-9).
