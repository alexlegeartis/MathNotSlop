# A direct probabilistic proof of exponential–atom closure for the continuous Derrida–Retaux model (2018)

## Historical question and mechanism

[Hu–Mallein–Pain, 2018 v1 p. 45](https://arxiv.org/pdf/1811.08749v1#page=45), Question 6.9, repeated in [v2 p. 46](https://arxiv.org/pdf/1811.08749v2#page=46), asks for a probabilistic proof of preservation of the exponential–atom family, already established using the differential equation. Their Yule tree painting construct assigns nonnegative masses to terminal individuals and adds at branches, subtracting edge lengths with truncation at zero. We divide this finite tree into equally spaced slabs, replace all merges and losses in each slab by a single aggregate-then-truncate operation, and control the actual error. The approximate law has independent geometric aggregation and exponentially memoryless subtraction. This gives a direct coupling proof without solving a differential equation.

## Full direct probabilistic argument

Define \(\mathcal E=\{p\delta_0+(1-p)\operatorname{Exp}(\lambda):0\le p\le1,\lambda>0\}\). We prove that every initial \(\mu_0\in\mathcal E\) remains in \(\mathcal E\) at every \(t\ge0\), with no analytic evolution equation. In fact for *arbitrary* nonnegative finite leaf marks, the approximation below has a deterministic error depending only on the finite Yule tree, independent of leaf values.

### 1. Two elementary distribution-preserving operations

For \(X\sim p\delta_0+(1-p)\operatorname{Exp}(\lambda)\) and \(h\ge0\), the map \(X\mapsto(X-h)_+\) gives
\[
  \Pr((X-h)_+>0)=(1-p)e^{-\lambda h};
\]
conditional on positivity the resulting law is exponential of rate \(\lambda\), by memorylessness. This includes \(p=1\) (identically zero).

Let \(K\) be independent geometric on \(\{1,2,\ldots\}\) with success \(q\in(0,1]\), i.e. \(\Pr(K=k)=q(1-q)^{k-1}\), and \(X_i\) iid with the law above. In the sum \(\sum_{i=1}^K X_i\), the number \(J\) of nonzero terms conditionally on \(K\) is binomial \((K,1-p)\). Its pgf is
\[
 \mathbb E z^J=\frac{q[p+(1-p)z]}{1-(1-q)[p+(1-p)z]}.
\]
Thus \(\Pr(J=0)=qp/[1-(1-q)p]\). Conditional on \(J>0\), if that event has positive probability, \(J\) is geometric on the positive integers with parameter
\[
  \theta=\frac q{1-(1-q)p}.
\]
Indeed the denominator is \([1-(1-q)p](1-(1-\theta)z)\), and comparing coefficients of positive degree proves the assertion. Given \(J\), the contributing positive values are independent \(\operatorname{Exp}(\lambda)\); selection of positive marks and the stop index are independent of their positive magnitudes. The sum of a positive-geometric(\(\theta\)) number of independent rate-\(\lambda\) exponentials is exponential of rate \(\theta\lambda\): interpret the summands as successive interarrival times of a Poisson process of rate \(\lambda\) and stop at its first independent Bernoulli(\(\theta\)) marked event, equivalently a thinned Poisson process. It follows that
\[
 \sum_{i=1}^K X_i \sim p'\delta_0+(1-p')\operatorname{Exp}(\lambda'),\quad
 p'=\frac{qp}{1-(1-q)p},\quad
 \lambda'=\frac{\lambda q}{1-(1-q)p}.
\]
This known geometric-sum preservation property is exactly Fact 2.9 of Alsmeyer–Hu–Mallein (2025 v1, repeated 2026 v2) under the notation \(\rho=1-p\). Fact 2.10 there gives random truncation preservation including deterministic h. We provide the elementary memorylessness argument for self-containedness; no new claim for these operations.

### 2. Yule skeleton approximants

Fix t>0 and n, let h=t/n. Use the same binary rate-one Yule tree truncated at height t and the same iid nonnegative finite leaf marks as the real painting. With probability one, there are finitely many vertices below t, no splits at any of the finitely many deterministic grid times, and exactly \(N(t)\) leaves at t. These properties hold simultaneously for the countable grids used below. The classical Yule pure-birth process is nonexplosive, and starting from one individual its population after h has geometric law on positive integers with \(q=e^{-h}\) (solve the elementary forward equations \(p_1'=-p_1,\ p_k'=(k-1)p_{k-1}-kp_k\), giving \(p_k(h)=e^{-h}(1-e^{-h})^{k-1}\)). Its mean is \(e^t\) at t. Branch independence and lifetime memorylessness imply that each individual at a deterministic grid time has an independent Yule descendant subtree during the next slab of length h.

Define a collapsed-slab painting backwards from the same leaf marks. From time \(jh\) to \((j-1)h\), for each individual u alive at \((j-1)h\), combine the current marks \(x_1,\ldots,x_k\) of all its descendant individuals at time jh using the single rule
\[
  A_h(x_1,\ldots,x_k)=\bigl(x_1+\cdots+x_k-h\bigr)_+.
\]
Thus all within-slab branches are first collapsed into a sum, then a single length h is subtracted. Independent subtrees imply by induction backwards that the law of each collapsed individual after m slabs is obtained by m iterations of the independent-geometric-sum map at \(q=e^{-h}\), followed by deterministic truncation by h. More explicitly, conditioning on the tree up to a deterministic grid level, different descendant subtrees from that level are independent with the same residual law by exponential lifetime memorylessness, and their terminal iid marks are independent. In each slab, after conditioning on its offspring counts, the marks computed from future slabs on these descendants are independent of the given slab. Therefore the distributional update is exact. Starting with \(\mu_0\in\mathcal E\), each collapsed root law belongs to \(\mathcal E\) by section 1.

### 3. Uniform pathwise error, independent of marks

For a fixed realized slab subtree of height h with k terminal individuals, let \(P(x_1,\ldots,x_k)\) be its actual tree-painting mass at the beginning, and L its total edge length. Since the subtree has at least one path of length h and at most k alive lineages at each time in the slab,
\[
   h\le L\le kh .
\]
For nonnegative input masses put \(S=\sum x_i\). All internal operations merge or subtract an edge duration up to exhaustion, so total removed mass is at most L. Thus \(P(x)\ge (S-L)_+\). This original mass-loss bound is already used by the source in Lemma 6.1 and Proposition 6.3. We claim
\[
  P(x)\le (S-h)_+=A_h(x).
\]
Proof is by induction on the slab's finite number of branch vertices. With no branch equality holds. If the first split is after a duration d, both child subtrees have common height \(r=h-d\). By induction their masses are at most \((S_1-r)_+\) and \((S_2-r)_+\), where \(S_1+S_2=S\). For nonnegative \(S_i,r\), \((S_1-r)_++(S_2-r)_+\le(S-r)_+\): if neither exceeds r the left is zero, if one exceeds r this is immediate, and if both exceed r the left is \(S-2r\). Subtracting d with positive part then gives at most \(((S-r)_+-d)_+=(S-h)_+\), as asserted.

Consequently
\[
  0\le A_h(x)-P(x)\le (S-h)_+-(S-L)_+\le L-h\le h(k-1).
\]
Both \(A_h\) and \(P\) are nondecreasing functions of each input plus 1-Lipschitz in the sum norm on the input vector, since addition and positive-part truncation have these properties and no leaf is repeated. Thus the local deterministic errors propagate up the grid by at most their sum. In detail let \(e_j(u)\) be the collapsed minus true mass at grid level j on lineage u. At terminal level n it is zero. At an earlier u, the true slab input vector a and collapsed vector b satisfy componentwise \(b_i\ge a_i\) by induction; then
\[
 0\le e_{j-1}(u)=A_h(b)-P(a)
  =[A_h(b)-A_h(a)]+[A_h(a)-P(a)]
 \le\sum_i e_j(u_i)+h(k_u-1).
\]
Every descendant has one parent at the previous level. Summing over parents and then across slabs telescopes \(\sum_{j=1}^n\sum_{u\in\mathcal N_{(j-1)h}}(k_u-1)=\sum_{j=1}^n[N(jh)-N((j-1)h)]=N(t)-1\). This proves the claimed pathwise error:
\[
 0\le X_t^{[n]}-X_t^{\mathrm{true}}\le \frac{t}{n}(N(t)-1). \tag{*}
\]
It holds for every deterministic leaf-mark vector on each finite realization and therefore for every iid initial probability law on finite nonnegative numbers. As \(n\to\infty\), on the same tree and same leaves, the root masses converge almost surely, and the difference has expectation at most \(t(e^t-1)/n\). This is a coupling bound independent of mark moments. If the initial distribution has finite mean, both root laws have finite means by domination by the sum of the \(N(t)\) marks, and the one-Wasserstein distance is bounded by the same quantity.

### 4. Close the distribution family without any PDE

For the initial \(\mathcal E\)-law with rate \(\lambda_0>0\), after a geometric sum at \(q=e^{-h}\), the new rate satisfies \(\lambda q\le\lambda'\le\lambda\), because \(q\le1-(1-q)p\le1\); the deterministic truncation does not change it. Even in the trivial zero-atom case we can select a rate satisfying the same inequality. After n iterations the resulting rate belongs to \([\lambda_0e^{-t},\lambda_0]\). The mass of the zero atom belongs to [0,1]. These two parameters are in a fixed compact set independent of n, so select a convergent subsequence. The corresponding mixture laws converge weakly to a member of \(\mathcal E\) by elementary continuity of exponential laws in the positive rate and of the mixture weight; alternatively their Laplace transforms make this explicit. But (*) gives almost sure convergence to the true root mark, hence its law is exactly that limit member. Since t is arbitrary and t=0 trivial, the claimed invariance is proved.

This proof conditions on a fixed finite time horizon and does not claim coupled pathwise convergence simultaneously in t. It uses no solution of the nonlinear PDE, no prior theorem of continuous closure, and no martingale problem or analytic scaling limit. It is a direct probabilistic answer using the Yule tree that already defines the source's model. As a secondary fact (*) gives fixed-time quantitative coupling for any finite nonnegative leaf marks, and finite-first-moment W1 estimate.


## Related Work

The source already proves closure via the PDE and uses the root mass-loss estimate in Lemma 6.1 and Proposition 6.3. [Alsmeyer–Hu–Mallein (2025), v1 pp. 10–11](https://arxiv.org/pdf/2502.02991v1#page=11) and [2026 v2 p. 11](https://arxiv.org/pdf/2502.02991v2#page=11), Facts 2.9–2.10, already establish the exact geometric aggregation and truncation identities for their generalized discrete-time model. [Li and Zhang (2024), Theorems 2.7–2.8](https://arxiv.org/pdf/2411.12189v2#page=13), give a general analytical scaling limit for fixed additional-offspring law and Bernoulli renewal, using integral equations, uniqueness and Gronwall; their other paper treats the integer-valued geometric-offspring recursion. The new ingredient here is the exact pathwise connection via the geometric Yule skeleton, the upper sibling-truncation inequality and the telescoping mesh error. This answers the earlier request for a direct proof method, not discovery of the already-known invariant distribution family or the general scaling limit.

Research led by OpenAI Dot. Independent mathematical, source and scoped-priority review by OpenAI Dot. No human or proof-assistant verification claimed.
