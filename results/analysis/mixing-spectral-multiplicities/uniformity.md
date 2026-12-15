# Uniformity in the transport argument

This checks [Lemmas 4 and 5 and Proposition 6](solution.md#4-transport-of-action-and-correlation-tests). Throughout, the list of pairs of bounded centered test functions is finite. The assertion uniform in *all* integer lags is about their integrated correlations. It is not a claim that the entire label process has a law close in total variation to a Bernoulli process.

## Quantifiers

| Step | Index set | Required control |
| --- | --- | --- |
| Ordinary action and cocycle tests | A finite list of group elements, including the central generator | Large common-center probability; no control on the action at arbitrarily many group elements. |
| Initial mixing transformation | All lags outside a finite interval | All tested correlations are small. Choose the interval before either transport. |
| Choice of the finite box | The ordinary tests and lags in that interval | The proportion of overlap with the translated box, relative to the union, is near one. Outside the interval only the bounds zero and one are needed. |
| Integer speeds | All lags | At any one lag, at most one of the equally weighted components can have spurious identifications. Its index can depend on the lag. |
| Labels on the mixing source | At most twice the size of the box many query sites, at arbitrary integer times | One fixed measurable label function per component, with total variation error uniform in the locations of the sites. Labels at distinct phases of the same time use different bits. |
| Finite discretization | Only displacements in the box, but uniformly in the lag | The two displacements are both in the box. No long cocycle is discretized by multiplying one-step approximations. The already accumulated source multiplier acts by an isometry. |
| Measure correction | A single exceptional set; all lags | At any fixed lag the chance that either endpoint needs correction is at most twice its measure, by invariance. |
| Open spectral test | One finite approximation, in the ordinary topology | Choose witnesses on the transported mixture. Keep just this ordinary open condition on returning to the mixing space. |
| Second transport | All lags | Compare with the actual intermediate correlations, not their limit. The intermediate system need not mix. |

## Direct check at distant lags

Write $s$ for the central generator and $F$ for the finite box. Fix a lag $k$. The formal center lists are $F$ and $s^{-k}F$. With independent continuous priorities, the least priority on the union is uniformly placed. The chosen centers agree if and only if that least priority belongs to the intersection. Its probability is therefore

$$
p_k=\frac{|F\cap s^{-k}F|}{|F\cup s^{-k}F|}.
$$

For disjoint lists this is zero. In particular, if the first coordinates of $F$ lie in an interval of length $d$, then $p_k=0$ for every $|k|>d$. For a shared center with displacement $\gamma$ at the first point the second displacement is $s^k\gamma$. With $y_0,j_0$ the target sample and Haar adjustment stored at the center $z$, one obtains

$$
\begin{aligned}
 Q'_{s^k}(x)q(a'_{s^k}x)
 &=Q'_{s^k}(x)Q'_{s^k\gamma}(z)^{-1} j_0 Q_{s^k\gamma}(y_0)\\
 &=Q'_\gamma(z)^{-1}j_0 Q_\gamma(y_0)Q_{s^k}(a_\gamma y_0).
\end{aligned}
$$

This uses the central compatibility (3), not a full auxiliary-group cocycle in the larger fiber. Conditional on distinct centers, two independent Haar variables remove even deterministic correlations of the source fibers. Centered tests give zero in this case.

Let $A_k,B_k,C_k$ denote the target, intermediate, and final coefficients for one pair of tests. Let $p_k,q_k$ be the two overlap ratios, which may come from different boxes. If the two uniform errors are less than $\eta$, then

$$
 |C_k-A_k|
 \le |C_k-q_kB_k|+q_k|B_k-p_k A_k|+(1-q_k p_k)|A_k|
 \le 2\eta+(1-q_k p_k)|A_k|.
$$

On the target tail $|A_k|<t/4$, for tolerance $t>0$, this is below $t$ if $\eta<t/4$. On the finite interval where both overlap ratios exceed $1-\eta$, the error is bounded by $2\eta(1+\|f\|_2\|g\|_2)$. Thus the same choice of sufficiently small $\eta$ works for every lag. In particular the gap between the selected finite interval and the diameter of either box needs no additional hypothesis.

For the finite mixture the spurious-overlap cost at lag $k$ is at most $2\|f\|_\infty\|g\|_\infty/L$. This is an estimate on a supremum of integrals, **not** an integral of a pointwise supremum. Taking the union over all lags of the exceptional components would lose the bound.

## Where higher-order mixing enters

The source $C$ is the mixing rank-one transformation in [Ryzhikov, §4](https://arxiv.org/pdf/1107.4745#page=6). Its mixing of all orders follows from [Ryzhikov’s rank-one theorem](https://doi.org/10.1070/SM1993v075n02ABEH003391) and passes to its positive powers.

1. In (2) of Lemma 4, ordinary mixing rules out a fixed signed product relation: the resulting sign process would be periodic. For the **uniform** bound over patterns of up to $m$ queries, factorization of all separated clusters uses higher-order mixing.
2. In the delayed products of Lemma 4 the number of separated clusters can be as large as the number of expanded sign factors. It is finite only after fixing the requested precision and the block size. The second factorization therefore also uses mixing of all orders.
3. The Bernoulli return uses exact independence of its auxiliary labels, conditional on all relative fiber coordinates. This is built into the product construction; it does not follow just from pairwise mixing.
4. Only ordinary two-point mixing is imposed on the target and obtained in the final theorem. No inference of higher-order mixing for the output is made.

For related work on almost-independent sets, see [Bashtanov, p. 5](https://arxiv.org/pdf/1203.6430#page=5). Lemma 4 here supplies a whole vector of bits at each query time.
