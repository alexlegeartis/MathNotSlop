# Incomparable parallel exponential systems and prescribed crossings (2019)

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027.

We prove that majorization-ordered independent exponential maxima can be incomparable in star-transform order in every dimension at least three, extending the earlier negative example of Kochar and Xu (2011) and addressing the subsequent question of Arab, Hadjikyriakou and Oliveira (2019). In dimension four this incomparability persists under small equal-total perturbations with all rates distinct. We construct scaled distribution functions with any prescribed finite pattern of strict signs, and characterize when the star ordering holds for every corresponding subsystem, including arbitrary independent replications.

## The question

Let $X_\lambda$ denote the maximum of independent exponential lifetimes with rates $\lambda_i>0$, $i=1,\ldots,n$. Its distribution function on $[0,\infty)$ is

$$P_\lambda(t)=\prod_{i=1}^n(1-e^{-\lambda_i t}).$$

Use the increasing arrangement of the rates. The majorization $\lambda\prec\theta$ means that the totals agree and every proper lower-prefix sum of $\lambda$ is at least the corresponding sum of $\theta$. We call the majorization strict if both vectors are strictly increasing and every proper lower-prefix inequality is strict. The star-transform order $X_\lambda\preceq_* X_\theta$ means that

$$R(t)=\frac{P_\theta^{-1}(P_\lambda(t))}{t},\qquad t>0,$$

is nondecreasing. All these distribution functions are continuous and strictly increasing from zero to one, so the inverse is well defined on $(0,1)$.

Kochar and Xu [4, Remark 3.2 and ensuing discussion, p. 347] proposed a general majorization comparison in the stronger convex-transform order. Arab, Hadjikyriakou and Oliveira [1, arXiv v1, Remark 13, p. 7] revisited this question for systems with more than two components:

> Does $\lambda\prec\theta$ imply $X_\lambda\preceq_* X_\theta$ for independent exponential maxima?
>
> [Arab, Hadjikyriakou and Oliveira (2019), Remark 13, p. 7](https://arxiv.org/pdf/1901.03238v1#page=7) (paraphrased).

The published version [1, Remark 3.3, p. 353] mentions systems with more than three component types. However, Kochar and Xu [5, Example 3.1, pp. 279–280] had already shown a counterexample to the star-order implication itself: the rate triple $(1,2,9)$ majorizes $(1,5,6)$, but its maximum has smaller coefficient of variation, excluding the proposed order. Their Theorem 3.1 gives positive comparisons in models with only two component types. The results below extend the negative example to incomparability, robust distinct-rate examples, and arbitrarily many crossing signs, rather than claiming the first refutation. Failure of the stronger convex-transform order alone would not have sufficed.

For $c>0$, write

$$D_c(t)=P_\lambda(t)-P_\theta(ct).$$

By strict monotonicity of $P_\theta$, $D_c(t)\ge0$ is equivalent to $R(t)\ge c$. Thus $X_\lambda\preceq_*X_\theta$ holds if and only if, for every $c>0$ and $0<s\le t$, $D_c(s)\ge0$ implies $D_c(t)\ge0$. This includes the case of equality at $s$: conversely, apply the implication with $c=R(s)>0$ to conclude $R(t)\ge R(s)$. Interchanging the vectors replaces the scale by $1/c$ and the times by $cs,ct$. Consequently a strict transition from positive to negative rules out the stated order, and a strict transition from negative to positive rules out the reverse order.

## An endpoint obstruction

**Theorem 1.** For every $n\ge3$ there are vectors $\lambda\prec\theta$ whose maxima are incomparable in star-transform order. In dimension four there is a relatively open set of such equal-total pairs with strictly increasing rate vectors, strictly unequal proper prefix sums, and all eight rates distinct.

**Proof.** Write $A=\prod_i\lambda_i$, $B=\prod_i\theta_i$ and $S=\sum_i\lambda_i=\sum_i\theta_i$. Suppose that $A>B$ and, with $c=(A/B)^{1/n}$, that a rate $\lambda_i$ satisfies $\lambda_i<cb$, where $b>0$ is a lower bound for all the rates of $\theta$. We show incomparability from these two strict conditions.

The polynomial-order vanishing of the distribution functions at zero can be removed before comparing them. Set

$$f_a(t)=\frac{1-e^{-at}}{at}\quad(t\ne0),\qquad f_a(0)=1.$$

The Taylor expansion of the exponential gives $f_a'(0)=-a/2$; only this first derivative is needed. In particular, with $N_\lambda(t)=\prod_i f_{\lambda_i}(t)$, we have $N_\lambda(0)=1$ and $N_\lambda'(0)=-S/2$. For positive $t$,

$$D_c(t)=t^n G_c(t),\qquad G_c(t)=A N_\lambda(t)-c^n B N_\theta(ct).$$

The scale $c$ cancels the leading term: $G_c(0)=A-c^nB=0$. Since $c>1$ and $S>0$,

$$G_c'(0)=\frac{AS(c-1)}2>0.$$

Hence $D_c(s)>0$ at some positive (indeed all sufficiently small) $s$.

For large times, the product bounds give

$$P_\lambda(t)\le1-e^{-\lambda_i t},\qquad P_\theta(ct)\ge1-ne^{-cbt}.$$

The upper bound follows by dropping all other factors, which lie in $(0,1)$, and the lower bound follows from $\prod_j(1-u_j)\ge 1-\sum_j u_j$ for $0\le u_j\le1$. Because $cb-\lambda_i>0$, one can choose $t>s$ so that $e^{(cb-\lambda_i)t}>n$. This gives $P_\lambda(t)<P_\theta(ct)$ and rules out the forward star order.

For the reverse order, keep the positive sign at the fixed time $s$. Continuity in the scale gives a slightly larger $d>c$ with $D_d(s)>0$. Now $G_d(0)=A-d^nB<0$, and so $D_d(r)<0$ at some $0<r<s$. This is the forbidden transition for the reverse order. Thus neither comparison holds. Notice that an inverse Taylor expansion or an exact tail asymptotic is not needed.

Take $(1,3,4)\prec(1,2,5)$ for $n=3$. For any $n>3$ append $n-3$ copies of the rate $6$ to both vectors. Their totals are equal, the lower-prefix inequalities hold, and $A/B=12/10>1$ for every $n$. The least rates on both sides are $1$, so $1<c$. This proves the assertion in every dimension. The same obstruction also establishes incomparability for the earlier Kochar–Xu example itself: take $\lambda=(1,5,6)$ and $\theta=(1,2,9)$, with equal totals $12$, products $30$ and $18$, and least rates both $1$.

For the strict four-component example take

$$ (101,300,399,500)\prec(100,200,400,600).$$

Both totals are $1300$, and the proper lower-prefix pairs for $\lambda$ and $\theta$ are $(101,100)$, $(401,300)$ and $(800,700)$. The products are $A=6\,044\,850\,000$ and $B=4\,800\,000\,000$, so that

$$\frac AB>\frac54>\left(\frac{101}{100}\right)^4.$$

Thus $101<100c$ and the obstruction applies with $b=100$. All eight values are distinct. To see the asserted relative openness, the conditions on positivity, increasing rates, cross-vector inequalities and proper prefix sums are finitely many strict continuous conditions. Likewise $A>B$ and $\lambda_1^4B<\theta_1^4A$ are strict polynomial inequalities. They persist on an ambient open neighborhood of this pair. Restricting that neighborhood to the hyperplane of equal totals supplies the same obstruction for every pair in a nonempty relatively open set. $\square$

## Prescribed comparisons at separated scales

**Theorem 2.** For any integer $k\ge2$ and signs $\sigma_0,\ldots,\sigma_{k-1}\in\{-1,1\}$, there are strictly majorization-ordered vectors $\lambda\prec\theta$ of $k+1$ distinct positive integer rates each, and a single scale $c=8$, such that the sign of $D_8(t_j)$ equals $\sigma_j$ at decreasing times $t_0>\cdots>t_{k-1}>0$.

**Proof.** Index the $k+1$ rates by $i=0,\ldots,k$. We separate them geometrically so that, at each chosen time, earlier factors are near their linear approximation and later factors are near one. Set $n=k+1$, $T=128n$, and

$$\theta_i=T^{2(i+1)},\qquad t_j=T^{-2(j+1)-1}.$$

To obtain the requested cumulative comparisons, put $u_0=1$, $u_{j+1}=2^{\sigma_j}$ for $0\le j<k$, and $r_i=8u_{i+1}/u_i$ for $i<k$. Each $r_i$ is an integer between $2$ and $32$. Define

$$\lambda_i=r_i\theta_i\quad(i<k),\qquad \lambda_k=\theta_k-\sum_{i<k}(r_i-1)\theta_i.$$

The final rate balances the totals without affecting the desired early factors. More precisely, the subtracted excess is nonnegative and at most $31kT^{2k}\le T^{2(k+1)}/2=\theta_k/2$. All rates are therefore positive integers, and $\theta_i/2\le\lambda_i\le32\theta_i$ for all $i$. Since $T^2>64$, both vectors are strictly increasing. Each proper prefix of $\lambda$ strictly exceeds the corresponding prefix of $\theta$ (all its multiplier factors $r_i$ exceed one). The totals agree by construction.

To make the comparisons rigorous at this finite $T$, use

$$\frac{x}{1+x}\le1-e^{-x}\le x\qquad(x>0),$$

which follows from $e^x\ge1+x$ and $e^{-x}\ge1-x$. For a rate family $a_i$ satisfying $\theta_i/2\le a_i\le32\theta_i$, at time $t_j$ set

$$I_j(a)=\prod_{i\le j}a_i t_j.$$

This is the idealized product, replacing each later factor by one. For $i\le j$ we have $a_i t_j\le32/T\le1/(4n)$, and for $i>j$ we have $a_i t_j\ge T/2\ge4n$. The displayed scalar inequalities show that the actual factor lies between $(1-1/(4n))$ times its idealized value and that value. Multiplying these estimates and using $(1-1/(4n))^n\ge1-n/(4n)=3/4$ gives

$$\frac34 I_j(a)\le P_a(t_j)\le I_j(a).$$

The estimate applies both to $a=\lambda$ and to $a=8\theta$. The idealized ratio exactly telescopes:

$$\frac{I_j(\lambda)}{I_j(8\theta)}=\prod_{i=0}^j\frac{r_i}{8}=u_{j+1}=2^{\sigma_j}.$$

Here the denominator is positive. If $\sigma_j=1$, then $P_\lambda(t_j)\ge(3/2)I_j(8\theta)>P_{8\theta}(t_j)$. If $\sigma_j=-1$, then $P_\lambda(t_j)\le(1/2)I_j(8\theta)<P_{8\theta}(t_j)$. Since $P_{8\theta}(t)=P_\theta(8t)$, these are the required signs. $\square$

Alternating signs give as many reversals as desired. Continuity supplies at least one zero in each gap between successive sample times, and these gaps are disjoint. In particular, there can be no sign-variation bound uniform over the number of components. A pattern $+,-,+$ at three decreasing times also directly yields incomparable, strictly majorized integer-rate examples in every dimension $n\ge4$.

## When every corresponding subsystem is ordered

**Theorem 3.** Suppose $0<\lambda_1\le\cdots\le\lambda_n$ and $0<\theta_1\le\cdots\le\theta_n$. The following properties are equivalent:

1. The ratios $\theta_i/\lambda_i$ are nondecreasing.
2. The star order $X_\lambda\preceq_*X_\theta$ holds for every nonempty corresponding subsystem, allowing arbitrary finite independent replications of its chosen components.
3. The same order holds for each pair of adjacent components with one copy each.

There is no equal-total requirement in this theorem, and the criterion is not asserted necessary for a particular whole-system comparison without deletion.

**Proof.** First suppose (1). Fix any nonempty selection with replications, any scale $c>0$, and times $0<s\le t$. Write $a_i=\lambda_i$ and $b_i=c\theta_i$ for the rates in the selected system; repeated indices simply repeat terms. In the rest of this argument, the products refer to this selected list. Because the rate ratios are nondecreasing, if $b_i\le a_i$ and $a_j<b_j$, then the original index of $i$ precedes that of $j$, whence $a_i\le a_j$. Thus the intervals $[b_i,a_i]$ for positive contributions lie to the left of the intervals $[a_j,b_j]$ for negative contributions. Equality of rates causes no difficulty.

Set

$$L_t(r)=\log(1-e^{-rt}),\qquad K(t,r)=\partial_r L_t(r)=\frac{t}{e^{rt}-1}.$$

The kernel ratio $K(t,r)/K(s,r)$ is nonincreasing in $r>0$. Indeed the logarithmic derivative, multiplied by $r$, of $(e^{rs}-1)/(e^{rt}-1)$ is $B(rs)-B(rt)$, where $B(z)=z/(1-e^{-z})$. Differentiation gives

$$B'(z)=\frac{1-(1+z)e^{-z}}{(1-e^{-z})^2}\ge0$$

from $e^z\ge1+z$. Since $s\le t$, this proves the kernel-ratio monotonicity.

If no selected index satisfies $b_i\le a_i$, then $P_\lambda(s)<P_{c\theta}(s)$, so there is no nonnegative comparison to propagate. Otherwise choose the separator $q=\max\{a_i:b_i\le a_i\}$. All positive-contribution intervals lie below $q$, and all negative-contribution intervals lie above $q$. Put $h=K(t,q)/K(s,q)>0$ and consider $J(r)=L_t(r)-h L_s(r)$. Its derivative is nonnegative below $q$ and nonpositive above $q$. Hence $J(a_i)-J(b_i)\ge0$ for every selected index, with either orientation of its rate interval. Adding and using the product formula for the CDFs gives

$$\log P_\lambda(t)-\log P_{c\theta}(t)\ge h\,[\log P_\lambda(s)-\log P_{c\theta}(s)].$$

In particular $P_\lambda(s)\ge P_\theta(cs)$ implies $P_\lambda(t)\ge P_\theta(ct)$. The sign characterization proved above establishes the star order on this selected system. The selection and replications were arbitrary, giving (2).

Property (2) immediately implies (3). For the converse fix an adjacent pair. If its ratios were reversed, then the numbers $a=\lambda_i/\theta_i$ and $b=\lambda_{i+1}/\theta_{i+1}$ would satisfy $0<a<b$. Choose $c$ strictly between $a$ and $\sqrt{ab}$. The normalized difference $G_c$ of the two-component CDFs at zero has positive value

$$\lambda_i\lambda_{i+1}-c^2\theta_i\theta_{i+1}>0.$$

Thus the scaled CDF comparison is positive for sufficiently small positive times. Yet $\lambda_i<c\theta_i$, and the tail bound in the proof of Theorem 1, applied with the lower rate $\theta_i$, makes the comparison negative at sufficiently large times. This contradicts star ordering of the pair. Every adjacent ratio must therefore be in the required order, giving (1). $\square$

## Related work

The positive sufficient direction was established previously by Arab, Hadjikyriakou, Oliveira and Santos [3, Corollary 18]. Their directional condition for exponential maxima compares parameters along a positive direction $v$ and requires $v_i\lambda_j-\lambda_i v_j\le0$ for $i<j$. To see its implication here for strictly sorted rates, scale $\theta$ by a sufficiently large positive factor $b$ and set $v=b\theta-\lambda>0$ coordinatewise. The condition reduces to the ordering of the ratios in (1), and the wedge remains constant on the segment from $\lambda$ to $b\theta$. Star order is invariant under scaling, so their result gives the positive comparison. Their conference paper [2, Proposition 2(1), p. 5] also states this rate-ratio condition for independent Weibull maxima; the common shape parameter one gives the exponential case, with ties permitted. Applying the positive comparison to any selection with replications gives the sufficient half of Theorem 3. The converse comes from the adjacent-pair argument. The classical single-crossing characterization itself is recorded in [2, Theorem 1(1), p. 4]. Our argument proves it directly, including the boundary of equality. The contribution here is the stronger, explicit incomparability and crossing constructions and the characterization of deletion-stable order, not the first negative example or the positive sufficient criterion. No statement about nonmaximum order statistics is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2a6d7d23b657108e739e0a2ab7da4bf2d10bcd0c/results/probability-and-statistics/arab-hadjikyriakou-oliveira-star-order-parallel-systems/lean) uses the actual product distribution functions and their quantile functions, the nondecreasing-ratio definition of star order, and the increasing-prefix convention for majorization. The independent exponential model supplies the product formula by independence. The formal development verifies all three theorems, the relatively open four-component conclusion, the alternating-sign consequences, and the two-direction failure for the earlier Kochar–Xu example. All nineteen modules were independently replayed in Lean 4.33.1 with Mathlib; all twenty-five axiom reports contain only propext, Classical.choice and Quot.sound. No additional mathematical hypothesis is assumed in the formal theorems. [Build order](lean/README.md).

## AI Usage

OpenAI Dot developed the original arguments and the formalization. The endpoint argument now uses normalized first derivatives and strict signs rather than an inverse-quantile expansion. The crossing construction uses an explicit integer grid with finite error bounds, and the subsystem proof separates the rate intervals and compares two logarithmic kernels.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior comparisons and formal scope and independently replayed all nineteen Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/arab-hadjikyriakou-oliveira-star-order-parallel-systems/note.pdf) gave the same incomparability, crossing and subsystem results. The present revision supplies the matched formalized proofs and credits Kochar and Xu's earlier broad counterexample explicitly. The three theorems are unchanged; we also verify incomparability on Kochar and Xu's own rate triple. The earlier implication had already been refuted, and the positive ratio criterion was known.

## References

[1] I. Arab, M. Hadjikyriakou and P. E. Oliveira. On a conjecture about the comparability of parallel systems with respect to the convex transform order. *Probability and Mathematical Statistics*, 41(2):347–358, 2021. [DOI:10.37190/0208-4147.41.2.8](https://doi.org/10.37190/0208-4147.41.2.8) · [arXiv:1901.03238v1](https://arxiv.org/abs/1901.03238v1).

[2] I. Arab, M. Hadjikyriakou, P. E. Oliveira and B. Santos. [Different ordering behavior with respect to two closely related stochastic orders](https://www.eysm2021.panteion.gr/files/Proceedings_EYSM_2021.pdf#page=13). *22nd European Young Statisticians Meeting, Proceedings*, Panteion University of Social and Political Sciences, pp. 3–7, 2021.

[3] I. Arab, M. Hadjikyriakou, P. E. Oliveira and B. Santos. Star-shaped order for distributions characterized by several parameters and some applications. *Probability in the Engineering and Informational Sciences*, 37(1):49–59, 2023. [DOI:10.1017/S0269964821000449](https://doi.org/10.1017/S0269964821000449).

[4] S. Kochar and M. Xu. Comparisons of parallel systems according to the convex transform order. *Journal of Applied Probability*, 46(2):342–352, 2009. [DOI:10.1239/jap/1245676091](https://doi.org/10.1239/jap/1245676091).

[5] S. Kochar and M. Xu. On the skewness of order statistics in multiple-outlier models. *Journal of Applied Probability*, 48(1):271–284, 2011. [DOI:10.1239/jap/1300198149](https://doi.org/10.1239/jap/1300198149).
