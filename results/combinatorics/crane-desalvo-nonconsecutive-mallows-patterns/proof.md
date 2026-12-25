# Exact probabilities for nonconsecutive Mallows patterns (2015)

## The historical question

In Section 3.5 of (Crane and DeSalvo 2018, 9) (2015 preprint, 2018 article), the authors observe that the usual consecutive homogeneity of a Mallows permutation does not extend to arbitrary marked positions. They write:

> *"We know of no general formula for computing the probability that a given pattern appears in non-consecutive locations of a Mallows permutation."*
>
> [Original question, 2015](https://arxiv.org/pdf/1509.07941v4#page=9)

They ask for such a formula to extend their quantitative bounds.

## The gap matrix

For $n\ge m\ge1$, let $\pi$ have Mallows law $\Pr(\pi)=q^{\mathrm{inv}(\pi)}/[n]_q!$, $q>0$, with $[r]_q!=\prod_{i=1}^r(1+q+\cdots+q^{i-1})$. In particular $[0]_q!=1$ and the formula includes $q=1$. Fix marked positions $i_1<\cdots<i_m$ and a pattern $\tau\in S_m$, with $\tau_a$ the rank at the $a$-th marked position. Define the gap sizes $$g_0=i_1-1,\quad g_j=i_{j+1}-i_j-1\ (1\le j<m),\quad g_m=n-i_m .$$ Sum over nonnegative integer matrices $B=(B_{jc})_{0\le j,c\le m}$ having row sums $g_j$, and put $b_c=\sum_jB_{jc}$. Here column $c$ counts unmarked values with exactly $c$ marked values smaller than them. For a fixed $B$ the ordered marked values $v_a$ are uniquely determined by $v_a=a+\sum_{c=0}^{a-1}b_c$, and $\pi(i_a)=v_{\tau_a}$. Put $$\begin{aligned}
 E(B)={}&\mathrm{inv}(\tau)+\sum_{\substack{j<k\\c>d}}B_{jc}B_{kd}\\
 &+\sum_{j,c}B_{jc}\bigl(
  \#\{a\le j:\tau_a>c\}+\#\{a>j:\tau_a\le c\}\bigr).
 \end{aligned}$$

::: theorem
**Theorem 1**. *The required probability is $$\boxed{\frac1{[n]_q!}\sum_{\substack{B\ge0\\\sum_c B_{jc}=g_j}}
 q^{E(B)}
 \prod_{j=0}^m\frac{[g_j]_q!}{\prod_{c=0}^m[B_{jc}]_q!}
 \prod_{c=0}^m[b_c]_q!.}$$*
:::

::: proof
*Proof.* The marked inversions contribute $\mathrm{inv}(\tau)$. Inversions between unmarked values in different gaps and different categories contribute the first sum; crossings between marked and unmarked values contribute the second. Within each gap, the categorical word has the prescribed category counts and its inversion generating function is the displayed Gaussian multinomial. For completeness this follows by inserting the largest category in any previous word, counting the number of smaller letters to its right via the Gaussian binomial recurrence, and iterating. After all categorical words are fixed, the $b_c$ distinct values in each category may be assigned to their slots in any order, and same-category inversions hence contribute $[b_c]_q!$ independently. Each permutation with the given pattern occurs exactly once, by its gap matrix, categorical words and category permutations. Division by $[n]_q!$ proves the formula. ◻
:::

The summands are all nonnegative. There are $\prod_j\binom{g_j+m}{m}\le(n+1)^{m(m+1)}$ matrices, so for fixed $m$ the finite arithmetic computation is polynomial in $n$, without enumerating $n!$ permutations.

## Joint probabilities and Poisson approximation

For any collection of pattern events, take the union of their marked positions and sum the formula over all rank permutations on this union compatible with every event. In particular all joint probabilities of pairs are computable. For any partition of the positions into consecutive intervals, condition on the sets of values assigned to those intervals. Inter-interval inversion counts then depend only on the value sets, so the relative orders in the intervals are independent Mallows permutations, with conditional laws not depending on those sets. This proves independence of those relative orders unconditionally. For a pattern event indexed by $I$, use as its dependency neighborhood $N_I$ all position sets whose closed spans intersect the span of $I$, including $I$ itself. Events outside that neighborhood are jointly functions only of the relative orders to the left and right of the span of $I$; they are therefore jointly independent of the central event. Let $p_I=\Pr(A_I)$, $\lambda=\sum_I p_I$. For $Z=\sum_I1_{A_I}$, the standard Arratia--Goldstein--Gordon bound (Arratia, Goldstein, and Gordon 1989) gives $$\begin{aligned}
 d_{\rm TV}(Z,\mathrm{Poi}(\lambda))&\le
 2\min(1,\lambda^{-1})(b_1+b_2),\\
 b_1&=\sum_I\sum_{J\in N_I}p_Ip_J,\\
 b_2&=\sum_I\sum_{J\in N_I\setminus\{I\}}\Pr(A_I\cap A_J).
 \end{aligned}$$ If $\lambda=0$ the count is zero almost surely. Every term on the right is given by the preceding finite formula. This is a systematic extension of the quantitative Poisson calculation to arbitrary position sets, though the bound can be weak when many spans overlap.

## Related work

The Mallows probability law (Mallows 1957), consecutive homogeneity and Chen--Stein framework (Crane and DeSalvo 2018; Arratia, Goldstein, and Gordon 1989) are classical. The new ingredient is the complete arbitrary-position formula and its joint-event use. It does not claim a sharp limiting threshold for all classical patterns; such asymptotic questions are separate.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including the bijection of gap matrices and ranked values, inversion decomposition, joint probability sum and span independence. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-agg .csl-entry}
Arratia, Richard, Larry Goldstein, and Louis Gordon. 1989. "[Two moments suffice for Poisson approximations: the Chen--Stein method]{.nocase}." *Annals of Probability* 17: 9--25. <https://doi.org/10.1214/aop/1176991491>.
:::

::: {#ref-cd .csl-entry}
Crane, Harry, and Stephen DeSalvo. 2018. "[Pattern avoidance for random permutations]{.nocase}." *Discrete Mathematics and Theoretical Computer Science* 19 (2). <https://arxiv.org/abs/1509.07941>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-mallows .csl-entry}
Mallows, C. L. 1957. "[Non-null ranking models]{.nocase}." *Biometrika* 44: 114--30.
:::
:::
