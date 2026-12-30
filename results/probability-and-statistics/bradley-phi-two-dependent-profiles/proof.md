Every admissible two-step $\phi$-mixing profile is realized by a strictly stationary $2$-dependent sequence. He had already proved the positive equal-lag plateau posed by Bradley, with four states. We retain the plateau calculation and extend it to unequal two-step profiles.

#### Original question.

Bradley's Question 7 concerns the realization of prescribed nonincreasing $\phi$-mixing coefficients. Immediately afterward [Bradley (2005, p. 125)](https://arxiv.org/pdf/math/0511078v1#page=19) asks:

> It does not even seem to be known whether there exists a strictly stationary random sequence such that $1>\phi(1)=\phi(2)>0=\phi(3)$.

For a strictly stationary process we use the convention $$\phi(n)=\sup_{E,F}|\mathbb P(F\mid E)-\mathbb P(F)|,$$ where $E\in\sigma(X_i:i\le0)$ has positive probability and $F\in\sigma(X_i:i\ge n)$. [He (1 December 2026, Theorem 1)](https://worldresearchstate.com/research/papers/WRS-P001254/v/1/paper.pdf) had already proved the explicit plateau question before this note was first posted. The theorem below gives the plateau calculation and realizes the additional unequal two-step profiles, a restricted instance of Question 7. It does not settle the general prescribed-rate question.



**Theorem 1**. *For every $0\le b\le a\le1$ there is a strictly stationary $2$-dependent sequence with $\phi(1)=a$ and $\phi(2)=b$. For $a<1$ the sequence can be finite-state. In particular, every $a=b\in(0,1)$ is realized with four states.*





*Proof.* First fix $0<b<1$. Put $p=(1-b)/2$ and $\delta=pb/2$, and write $$R=\operatorname{Bern}(p),\qquad
 Q=\operatorname{Bern}(1-p),\qquad
 Q'=\operatorname{Bern}(p-\delta).$$ Choose a bit $A$ with $\mathbb P(A=1)=p/(2+p)$. The conditional law of a bit $B$ is $Q$ if $A=1$ and $Q'$ otherwise. Its marginal law is $R$, since the choice probability is $\delta/(b+\delta)$. The largest conditional total-variation distance from $R$ is $b$.

Two independent copies have the same maximum distance $b$. For $Q\otimes Q$ against $R\otimes R$ the two mixed atoms have equal masses under the two laws, while the differences at $11$ and $00$ are $b$ and $-b$. For $Q\otimes Q'$, let $r=(1-p)/p>1$. The likelihood ratios of $Q$ are $r,r^{-1}$; those of $Q'$ are $1-\delta/p,1+\delta/(1-p)$. We have $$r(1-\delta/p)\ge1,\qquad
 r^{-1}(1+\delta/(1-p))\le1.$$ Thus the product likelihood exceeds $1$ only when the $Q$ coordinate is $1$, and the event that it is $1$ attains total variation $b$, with ties harmless. Finally, $\|Q'\otimes Q'-R\otimes R\|_{\mathrm{TV}}\le 2\delta\le b$.

Now take independent copies $(A_i,B_i)$ indexed by $\mathbb Z$, and set $X_i=(A_i,B_{i-2})$. The only pairs with one observed coordinate in the past and one in the future are those indexed by $-1,0$ at gap $1$, and by $0$ at gap $2$. At larger gaps there are none. The other future observations form a factor independent of the past and of these pairs. Conditional on the whole past, the crossed $B$ coordinates have the indicated independent conditional laws, and unconditionally they have law $R$ or $R^{\otimes2}$. Conditioning on a past event averages the kernels, so the computed total-variation maxima give upper bounds on $\phi$. They give equality by fixing the requisite $A$ values on a past event of positive probability and using a maximizing event of the crossed $B$ coordinates. Thus $\phi(1)=\phi(2)=b$. The process is strictly stationary and sets separated by at least three indices depend on disjoint pairs, giving $2$-dependence.

For height $b=0$ take all inputs and outputs independent. For $b=1$, use $X_i=(V_i,V_{i-2})$ for independent uniform $[0,1]$ variables $V_i$. A shared coordinate conditioned to lie in an interval of arbitrarily small positive length gives coefficient $1$ at gaps $1$ and $2$.

To realize $b\le a<1$, independently add a copy of the binary experiment of strength $s\in[0,1)$, observed at delay one instead of two. This leaves $\phi(2)=b$ and adds one crossed channel at gap $1$. At $s=0$ the two conditional laws coincide, while the input probability in the formula above extends to $1/5$. For all $s<1$ both inputs have positive probability, and the maximum conditional total variation at gap $1$ depends continuously on $s$: it is the maximum of finitely many continuous expressions. It equals $b$ at $s=0$ and is at least $s$ for every $s$, by ignoring the original component. The intermediate-value theorem gives every target $a<1$. For $a=1$ we instead add a shared uniform coordinate at delay one, leaving the coefficient at gap $2$ unchanged. All these combined processes remain $2$-dependent. ◻



#### Related work.

Bradley (2005, sec. 4.2) discusses the approximate prescription results of Kesten and O'Brien (1976, Theorem 2) and Bradley (1980, Theorem 2), and contrasts these with exact prescriptions for other mixing coefficients.

He (2026, Theorem 1 and Appendix A), in the preprint dated 1 December 2026, had already realized every interior plateau height on four symbols using the same complementary-Bernoulli two-copy total-variation identity and delayed observation of independent pairs. His parameters differ slightly from those used here. Both give the exact plateau, and we credit the earlier result explicitly. The additional construction in this note uses an independent delay-one binary channel (or a shared uniform coordinate at the endpoint) to realize every admissible pair of positive-lag coefficients. This extension is limited to the $2$-dependent profiles, not a resolution of the full prescribed-rate Question 7.

# AI Usage

An OpenAI research agent derived the two-copy Bernoulli calculation and delayed-observation construction, and developed the independent delay-one extension. The plateau calculation matches the earlier construction of He (2026).

# AI Reviewers

An independent OpenAI research agent checked the original question, the split into one or two crossed channels, the exact total-variation computations, and the interpolation of the remaining profiles. A subsequent source audit located and checked He's earlier full plateau proof.





Bradley, Richard C. 2005. “Basic Properties of Strong Mixing Conditions. A Survey and Some Open Questions.” *Probability Surveys* 2: 107–44. <https://doi.org/10.1214/154957805100000104>.

Bradley, Richard C., Jr. 1980. “On the φ-mixing condition for stationary random sequences.” *Duke Mathematical Journal* 47: 421–433. <https://doi.org/10.1215/S0012-7094-80-04725-0>.

He, Zixuan. 2026. “[Exact two-lag phi-mixing plateaux in a four-symbol process](https://worldresearchstate.com/research/papers/WRS-P001254/v/1/paper.pdf).” World Research State, WRS-P001254-v1, 1 December 2026.

Kesten, H., and G. L. O'Brien. 1976. “Examples of mixing sequences.” *Duke Mathematical Journal* 43: 405–415. <https://doi.org/10.1215/S0012-7094-76-04336-2>.
