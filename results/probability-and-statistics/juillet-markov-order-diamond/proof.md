# No Markov realization on a diamond of times (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

## Abstract
We prove that both Markov realization questions in the first and third bullets of Juillet's Section 4.4 (2016) have negative answers. An increasing family of real laws in stochastic order may have no increasing Markov realization, and a family increasing in the stronger diatomic convex order may have a martingale but no Markov martingale realization. Both counterexamples have four times and extend to Lipschitz families of marginal laws on a square of times.

Let $T$ be a partially ordered time set and $(\mu_t)_{t\in T}$ a family of probability laws on $\mathbb R$. We use Juillet's natural filtration $\mathcal F_s=\sigma(X_r:r\le s)$; a martingale satisfies $\mathbb E[X_t\mid\mathcal F_s]=X_s$ for $s\le t$. A necessary consequence of the Markov property is that $X_r$ and $X_t$ are conditionally independent given $X_s$ for $r\le s\le t$. Juillet [5, Theorem 2, Section 3.2] already gives a family increasing in ordinary convex order that has a martingale realization but no Markov martingale. He subsequently asks whether such obstructions persist under stronger order conditions.

> Does every family increasing in stochastic order have an increasing Markov realization? Does every centered family increasing in diatomic convex order have a Markov martingale realization?
>
> [Juillet (2016), Section 4.4, first and third bullets, preprint p. 18](https://irma.math.unistra.fr/~juillet/papers/pcoc_2d.pdf#page=18) [5] (paraphrased).

The first question concerns increasing associated processes, as in his Proposition 2; without the increasing-path requirement, independent coordinates would provide a trivial Markov realization. The diatomic order is defined below. In each example, the two middle times are incomparable. The requirement that both arms belong to a single process creates a conflict with conditional independence on one arm.

**Theorem 1.** There is a family of real laws increasing in stochastic order on $\{0,1\}^2$ that has an increasing realization but no increasing Markov realization.

**Proof.** Write $o=(0,0)$, $a=(1,0)$, $b=(0,1)$, $z=(1,1)$, ordered coordinatewise. Take
$$
 \mu_o=\tfrac12(\delta_0+\delta_1),\quad
 \mu_a=\delta_{3/2},\quad
 \mu_b=\tfrac12(\delta_0+\delta_3),\quad
 \mu_z=\tfrac12(\delta_2+\delta_3).
$$
The lower and upper atoms increase on every comparable pair, treating the single atom at $a$ as two coincident atoms. A common fair coin choosing the lower or upper atom at each time therefore realizes the laws by increasing paths and establishes the stochastic order.

In any increasing realization, the event $X_b=0$ implies $X_o=0$. Both events have probability $1/2$, so they coincide up to null sets. Similarly, $X_b=3$ implies $X_z=3$, and these two events coincide. Hence $X_z=X_o+2$ almost surely. On the other arm $o\le a\le z$, Markovianity would make $X_o$ and $X_z$ independent because $X_a$ is constant. This contradicts the preceding relation between the two nonconstant variables. ∎

**Theorem 2.** There is a centered family of real laws increasing in diatomic convex order on $\{0,1\}^2$ that has a martingale realization but no Markov martingale realization.

**Proof.** For $x\ge0$, let
$$
 \theta_x=\frac{x}{1+x}\delta_{-1}+\frac{1}{1+x}\delta_x,
 \qquad \nu_{x,y}=\tfrac12(\theta_x+\theta_y)\quad(0\le x\le y).
$$
These are centered laws, with $\theta_0=\delta_0$. To verify the stronger order, recall its definition: for each centered $\mu$ and mass $q\in(0,1]$, take the smallest closed interval supporting the shadow of $q\delta_0$ in $\mu$. That shadow is the dominated submeasure of mass $q$ and zero first moment obtained by restricting $\mu$ to the open interval and taking suitable nonnegative portions of its boundary atoms [5, Sections 4.1–4.1.1, Eq. (3)]; see also Beiglböck and Juillet [1, Lemma 4.6 and Example 4.7]. Diatomic convex order is inclusion of these intervals for every mass $q$; for the empty shadow we use $[0,0]$.

In $\nu_{x,y}$, the shadow submeasures of mass $q$ are explicitly
$$
 S(q)=\begin{cases}
 q\theta_x,&0<q\le1/2,\\
 \tfrac12\theta_x+(q-1/2)\theta_y,&1/2<q\le1.
 \end{cases}\tag{1}
$$
Indeed each has the required mass and moment and is dominated by $\nu_{x,y}$. If $x<y$ and $q\le1/2$, it uses only the endpoints of the first component. For $q>1/2$ it includes the entire atom at $x$ inside the interval $[-1,y]$ and portions of the two boundary atoms. When $x=y$ the two terms yield $q\theta_x$, with both support points on the boundary. If $x=0$ and $q\le1/2$ the support is just $\{0\}$; if $x=y=0$ this holds for every $q$. Thus (1) satisfies the shadow characterization, including its endpoint cases. The interval is $[-1,x]$ (or $[0,0]$ if $x=0$) up to mass $1/2$ and $[-1,y]$ (or $[0,0]$ if $y=0$) afterwards. Each is increasing by inclusion as the corresponding endpoint increases.

Use the same diamond and set
$$
 \mu_o=\nu_{0,1},\quad \mu_a=\nu_{1,1},\quad
 \mu_b=\nu_{0,4},\quad \mu_z=\nu_{1,4}.
$$
Both coordinates of the parameter pairs are nondecreasing along comparable times, so the family is increasing in diatomic convex order. In this example a martingale can be constructed directly. The following table specifies its entire joint law, with column order $(X_o,X_a,X_b,X_z)$:
$$
\begin{array}{rrrr|c}
 X_o&X_a&X_b&X_z&\text{probability}\\ \hline
 -1&-1&-1&-1&1/4\\
 0&-1&0&-1&1/4\\
 0&1&0&1&1/4\\
 1&1&-1&-1&3/20\\
 1&1&4&4&1/10
\end{array}
$$
The marginals are the four displayed laws. Conditioned on $X_o=0$, the middle variables each have mean zero, while on $X_o=1$ the mean of $X_b$ is $(-3/20+4/10)/(1/4)=1$ and $X_a=1$. At $X_o=-1$ both are $-1$. Given $(X_o,X_b)$, the terminal mean is $X_b$: the only nontrivial case is $X_o=X_b=0$, where $X_z=\pm1$ with equal probability. Given $(X_o,X_a)$, the terminal mean equals $X_a$ on the first three rows and is $1$ on the last two rows taken together. These checks verify the martingale identities on each edge with the natural history, and the identity from $o$ to $z$ follows by conditioning again.

Suppose instead that a Markov martingale with the same four marginals exists on any probability space. Since $X_a\in\{-1,1\}$, the martingale identity from $o$ to $a$ forces $X_a=1$ on $\{X_o=1\}$. Since $X_z\ge-1$, the identity from $a$ to $z$ forces $X_z=-1$ on $\{X_a=-1\}$. In particular $\{X_z=4\}\subseteq\{X_a=1\}$ up to null sets. Hence
$$
 \mathbb P(X_z=4\mid X_a=1)=\frac{1/10}{1/2}=\frac15.
$$
By Markovianity along $o\le a\le z$, this conditional probability is unchanged upon also conditioning on $X_o=1$. Since $\mathbb P(X_o=1)=1/4$, we obtain
$$
 \mathbb P(X_o=1,X_z=4)=\frac1{20}.\tag{2}
$$
On the other arm $X_z\le4$, so the martingale identity from $b$ forces $X_z=4$ on $\{X_b=4\}$. Both events have mass $1/10$ and therefore coincide. The values of $X_b$ are $-1,0,4$, so (2) gives
$$
 \mathbb E[X_b\mathbf1_{\{X_o=1\}}]\le4\mathbb P(X_o=1,X_b=4)=\frac15.
$$
But the martingale identity from $o$ to $b$ requires this expectation to equal $\mathbb P(X_o=1)=1/4$. The contradiction excludes every Markov martingale realization, independent of the underlying sample space. ∎

**Corollary 1.** Both obstructions persist for families of marginal laws on $[0,1]^2$ with the coordinatewise order, Lipschitz in $W_\infty$ in Theorem 1 and in $W_1$ in Theorem 2.

**Proof.** Interpolate the two ordered support values in the first diamond by
$$
 L(s,t)=s(3/2+t/2),\qquad U(s,t)=1+s/2+2t-st/2.
$$
Both functions are coordinatewise increasing, $U-L=(1-s)+(2-s)t\ge0$, and their partial derivatives are bounded by $2$ in absolute value. The equal-weight law on $L,U$ is increasing in stochastic order. Coupling the two lower atoms and the two upper atoms gives the bound $2(|s-s'|+|t-t'|)$ for its $W_\infty$ distance at two parameter pairs. A common coin also realizes an increasing process on the square.

For the second diamond use the laws $\nu_{s,1+3t}$. The shadow intervals in (1) are increasing on comparable pairs. To see the Lipschitz bound, for $0\le x\le y$ match the common mass of $\theta_x,\theta_y$ at $-1$, send a mass $(y-x)/((1+x)(1+y))$ from $x$ to $-1$, and send the remaining $1/(1+y)$ from $x$ to $y$. This coupling costs $2(y-x)/(1+y)\le2(y-x)$ in expected absolute distance. Averaging the two component couplings bounds $W_1$ between our mixture laws by $|s-s'|+3|t-t'|$. These marginal laws also have a martingale realization by Juillet's Theorem 4 [5].

In both constructions the four original corner laws are unchanged. Any increasing Markov process, or Markov martingale in the second case, would satisfy the necessary corner conditions used in the corresponding proof, by restriction and the tower property of conditional expectation. Thus neither required Markov realization exists on the square. ∎

## Related work and scope
Juillet's earlier ordinary-convex-order counterexample [5, Section 3.2] uses initial $(\delta_{-1}+\delta_1)/2$ and terminal $(\delta_{-5}+\delta_0+\delta_5)/3$. These are not in diatomic convex order: for small positive mass the first shadow interval is $[-1,1]$ but the terminal shadow interval is $[0,0]$. Theorem 2 addresses the stronger condition explicitly asked about in Section 4.4, rather than ordinary convex order. Juillet's Proposition 3 and Theorem 5 characterize Markovianity of canonical quantile processes, not existence of an arbitrary associated Markov realization. Brückerhoff, Huesmann and Juillet [4, arXiv v3, Section 8.2, pp. 51–52] describe diatomic order via non-obstructed shadows and recall Juillet's ordinary martingale existence result. Brooks, Frankel and Kamenica [3, Theorem 1 and Section 7.1] establish a forest characterization for information hierarchies and discuss failures of ordinary convex-order realizability, not the stronger Markov problems above.

For totally ordered real time, Boubel and Juillet [2, Theorems A(b), B] give increasing Markov realizations and approximation by compositions along finite sets of real times. Their Section 5.5.3 concerns a partially ordered *state space* with real time. Pammer, Robinson and Schachermayer [6] instead study vector-valued peacocks with ordinary time. We make no claim to answer Juillet's middle bullet about approximation along partitions.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b3b26d8ca5afa5aa74b7c9eb9eaf91830639a9cc/results/probability-and-statistics/juillet-markov-order-diamond/lean) verifies the actual finite probability measures, their marginal-law orders (including the shadow identities and interval uniqueness at every positive real mass), both positive diamond realizations and the impossibility of every corresponding Markov realization. The impossibility theorems use arbitrary measurable probability spaces with those laws; no restriction to a particular finite underlying space is made. It also checks the actual square marginal maps, order, exhibited Lipschitz couplings and corner obstructions. The general existence theorem for diatomic-ordered families on the square is Juillet's earlier result; no formalization of that general theorem is claimed. The main counterexamples and their square order, bounds and obstructions require no external hypotheses. Ten modules were independently replayed using Lean 4.33.1 with Mathlib.

## AI Usage
OpenAI Dot constructed the incompatible monotone couplings, the diatomic counterexample and the Lipschitz extensions. During formalization the terminal change of law in the diatomic proof was replaced by the direct conditional-moment contradiction and an explicit five-atom martingale realization.

## AI Reviewers
Separate AI review checked the source formulations, actual probability measures, shadow intervals, finite moment identities, arbitrary-space impossibility and square extensions, and independently replayed the ten Lean modules. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/juillet-markov-order-diamond/note.pdf) proved the same obstructions. This revision gives the direct proof and finite realization used in the formalization, clarifies the ordinary-convex-order antecedent and records the exact verified scope.

## References
[1] Mathias Beiglböck and Nicolas Juillet. On a problem of optimal transport under marginal martingale constraints. *Annals of Probability*, 44(1):42–106, 2016. [doi:10.1214/14-AOP966](https://doi.org/10.1214/14-AOP966) · [arXiv:1208.1509v2](https://arxiv.org/abs/1208.1509v2).

[2] Charles Boubel and Nicolas Juillet. The Markov-quantile process attached to a family of marginals. *Journal de l'École polytechnique — Mathématiques*, 9:1–62, 2022. [doi:10.5802/jep.177](https://doi.org/10.5802/jep.177) · [arXiv:1804.10514v1](https://arxiv.org/abs/1804.10514v1).

[3] Benjamin Brooks, Alexander Frankel, and Emir Kamenica. Information hierarchies. *Econometrica*, 90(5):2187–2214, 2022. [doi:10.3982/ECTA18589](https://doi.org/10.3982/ECTA18589).

[4] Martin Brückerhoff, Martin Huesmann, and Nicolas Juillet. Shadow martingales: a stochastic mass transport approach to the peacock problem. *Electronic Journal of Probability*, 27(127):1–62, 2022. [doi:10.1214/22-EJP846](https://doi.org/10.1214/22-EJP846) · [arXiv:2006.10478v3](https://arxiv.org/abs/2006.10478v3).

[5] Nicolas Juillet. Peacocks parametrised by a partially ordered set. In *Séminaire de Probabilités XLVIII*, Lecture Notes in Mathematics 2168, pp. 13–32. Springer, 2016. [doi:10.1007/978-3-319-44465-9_2](https://doi.org/10.1007/978-3-319-44465-9_2).

[6] Gudmund Pammer, Benjamin A. Robinson, and Walter Schachermayer. A regularized Kellerer theorem in arbitrary dimension. *Annals of Applied Probability*, 35(2):749–778, 2025. [doi:10.1214/24-AAP2125](https://doi.org/10.1214/24-AAP2125) · [arXiv:2210.13847v3](https://arxiv.org/abs/2210.13847v3).
