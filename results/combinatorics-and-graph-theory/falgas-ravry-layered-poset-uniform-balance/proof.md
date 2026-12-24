#### Original questions.

Falgas-Ravry et al. [@FRMTZ §10, Question 10.1] ask whether $C(n,n)$ is uniformly balanced for all $n$, and whether $C(n_1,n_2,n_1)$ is uniformly balanced when $n_1\ge n_2$. These questions occur in the first preprint (2019, [p. 31](https://arxiv.org/pdf/1910.00485v1#page=31)) and the 2020 published paper. The answers are yes and no, respectively. We prove a general criterion and an exact threshold in every case of their second question.

#### Notation.

Let $P=C(n_1,\ldots,n_s)$ be the ordinal sum of antichains of positive sizes $n_j$, let $T=\sum_j n_j$, $M=1+\sum_j(2^{n_j}-1)$, and use base-two entropy and logarithms throughout, denoted $H$ and $\log_2$. Write $c_B(P)=c_*(P)/\log 2$, where $c_*$ is the original threshold exponent in $p=e^{-c_*n}$.

::: theorem
**Theorem 1**. *The poset $P$ is uniformly balanced if and only if every nonempty proper consecutive interval $I$ of layers satisfies $$\frac{M_I\log_2 M_I}{\sum_{j\in I}n_j}\le
 \frac{M\log_2 M}{T},\qquad
 M_I=1+\sum_{j\in I}(2^{n_j}-1).$$ In particular $C(t,\ldots,t)$ with $s$ equal layers has threshold $c_*=\log(1+s(2^t-1))/(st)$ and is uniformly balanced.*
:::

::: proof
*Proof.* By the entropy formula of [@FRMTZ Theorem 6.4 and (7.1)], $$c_B(P)=\max_X\min_{\varnothing\ne Q\subseteq P}
                     \frac{H(X_Q)}{|Q|},$$ where $X$ ranges over random order-preserving binary labels on $P$. Indeed, each antichain corresponds to its generated up-set, whose intersection with $Q$ is represented by the shadow antichain on $Q$. There are $M$ such label vectors. Uniform balance is equivalent to the uniform law on these vectors having $H(X_Q)\ge\kappa |Q|$ for every $Q$, where $\kappa=\log_2 M/T$.

We use a general observation. If a law is invariant under permutations within each layer, the inequalities $H(X_Q)\ge\kappa |Q|$ for all $Q$ follow from those for unions of whole layers. With all other layer counts fixed, entropy as a function of the number of chosen coordinates in one layer is discretely concave: the increment is a conditional entropy, decreasing as the nested conditioning set grows, by exchangeability. Subtracting the linear term $\kappa|Q|$ preserves this property. Repeatedly minimizing along one coordinate therefore reduces the minimum to a corner of the count box, which selects only complete or empty layers.

A monotone label vector is a boundary pattern (all earlier layers zero, all later ones one), or has exactly one mixed layer containing both labels. Fix a nonempty union $Q$ of selected layers. Every projected mixed pattern has one extension; the boundary patterns of the selected layers correspond to consecutive gaps $I$ of omitted layers. Each has $M_I$ extensions, including $M_\varnothing=1$. Consequently for uniform $X$ $$H(X_Q)=\log_2 M-\frac{1}{M}\sum_{\text{gaps }I}M_I\log_2 M_I.$$ The desired inequality follows by adding those for individual gaps, and each proper interval inequality is necessary by choosing its complement as $Q$. This proves the criterion by the observation above.

For equal layer sizes $t$, the function $u\mapsto(1+u(2^t-1))\log_2(1+u(2^t-1))$ is convex and vanishes at zero. Dividing by $u>0$ gives a nondecreasing function. Every interval inequality follows, and the uniform law attains the whole-poset entropy bound. ◻
:::

::: theorem
**Theorem 2**. *Let $P=C(a,b,a)$, $a\ge b\ge1$, write $C=2^a,D=2^b,M=2C+D-2,T=2a+b$. Uniform balance holds precisely when $$M\log_2 M\ge C(2a+b).$$ Equivalently the allowed outer sizes are $$\begin{array}{c|c}
 b & a\ (\ge b)\\\hline
 1,2 & \text{all}\\
 3,4 & a\le 5\\
 5,6,7 & a\le b+1\\
 b\ge8 & a=b .
\end{array}$$ In these cases $c_*=\log M/T$. Otherwise, writing $h_2$ for binary entropy, define $$F(x)=h_2(x)+(1-x)+x\log_2(D-2).$$ There is a unique $x_*\in((D-2)/M,(D-2)/D)$ such that $$F(x_*)=\tfrac b2(1-x_*),$$ and $c_*(P)=\tfrac12(1-x_*)\log 2$, independent of $a$ within the unbalanced regime.*
:::

::: proof
*Proof.* Name the random label blocks in the lower, middle and upper layers $A,Y,B$. Under the uniform law, each extreme middle pattern has $C$ extensions and every mixed middle pattern one. Hence $$\begin{split}
 H(Y)&=\log_2 M-2Ca/M,\\
 H(A,Y)=H(B,Y)&=(H(X)+H(Y))/2,\\
 H(A,B)&=\log_2 M-Db/M.
 \end{split}$$ In the last identity the single boundary pair $A=0,B=1$ has $D$ extensions; others have one. The middle constraint $H(Y)\ge b\kappa$, $\kappa=\log_2 M/T$, is equivalent to $\kappa\ge C/M$. This also implies the two adjacent-pair constraints by averaging and the outer-pair constraint by $C\ge D$. The two outer marginal entropies are equal by level reversal and bit complementation, so the pair constraint implies each marginal constraint. The layer observation from Theorem 1 proves sufficiency; necessity is the middle constraint.

Let $y=(2^b-2)2^{-a}$. The sign of the criterion is the sign of $$f_b(a)=ay+(2+y)\log_2(2+y)-b.$$ For $b\ge2$ this is strictly decreasing in real $a$, with derivative $-y(\log 2)(a+\log_2(2+y))$. It is positive at $a=b$ by the strict convexity argument of Theorem 1. For $b=1$ it is 1; for $b=2$ it is positive for all finite $a$. For $b\ge8$, substituting $a=b+1$ and $y<1/2$ gives $f_b(b+1)<(1-b)/2+(5/2)\log_2(5/2)<0$, since $3125<4096$. The five remaining $b$'s are settled by these exact integer comparisons; each row lists $b$, the passing $a$, then $(M,C(2a+b))$ for that $a$ and for $a+1$: $$\begin{array}{c|c|c|c}
 b&a& M^M>2^{C(2a+b)} & M^M<2^{C(2a+b)}\ \text{at }a+1\\\hline
 3&5&(70,416)&(134,960)\\
 4&5&(78,448)&(142,1024)\\
 5&6&(158,1088)&(286,2432)\\
 6&7&(318,2560)&(574,5632)\\
 7&8&(638,5888)&(1150,12800)
\end{array}$$ The comparison is just $M^M$ against $2^e$ for the listed pair $(M,e)$. In particular $a=6,b=3$ is a counterexample.

It remains to compute the optimum when uniform balance fails, necessarily $b\ge3$. For any monotone law, set $x=\Pr(Y\text{ mixed})$. Conditional entropy gives $$H(Y)\le F(x),\qquad H(X)\le G(x):=F(x)+a(1-x).$$ Indeed when $Y$ is extreme one outer block may vary, and when mixed both are forced. Thus $$c_B(P)\le\max_x\min\{F(x)/b,G(x)/T\}.$$ The strictly concave functions $F,G$ attain their maxima at $x_m=(D-2)/D$ and $x_0=(D-2)/M$, respectively, as follows from $F'(x)=\log_2((1-x)(D-2)/(2x))$. At $x_0$ the uniform law attains both entropy bounds, and the failed middle constraint is equivalent to $F(x_0)<b(1-x_0)/2$. At $x_m$, $F(x_m)=b>b(1-x_m)/2$. Thus a unique intersection $x_*$ lies between them, since $F$ increases there. The two terms in the minimum agree there at $\kappa_*=(1-x_*)/2$; on $x\le x_*$ the first term is at most $\kappa_*$, and on $x\ge x_*$ the second is. This establishes the upper bound.

Attain it by choosing $Y$ uniformly among mixed patterns with total probability $x_*$; give each extreme pattern probability $(1-x_*)/2$. Given either extreme, choose the free outer block uniformly and set the other to its forced value. Given a mixed middle pattern both outer blocks are forced. Then $$H(Y)=b\kappa_*,\quad H(X)=T\kappa_*,\quad
 H(A,Y)=H(B,Y)=(a+b)\kappa_*.$$ And $H(A,B)\ge H(A,B|Y)=2a\kappa_*$, so the two equal outer marginal entropies are each at least $a\kappa_*$. This permutation-invariant law satisfies every whole-layer constraint, hence all constraints by the observation in Theorem 1. It attains the claimed threshold. ◻
:::

#### Related work.

The general variational characterization, definition of uniform balance and its equivalent whole-poset entropy bound are from [@FRMTZ Theorem 6.4, (7.1), Def. 7.6 and Rem. 7.7]. Their Proposition 8.5 bounds the thresholds of equal-layer posets; Theorem 1 evaluates them exactly and Theorem 2 answers their symmetric three-layer question. We do not address their question on zigzags or the general Ramsey-exponent conjecture.

# AI Usage {#ai-usage .unnumbered}

The problem selection, entropy reduction, interval criterion, classification and optimizing distribution were developed by OpenAI Dot in autonomous mathematical research. The ten finite integer comparisons were tested with exact integer arithmetic.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently checked the original questions and entropy formula and audited the complete interval proof, derivative and integer classification, and optimizing-law proof. We do not claim Lean formalization or human peer review.
