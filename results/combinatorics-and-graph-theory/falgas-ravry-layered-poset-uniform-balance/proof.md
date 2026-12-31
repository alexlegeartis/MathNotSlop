# Balance and thresholds of layered random posets (2019)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 1296.

## Abstract

We prove an interval criterion for uniform balance of ordinal sums of antichains. All equal-layer posets are uniformly balanced. We classify symmetric three-layer posets with larger outer layers and determine their exact existence thresholds by a scalar entropy equation in the unbalanced cases. This answers Question 10.1 of Falgas-Ravry, Markström, Treglown and Zhao (2019).

For a fixed nonempty finite poset $P$, Falgas-Ravry, Markström, Treglown and Zhao [2] study induced copies of $P$ in the random subposet obtained by independently retaining each subset of $[N]$ with probability $p$. The existence threshold exponent $c_*(P)$ is characterized by the following: for $0\le c<c_*(P)$ a copy exists with probability tending to one at $p=e^{-cN}$, and for $c>c_*(P)$ the probability tends to zero. The poset is *uniformly balanced* if $c_*(P)=\log|\mathcal A(P)|/|P|$, where $\mathcal A(P)$ is its family of antichains, including the empty one. Here $\log$ denotes natural logarithm.

Let $C(n_1,\ldots,n_s)$ be the ordinal sum of $s\ge1$ antichains of positive sizes $n_j$: every element of an earlier layer is below every element of a later layer. The authors ask:

> Is $C(n,n)$ uniformly balanced for all $n$? Is $C(n_1,n_2,n_1)$ uniformly balanced if $n_1\ge n_2$? [Falgas-Ravry et al. (2019), Question 10.1, p. 31](https://arxiv.org/pdf/1910.00485v1#page=31) [2].

The 2020 accepted paper repeats these questions. The answers are yes and no, respectively.

Write $T=\sum_j n_j$ and $M=1+\sum_j(2^{n_j}-1)$, the numbers of elements and antichains of $P=C(n_1,\ldots,n_s)$. Use base-two entropy and logarithms, denoted $H$ and $\log_2$, and write $c_B=c_*/\log 2$.

**Theorem 1.** The poset $P$ is uniformly balanced if and only if every nonempty proper consecutive interval $I$ of layers satisfies

$$
\frac{M_I\log_2 M_I}{\sum_{j\in I}n_j}\le
 \frac{M\log_2 M}{T},\qquad
 M_I=1+\sum_{j\in I}(2^{n_j}-1).
$$

In particular $C(t,\ldots,t)$ with $s$ equal layers has threshold $c_*=\log(1+s(2^t-1))/(st)$ and is uniformly balanced.

*Proof.* By the entropy formula of [2, Theorem 6.4 and (7.1)],

$$
c_B(P)=\max_X\min_{\varnothing\ne Q\subseteq P}
                     \frac{H(X_Q)}{|Q|},
$$

where the maximum is over all laws of a random order-preserving binary labeling $X$ on $P$ (there are $M$ such labelings). An antichain corresponds to the indicator of its generated up-set; its inverse takes the minimal points labelled one [4, p. 13]. The upper shadow in $Q$ [2, Definition 3.2] corresponds to restricting that label vector to $Q$. Full entropy is at most $\log_2 M$, with equality only for the uniform law. Hence uniform balance is equivalent to that law satisfying $H(X_Q)\ge\kappa |Q|$ for all $Q$, $\kappa=\log_2 M/T$ [2, Definition 7.6 and Remark 7.7].

We first reduce the entropy inequalities to unions of whole layers. For any law invariant under within-layer permutations and any real $k$, the set function $f(Q)=H(X_Q)-k|Q|$ is submodular. In fact,

$$
H(X_Q)+H(X_R)\ge H(X_{Q\cup R})+H(X_{Q\cap R})
$$

by the entropy chain rule and conditioning reducing entropy [1, Theorems 2.5.1 and 2.6.5]; cardinality is modular. Choose a minimizer $Q$ of $f$ of maximum cardinality, allowing the empty set. If $Q$ contains a point $u$ of some layer and omits another $v$ of that layer, let $Q'$ result from exchanging $u,v$. Symmetry gives $f(Q')=f(Q)$, and submodularity gives

$$
f(Q\cup Q')+f(Q\cap Q')\le f(Q)+f(Q')=2f(Q).
$$

Both terms are at least the minimum, so $Q\cup Q'$ is a larger minimizer, a contradiction. Thus inequalities $H(X_Q)\ge k|Q|$ for unions of whole layers imply them for all coordinate subsets.

A monotone label vector is a boundary pattern (all earlier layers zero, all later ones one), or has exactly one mixed layer containing both labels. Fix a nonempty union $Q$ of selected layers. Every projected mixed pattern has one extension; the boundary patterns of the selected layers correspond to consecutive gaps $I$ of omitted layers. Each has $M_I$ extensions, including $M_\varnothing=1$. Consequently for uniform $X$

$$
H(X_Q)=\log_2 M-\frac{1}{M}\sum_{\text{gaps }I}M_I\log_2 M_I.
$$

The gaps partition the omitted layers, so summing the proposed interval inequalities yields $\sum_I M_I\log_2 M_I\le(M\log_2 M/T)(T-|Q|)$. Conversely, choosing the complement of any nonempty proper interval as $Q$ isolates exactly its inequality. This proves the criterion by the observation above.

For equal layer sizes $t$, the function $u\mapsto(1+u(2^t-1))\log_2(1+u(2^t-1))$ is convex and vanishes at zero. Dividing by $u>0$ gives a nondecreasing function. Every interval inequality follows, and the uniform law attains the whole-poset entropy bound. ◻

**Theorem 2.** Let $P=C(a,b,a)$, $a\ge b\ge1$, write $C=2^a,D=2^b,M=2C+D-2,T=2a+b$. Uniform balance holds precisely when

$$
M\log_2 M\ge C(2a+b).
$$

Equivalently the allowed outer sizes are

$$
\begin{array}{c|c}
 b & a\ (\ge b)\\\hline
 1,2 & \text{all}\\
 3,4 & a\le 5\\
 5,6,7 & a\le b+1\\
 b\ge8 & a=b .
\end{array}
$$

In these cases $c_*=\log M/T$. Otherwise, writing $h_2(x)=-x\log_2 x-(1-x)\log_2(1-x)$ (with $0\log_2 0=0$), define

$$
F(x)=h_2(x)+(1-x)+x\log_2(D-2).
$$

There is a unique $x_*\in((D-2)/M,(D-2)/D)$ such that

$$
F(x_*)=\tfrac b2(1-x_*),
$$

and $c_*(P)=\tfrac12(1-x_*)\log 2$, independent of $a$ within the unbalanced regime.

*Proof.* Name the random label blocks in the lower, middle and upper layers $A,Y,B$. Under the uniform law, each extreme middle pattern has $C$ extensions and every mixed middle pattern one. Hence

$$
\begin{split}
 H(Y)&=\log_2 M-2Ca/M,\\
 H(A,Y)=H(B,Y)&=(H(X)+H(Y))/2,\\
 H(A,B)&=\log_2 M-Db/M.
 \end{split}
$$

Each adjacent-pair entropy omits conditional entropy $Ca/M$: one outer block is free for one extreme middle pattern. In the last identity the single boundary pair $A=0,B=1$ has $D$ extensions; others have one. The middle constraint $H(Y)\ge b\kappa$, $\kappa=\log_2 M/T$, is equivalent to $\kappa\ge C/M$. This also implies the two adjacent-pair constraints by averaging and the outer-pair constraint by $C\ge D$. The two outer marginal entropies are equal by level reversal and bit complementation. By subadditivity $H(A,B)\le H(A)+H(B)$, so the pair constraint implies each marginal constraint. The layer observation from Theorem 1 proves sufficiency; necessity is the middle constraint.

Let $y=(2^b-2)2^{-a}$. The sign of the criterion is the sign of

$$
f_b(a)=ay+(2+y)\log_2(2+y)-b.
$$

For $b\ge2$, increasing the integer $a\ge1$ by one replaces $y>0$ by $y/2$. Then $(a+1)y/2\le ay$ and $g(u)=u\log_2 u$ is strictly increasing for $u\ge2$, so $f_b(a+1)<f_b(a)$. At $a=b$, $y=1-2/2^b$; since $b<2^b$,

$$
f_b(b)=-2b/2^b+g(3-2/2^b)\ge 2-2b/2^b>0.
$$

For $b=1$ the function is constantly 1; for $b=2$ it is positive for all finite $a$, since $y>0$ and $g(2+y)>2$. For $b\ge8$, substituting $a=b+1$ and $y<1/2$ gives $f_b(b+1)<(1-b)/2+(5/2)\log_2(5/2)<0$, since $3125<4096$. The five remaining $b$'s are settled by these exact integer comparisons; each row lists $b$, the passing $a$, then $(M,C(2a+b))$ for that $a$ and for $a+1$:

$$
\begin{array}{c|c|c|c}
 b&a& M^M>2^{C(2a+b)} & M^M<2^{C(2a+b)}\ \text{at }a+1\\\hline
 3&5&(70,416)&(134,960)\\
 4&5&(78,448)&(142,1024)\\
 5&6&(158,1088)&(286,2432)\\
 6&7&(318,2560)&(574,5632)\\
 7&8&(638,5888)&(1150,12800)
\end{array}
$$

The comparison is just $M^M$ against $2^e$ for the listed pair $(M,e)$. In particular $a=6,b=3$ is a counterexample.

In the unbalanced case ($b\ge3$), set $x=\Pr(Y\text{ mixed})$ for any law. Split both the marginal and full distributions into mixed and extreme cases. The chain rule and the entropy bound by logarithm of support size [1, Theorem 2.6.4] give

$$
H(Y)\le F(x),\qquad H(X)\le G(x):=F(x)+a(1-x).
$$

Indeed when $Y$ is extreme one outer block may vary, and when mixed both are forced. There are $D-2$ mixed middle patterns, two extreme middle patterns, $D-2$ mixed full patterns and $2C$ extreme full patterns. Thus

$$
c_B(P)\le\max_{0\le x\le1}\min\{F(x)/b,G(x)/T\}.
$$

The strictly concave functions $F,G$ attain their maxima at $x_m=(D-2)/D$ and $x_0=(D-2)/M$, respectively, as follows from $F'(x)=\log_2((1-x)(D-2)/(2x))$ and $G'(x)=F'(x)-a$. At $x_0$ the uniform law attains both entropy bounds, and the failed middle constraint is equivalent to $F(x_0)<b(1-x_0)/2$. At $x_m$, $F(x_m)=b>b(1-x_m)/2$. Thus a unique intersection $x_*$ lies between them, since $F$ increases there and $b(1-x)/2$ decreases. The two terms in the minimum agree there at $\kappa_*=(1-x_*)/2$; on $x\le x_*$ the first term is at most $\kappa_*$, and on $x\ge x_*$ the second is. This establishes the upper bound.

Attain it by choosing $Y$ uniformly among mixed patterns with total probability $x_*$; give each extreme pattern probability $(1-x_*)/2$. Given either extreme, choose the free outer block uniformly and set the other to its forced value. Given a mixed middle pattern both outer blocks are forced. Then

$$
H(Y)=b\kappa_*,\quad H(X)=T\kappa_*,\quad
 H(A,Y)=H(B,Y)=(a+b)\kappa_*.
$$

Subadditivity gives $H(A)\ge H(A,Y)-H(Y)=a\kappa_*$ and likewise $H(B)\ge a\kappa_*$. It also gives $H(A,B)\ge H(X)-H(Y)=2a\kappa_*$. This permutation-invariant law satisfies every whole-layer constraint, hence all constraints by the reduction in Theorem 1. It attains the claimed threshold. ◻

## Related work

The variational characterization and uniform-balance criterion are due to Falgas-Ravry et al. [2]. Their Corollary 7.3 gives an optimal symmetric law; Theorem 8.1 uses consecutive gaps for chains, whose threshold also follows from Kreuter's sublattice result [3]. Our interval criterion obtains equality with the upper bound in their Proposition 8.5 for general equal-layer posets; the second theorem extends their entropy optimization method (Theorems 8.2 and 8.3). Their added-in-proof paragraph credits Stanley's antichain--label correspondence for counting copies. We do not address Question 10.2 on zigzags or their other Ramsey and threshold questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4cf906a5373526924a80066724d6952eaaedae02/results/combinatorics-and-graph-theory/falgas-ravry-layered-poset-uniform-balance/lean) verifies the ordinal-sum order and antichain/label/shadow correspondence, the full interval criterion, classification, all ten finite comparisons, the scalar root and the optimizing law attaining the exact threshold for every specified case. It uses explicit typed hypotheses for classical Shannon submodularity, the two-block and maximum entropy bounds [1, Chapter 2], and the general threshold formula and uniform-balance equivalence [2]. The original random-poset probability theorem is not reproved in Lean. All fifteen exact modules were independently replayed using Lean 4.33.1 and Mathlib; their natural-log entropies equal the base-two entropies multiplied by $\log 2$.

## AI Usage

OpenAI Dot selected the question and developed the interval, classification and optimization proofs. This revision follows the subsequent formalization's submodular minimizer and discrete monotonicity arguments. All ten integer comparisons are checked by exact arithmetic in Lean.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, mathematical proof, literature and classical premises. An independent reviewer replayed all fifteen modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/falgas-ravry-layered-poset-uniform-balance/note.pdf) used discrete concavity, a derivative for the integer classification and conditional entropy for the final marginals. This revision follows the checked proof, clarifies earlier credit and records the independent replay. The conclusions are unchanged.

## References

[1] Thomas M. Cover and Joy A. Thomas. *Elements of Information Theory*. Wiley, Hoboken, 2nd edition, 2006.  
[doi:10.1002/047174882X](https://doi.org/10.1002/047174882X)

[2] Victor Falgas-Ravry, Klas Markström, Andrew Treglown, and Yi Zhao. Existence thresholds and Ramsey properties of random posets. *Random Structures & Algorithms*, 57(4):1097–1133, 2020.  
[doi:10.1002/rsa.20952](https://doi.org/10.1002/rsa.20952) · [arXiv:1910.00485v1](https://arxiv.org/abs/1910.00485v1)

[3] B. Kreuter. Small sublattices in random subsets of Boolean lattices. *Random Structures & Algorithms*, 13(3–4):383–407, 1998.  
[doi:10.1002/(SICI)1098-2418(199810/12)13:3/4<383::AID-RSA10>3.0.CO;2-0](https://doi.org/10.1002/%28SICI%291098-2418%28199810/12%2913%3A3/4%3C383%3A%3AAID-RSA10%3E3.0.CO%3B2-0)

[4] Richard P. Stanley. Two poset polytopes. *Discrete & Computational Geometry*, 1(1):9–23, 1986.  
[doi:10.1007/BF02187680](https://doi.org/10.1007/BF02187680)
