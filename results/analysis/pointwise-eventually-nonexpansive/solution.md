# Fixed Points of Pointwise Eventually Nonexpansive Maps

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

On a weakly compact convex set with normal structure, a selfmap whose iterates are eventually nonexpansive at each point has a fixed point. The threshold may depend on the point, and no iterate need be continuous. We prove this by minimizing over convex sets that contain prescribed tails of their orbits. This gives affirmative answers to Questions 6.1(a)–(c) of Domínguez Benavides and Lorenzo Ramírez. We also prove a common fixed point theorem for arbitrary commuting families.

## 1. The single-map theorem

Let $C$ be a nonempty weakly compact convex subset of a Banach space $X$. A selfmap $T$ of $C$ is *pointwise eventually nonexpansive* if

$$
\forall x\in C\quad\exists N(x)\in\mathbb N\quad
 \forall n\ge N(x)\quad\forall y\in C,\qquad
 \|T^nx-T^ny\|\le\|x-y\|. \tag{1}
$$

This is the condition of Kirk and Xu [1] as stated in [2, Definition 3.1]. We say that $C$ has *normal structure* if every nonempty closed convex $D\subset C$ of positive diameter contains some $z$ with $\sup_{w\in D}\|w-z\|<\operatorname{diam}D$. This property of $C$ follows in particular if $X$ has weak normal structure, meaning that every weakly compact convex subset has normal structure.

**Theorem 1.** If $C$ has normal structure, every $T:C\to C$ satisfying (1) has a fixed point.

The proof uses an elementary observation about constant asymptotic radii. We state it for nets to include the commuting case.

**Lemma 2.** Let $(u_\lambda)$ be a net in a nonempty bounded closed convex set $K$. Suppose that

$$
\limsup_\lambda \|u_\lambda-y\|=R>0\qquad(y\in K).
$$

Then there are $v_j\in K$ whose closed convex hull $D$ has diameter $R$ and such that $\|v_j-z\|\to R$ for every $z\in D$.

*Proof.* Given any finite nonempty set of points $z_1,\ldots,z_q\in K$ and $\delta>0$, arbitrarily late indices satisfy

$$
R-\delta<\|u_\lambda-z_i\|<R+\delta\qquad(1\le i\le q).
$$

Indeed all distances are eventually below $R+\delta/(2q)$, while the distance to the barycentre is arbitrarily late above $R-\delta/(2q)$. The average of the distances dominates the latter, so no individual distance can be at most $R-\delta$ at such a time.

Fix $a\in K$ and let $\eta_j=1/(j+1)$. At stage $j$, suppose $\|v_i-a\|<R$ for $i<j$. Take an $\eta_j$-net of the compact convex hull of $a,v_1,\ldots,v_{j-1}$, including these points. Choose $0<\delta_j<\eta_j$ so small that

$$
(1-\eta_j)(R+\delta_j)+\eta_j\|a-z\|<R
 \qquad(z=a,v_1,\ldots,v_{j-1}).
$$

Use the preceding observation on the finite net with precision $\delta_j$ and put $v_j=(1-\eta_j)u_\lambda+\eta_j a$. Then $\|v_j-a\|<R$ and $\|v_j-v_i\|<R$ for $i<j$. Throughout the preceding finite convex hull,

$$
\big|\|v_j-z\|-R\big|\le
 \delta_j+\eta_j+\eta_j\operatorname{diam}K.
$$

This gives convergence on the union of the finite convex hulls and hence on its closure, since the distance functions are $1$-Lipschitz. The pairwise upper bound gives $\operatorname{diam}D\le R$; convergence at $v_1$ gives the reverse inequality. ∎

### Proof of Theorem 1

Fix the function $N$ in (1) once and for all. Consider nonempty closed convex subsets $K$ of $C$ with the property

$$
x\in K,\quad n\ge N(x)\quad\Longrightarrow\quad T^n x\in K. \tag{2}
$$

The family contains $C$. Every decreasing chain has nonempty intersection by weak compactness. Since the thresholds are fixed before the sets are chosen, the intersection still satisfies (2). Zorn's lemma gives a minimal $K$. We need not have $T(K)\subset K$.

For $a\in K$ define

$$
r(y)=\limsup_{n\to\infty}\|T^n a-y\|\qquad(y\in K).
$$

This function is convex and $1$-Lipschitz, so its sublevel sets are weakly closed and it attains its minimum. For $y\in K$ and $m\ge N(y)$, (2) gives $T^m y\in K$, and

$$
r(T^m y)=\limsup_{n\to\infty}\|T^m(T^n a)-T^m y\|
          \le\limsup_{n\to\infty}\|T^n a-y\|=r(y).
$$

Thus the set of minimizers also satisfies (2). Minimality makes $r$ constant, say $R$, on $K$. If $R>0$, the orbit tail $(T^n a)_{n\ge N(a)}$ in $K$ satisfies Lemma 2, contradicting normal structure. If $R=0$, this tail converges to every point of $K$, so $K=\{a\}$. Now $T^{N(a)}a=T^{N(a)+1}a=a$ gives $Ta=a$.

∎

## 2. The two geometric coefficients

Theorem 1 answers [2, Question 6.1(c)]. For clarity we check the other two geometric hypotheses directly, using [2, Definitions 2.1 and 2.2].

**Corollary 3.** The conclusion of Theorem 1 also holds if either $\varepsilon_\alpha(X)<1$ or $\mathrm{WCS}(X)>1$ replaces the normal structure assumption. These are Questions 6.1(a) and (b).

*Proof.* If there is no fixed point, the preceding construction gives $D$ and $(v_j)$ as in Lemma 2, with $D$ weakly compact. By the Eberlein–Šmulian theorem, a subsequence $(w_j)$ converges weakly to $w\in D$. We still have $\|w_j-z\|\to R$ for every $z\in D$. In particular the subsequence does not converge in norm.

The weakly convergent sequence coefficient $\mathrm{WCS}(X)$ is the infimum, over weakly but not norm convergent sequences $(x_j)$, of

$$
\frac{\lim_{k\to\infty}\sup_{i,j\ge k}\|x_i-x_j\|}
 {\inf_{z\in\overline{\operatorname{conv}}\{x_j:j\ge 1\}}
       \limsup_{j\to\infty}\|x_j-z\|}.
$$

For $(w_j)$ the denominator is $R$, and the numerator is at most $R$. This rules out (b).

For a bounded set $A$ let $\alpha(A)$ be the infimum of $t>0$ for which $A$ is covered by finitely many sets of diameter less than $t$. With $B_X$ the closed unit ball, set

$$
\Delta_\alpha(t)=
 \inf_{\substack{A\subset B_X\text{ convex}\\\alpha(A)\ge t}}
 (1-\operatorname{dist}(0,A)),\qquad
 \varepsilon_\alpha(X)=\sup\{t\ge0:\Delta_\alpha(t)=0\}.
$$

Given $0<\epsilon<1/2$, choose $j$ with $\|w_j-w\|>(1-\epsilon)R$ and a norm-one real linear functional $f$ norming $w_j-w$. By weak convergence, $f(w_j-w_i)>(1-2\epsilon)R$ for all $i$ beyond some $M>j$. Consequently the closed convex hull $A$ of $\{(w_j-w_i)/R:i\ge M\}$ lies in $B_X$ and $\operatorname{dist}(0,A)\ge1-2\epsilon$. For each fixed $i\ge M$, $\|w_i-w_k\|/R\to1$ as $k\to\infty$, so no set of diameter less than one contains infinitely many of these indexed points. Hence $\alpha(A)\ge1$. Taking $\epsilon\downarrow0$ gives $\Delta_\alpha(1)=0$, which rules out (a). ∎

The fixed point property for nonexpansive maps alone, asked about in [2, Question 6.1(d)], is not addressed by these arguments.

## 3. Commuting families

For commuting families, Abhishek and Rajesh [3] obtained common fixed points under several geometric assumptions, including near uniform convexity. We use the same geometric alternatives as above.

**Theorem 4.** Under any of the three hypotheses in Theorem 1 or Corollary 3, every pairwise commuting family $(T_i)_{i\in I}$ of pointwise eventually nonexpansive selfmaps of $C$ has a common fixed point.

*Proof.* Assume $I\ne\varnothing$. Fix thresholds $N_i(x)$ as in (1) and choose a minimal nonempty closed convex $K\subset C$ satisfying (2) for each $i$. The same chain argument applies. Fix $a\in K$, let $S=\mathbb N_0^{(I)}$ denote the finitely supported nonnegative integer vectors, and write $T^m=\prod_i T_i^{m_i}$ for $m\in S$. Commutativity makes the order immaterial.

For finite $F\subset I$ and integers $L\ge1$, set

$$
B(F,L)=\{m\in S:m_i\ge L\ (i\in F),\
    T^{m-h}a\in K\ \text{for every }0\le h\le L\mathbf1_F\}.
$$

Inequalities between vectors are coordinatewise. To show nonemptiness, enumerate $F$ and start with the finite set $\{a\}$. For each successive $i$, choose $m_i$ at least $L+\max_z N_i(z)$ over the current finite set. Replace that set by all $T_i^{m_i-h_i}z$ with $0\le h_i\le L$. By the defining property of $K$, each new set is finite and contained in $K$. Taking $m_i=0$ off $F$ gives a member of $B(F,L)$. Moreover $B(F\cup F',\max(L,L'))\subset B(F,L)\cap B(F',L')$. These sets therefore form a filter base.

For $m\in B(F\cup\{i\},L+n)$ we have $m-ne_i\in B(F,L)$, where $e_i$ is the $i$th coordinate vector. Indeed, whenever $0\le h\le L\mathbf1_F$ we have $0\le h+ne_i\le (L+n)\mathbf1_{F\cup\{i\}}$. Define

$$
r(y)=\inf_{F,L}\ \sup_{m\in B(F,L)}\|T^m a-y\|.
$$

This is a net limsup: use triples $(F,L,m)$ with $m\in B(F,L)$, directed by inclusion of $F$ and increasing $L$, ignoring the last coordinate. In particular $r$ is convex and $1$-Lipschitz. For $n\ge N_i(y)$ and every $F,L$,

$$
\sup_{m\in B(F\cup\{i\},L+n)}
     \|T^m a-T_i^ny\|
 \le\sup_{k\in B(F,L)}\|T^k a-y\|.
$$

Taking infima gives $r(T_i^n y)\le r(y)$. The minimizer set therefore satisfies all the prescribed tail conditions, so $r$ is constant on $K$. A positive constant contradicts Lemma 2 and normal structure, or the corresponding coefficient calculation in Corollary 3. For constant zero the net converges to every point of $K$. The singleton $K$ then gives a fixed point of every $T_i$ by two successive powers. ∎

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. W. A. Kirk and H.-K. Xu. [Asymptotic pointwise contractions](https://doi.org/10.1016/j.na.2007.11.023). Nonlinear Anal. 69 (2008), 4706–4712.

2. T. Domínguez Benavides and P. Lorenzo Ramírez. [Fixed points for mappings of asymptotically nonexpansive type](https://doi.org/10.24193/fpt-ro.2023.2.07). Fixed Point Theory 24 (2023), 569–582. [Preprint, Questions 6.1](https://arxiv.org/pdf/2201.02802#page=14).

3. Abhishek and S. N. Rajesh. [On existence of common fixed points for pointwise eventually nonexpansive mappings](https://doi.org/10.12775/TMNA.2025.040). Topol. Methods Nonlinear Anal. 67 (2026), 503–516.
