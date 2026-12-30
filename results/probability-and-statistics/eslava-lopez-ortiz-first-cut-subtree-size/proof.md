# The first-cut subtree size in degree-targeted random recursive trees (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For a uniform random recursive tree of size $n$, we give an exact finite coefficient formula for the joint distribution of its maximum child degree and the fringe-subtree size of a vertex chosen uniformly among those attaining that degree. The formula combines a bounded-degree increasing-tree generating function with a fringe-size mark and an integral that accounts exactly for ties. It can be evaluated using polynomially many rational arithmetic operations in $n$, without enumerating trees or degree vectors. This answers the first-cut size question of Eslava, López and Ortiz.

## Original problem and scope

Laura Eslava, Sergio I. López and Marco L. Ortiz, *Targeted cutting of random recursive trees*, arXiv:2212.00183v1, 30 November 2022, [original p.11, §4](https://arxiv.org/pdf/2212.00183v1#page=11), write:

> Even keeping track of the number of vertices in the first cut tree remains an open question.

The same question is made precise in their [version of record, §1.3, p.71 (PDF p.5)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/67AD3B9A74E836628FA23229D25AA358/S0021900224000408a.pdf/quenched-worst-case-scenario-for-root-deletion-in-targeted-cutting-of-random-recursive-trees.pdf#page=5), *Quenched worst-case scenario for root deletion in targeted cutting of random recursive trees*, Journal of Applied Probability **62** (2025), 67–83, [DOI 10.1017/jpr.2024.40](https://doi.org/10.1017/jpr.2024.40), first published online 3 September 2024:

> the distribution of the size of the subtree rooted at $v^{(1)}$ remains unknown.

The source ranks vertices by their original number of children (edges directed towards the vertex), highest first, and breaks ties uniformly. The subtree includes $v^{(1)}$ itself, all its descendants, and every edge between them. The question is a finite distribution question with no asymptotic qualifier. We give its exact probabilities for all $n$, and also the joint probabilities with the maximum child degree. The later requests about the entire sequence of cuts, an asymptotic law of the deletion count, the structure induced by the top $k(n)$ vertices and its splitting properties are not claimed here. The root is eligible for selection and yields a subtree of size $n$. 

## Formula

A random recursive tree $T_n$ is uniform among the $(n-1)!$ rooted nonplane increasing trees labelled by $[n]$, with root 1. Equivalently, for $j=2,\ldots,n$, its parent is chosen independently and uniformly from $[j-1]$. Let $D_n$ be its maximum number of children, $V_n$ a vertex chosen uniformly among those attaining $D_n$ given $T_n$, and $S_n=|T_n(V_n)|$ the size of its fringe subtree. Then $D_1=0,S_1=1$ surely.

For a positive integer $d$, use the polynomials and formal series
$$
 \Phi_d(w,z)=\sum_{j=0}^{d-1}\frac{w^j}{j!}
                 +z\frac{w^d}{d!},\qquad
 I_d(w,z)=\int_0^w\frac{dv}{\Phi_d(v,z)},\qquad
 J_d(w,z)=\frac{w}{I_d(w,z)}.
$$
All formal operations are over $\mathbb Q[z]$; the integrals in $w$ are formal antiderivatives vanishing at zero. Since $d\ge1$, $\Phi_d(0,z)=1$ and $I_d(w,z)=w+O(w^2)$. The expression $J_d$ therefore has constant term 1; there is no division by the tie mark $z$ in these definitions.

For $m\ge d+1$, put
$$
 C_{d,m}(z)=\frac{d}{d!(m-1)}
          [w^{m-1-d}]J_d(w,z)^{m-1},
 \qquad
 H_{d,m}(w,z)=\int_0^w
        \frac{I_d(y,z)^{m-1}}{\Phi_d(y,z)^2}\,dy .
$$

**Theorem.** For every $n\ge2$, $1\le d\le n-1$, and $d+1\le m\le n$,
$$
 \boxed{\quad
 \Pr(S_n=m,D_n=d)=
   n\int_0^1 C_{d,m}(z)
       [w^n]\bigl(J_d(w,z)^{n+1} H_{d,m}(w,z)\bigr)\,dz .
       \quad}                                                   \tag{1}
$$
Every other pair $(m,d)$ has zero probability (apart from the stated $n=1$ case). In particular,
$$
 \Pr(S_n=m)=\sum_{d=1}^{m-1}\Pr(S_n=m,D_n=d),
 \qquad 2\le m\le n,\ n\ge2.                                    \tag{2}
$$
The right side of (1) is an explicit finite coefficient formula with rational coefficients. It requires no summation over trees, parent lists, degree vectors or tie orders. It can be evaluated using polynomially many rational arithmetic operations in $n$, including computing all $m,d$ in the indicated ranges. No special function evaluations or numerical differential-equation solution are required.

## Proof

### Bounded-degree increasing trees and a pointed statistic

For each increasing tree $T$, let $N_d(T)$ be the number of vertices with exactly $d$ children, and write $T(v)$ for its fringe subtree rooted at $v$. Define the exponential generating function
$$
 F_d(t,z)=\sum_{k\ge1}\frac{t^k}{k!}
    \sum_{\substack{T\text{ on }[k]\\\text{each child degree}\le d}}
       z^{N_d(T)}.
$$
Removing the root (which necessarily has the smallest label) leaves an unordered set of at most $d$ increasing trees. The weight of the root is 1 unless it has exactly $d$ children, in which case it is $z$. The root-removal product rule for exponential generating functions therefore gives
$$
 \partial_t F_d(t,z)=\Phi_d(F_d(t,z),z),\qquad F_d(0,z)=0.          \tag{3}
$$
This standard increasing-tree construction is already explicit in Bergeron–Flajolet–Salvy (1992), Theorem 1, eqs. (7)–(8); here the polynomial coefficients retain the mark needed for uniform ties.

Mark one degree-$d$ vertex $v$ and record its entire fringe size by $u$. Define
$$
 G_d(t,z,u)=\sum_{k\ge1}\frac{t^k}{k!}
   \sum_{\substack{T\text{ on }[k]\\\text{each child degree}\le d}}
          z^{N_d(T)}
   \sum_{\substack{v\in T\\\deg(v)=d}}u^{|T(v)|}.
$$
It is a polynomial in $z,u$ at each power of $t$, and is divisible by $z$. There are two possibilities for its distinguished vertex.

If it is the root, that root has exactly $d$ children. Its weight is $zu$ and *every* vertex in each child subtree must contribute a factor of $u$. The derivative in $t$ removes the smallest label only, so the resulting term is $zu F_d(ut,z)^d/d!$. If the marked vertex is not the root, exactly one child subtree contains it; the other child subtrees have generating function $F_d(t,z)$, and only the exceptional one has generating function $G_d(t,z,u)$. For a root with $j$ children the unordered-forest factor is $j/j!$, multiplied by the root weight. Summing these terms gives the derivative $\partial_w\Phi_d(F_d(t,z),z)$ times $G_d$. Consequently
$$
 \partial_t G_d
 =(\partial_w\Phi_d)(F_d,z)G_d
       +\frac{zu F_d(ut,z)^d}{d!},\qquad G_d(0,z,u)=0.           \tag{4}
$$
In each instance the factorial normalization follows from distributing the remaining labels among the disjoint child trees, retaining their relative order; choosing a child containing the mark is unambiguous. Equation (4) includes the case $d=1$.

Write $\Phi=\Phi_d$, $F=F_d$, $G=G_d$ for brevity. By (3), the derivative of $\Phi(F(t,z),z)$ in $t$ is $(\partial_w\Phi)(F,z)\Phi(F,z)$. The factor $\Phi(F,z)$ is a unit. Dividing by it and integrating the inhomogeneous first-order equation (4) gives
$$
 \frac{G(t,z,u)}{z}=
   \Phi(F(t,z),z)
   \int_0^t \frac{u F(us,z)^d}{d!\,\Phi(F(s,z),z)}\,ds .         \tag{5}
$$
Here $G/z$ means its formal polynomial quotient, which is defined also at $z=0$. There is no singular endpoint in the tie integral below.

### Uniform, rather than size-biased, maximum-degree selection

For a fixed tree with $\max_v\deg(v)=d$, there are $N_d(T)\ge1$ tied vertices. In $G/z$ the coefficient contributed by each tied vertex is weighted by $z^{N_d(T)-1}$. The elementary identity
$$
 \int_0^1 z^{r-1}\,dz=1/r\qquad(r\ge1)
$$
assigns precisely its conditional selection probability. A tree with maximum degree less than $d$ has no distinguished degree-$d$ vertex, and one with maximum degree greater than $d$ was excluded at the start. Thus all trees and tie orders are weighted exactly as required. Since there are $(n-1)!$ equally likely labelled trees while the coefficients of the exponential generating function have denominator $n!$, the normalization is $n$, not $1/n$ or $n!$. We have proved
$$
 \Pr(S_n=m,D_n=d)
    =n[t^n u^m]\int_0^1\frac{G_d(t,z,u)}{z}\,dz.                \tag{6}
$$
The integral in this display and (1) is ordinary integration of each polynomial coefficient in $z$, so exchange with fixed coefficient extraction is immediate. The distinction between tie-uniform selection and sampling a marked pair from all trees is essential: the latter would bias the tree probabilities by $N_d(T)$.

### Elimination of the tree generating functions

Equation (3) implies $I_d(F_d(t,z),z)=t$, so $F_d$ is the compositional inverse of $I_d$. This inversion is well-defined formally because $I_d(w,z)=w+O(w^2)$; its coefficients are in $\mathbb Q[z]$. Write $I=I_d,J=J_d$. For $k=m-1\ge d$, the formal Lagrange–Bürmann coefficient formula gives
$$
 [s^{m-1}]\,F(s,z)^d/d!
    =\frac{d}{d!(m-1)}[w^{m-1-d}]J(w,z)^{m-1}
    =C_{d,m}(z).                                                \tag{7}
$$
The corresponding coefficient is zero for $m-1<d$, because a degree-$d$ root has $d$ nonempty child trees. In (5),
$$
 [u^m]\,u F(us,z)^d/d!=C_{d,m}(z)s^{m-1}.
$$
Substitute this identity into (5). In the integral, substitute $s=I(y,z)$, hence $ds=dy/\Phi(y,z)$, $F(s,z)=y$. The upper endpoint becomes $F(t,z)$, so (5) yields
$$
 [u^m]\frac{G_d(t,z,u)}{z}
       =C_{d,m}(z)\,\Phi(F(t,z),z)\, H_{d,m}(F(t,z),z)
       =C_{d,m}(z)\,F_d'(t,z) H_{d,m}(F(t,z),z).               \tag{8}
$$
All substitutions are identities of formal series, justified by formal chain differentiation together with the vanishing lower endpoint. For any formal series $H(w,z)$ let $B(w,z)=\int_0^w H(y,z)\,dy$. Another application of Lagrange–Bürmann, now to $B(F)$, gives for $n\ge0$
$$
 \begin{aligned}
 [t^n]F'(t,z)H(F(t,z),z)
    &=(n+1)[t^{n+1}]B(F(t,z),z)\\
    &=[w^n]B'(w,z)J(w,z)^{n+1}\\
    &=[w^n]H(w,z)J(w,z)^{n+1}.
 \end{aligned}                                                  \tag{9}
$$
Combining (6), (8) and (9) proves (1). When $n\ge2$ a tree has at least one edge so $D_n\ge1$, and the chosen fringe necessarily contains its $D_n$ children and itself, so $S_n\ge D_n+1$. This proves the claimed support and summation (2). The $n=1$ case has one tree and one eligible vertex. No further assumptions on ties or the label of the selected vertex are used. $\square$

## Exact finite evaluation

For one fixed $n$, truncate $I_d$ through $w^{n+1}$ and all remaining series through $w^n$. If a unit series is $A(w)=1+\sum_{j\ge1}a_j(z)w^j$, the coefficients of its formal reciprocal to order $n$ are explicit by
$$
 A(w)^{-1}\equiv\sum_{\ell=0}^n
       \bigl(-\sum_{j=1}^n a_j(z)w^j\bigr)^\ell
                \pmod{w^{n+1}},
$$
or by the usual convolution $r_0=1,\ r_k=-\sum_{j=1}^k a_j r_{k-j}$. All powers in (1) are nonnegative integers at most $n+1$. Compute them by repeated multiplication of truncated polynomials. Integrating a monomial $a z^r w^s$ in $w$ replaces it by $a z^r w^{s+1}/(s+1)$; the last integral in $z$ replaces $z^r$ by $1/(r+1)$.

This really is a polynomial-arithmetic-size coefficient calculation rather than a sum over all labelled trees: each coefficient in $\Phi_d(w,z)$ has $z$-degree at most its $w$-degree; that property is preserved by multiplication and inversion of a unit series. Dividing $I_d(w,z)$ by $w$ preserves the property since the integral shifts each $w$-degree upward by one. The series $H$ results from products, a reciprocal and a formal integration, all of which preserve it. Hence all truncated coefficient polynomials, including $C_{d,m}$ and its final product with the extracted coefficient, have $z$-degree bounded by $2n+2$. A direct rational-arithmetic implementation therefore manipulates only $O(n^2)$ rational coefficients at a time; each truncated convolution or reciprocal and each power by at most $n+1$ such multiplications takes polynomially many arithmetic operations. There are fewer than $n^2$ $(m,d)$ pairs. No assertion about optimized bit complexity is needed.

For example, the two recursive trees on three vertices consist of a chain and a two-child star. In the chain the two maximal-degree vertices have degree 1 and fringe sizes 2 and 3; in the star just the root has maximal degree 2. Consequently the joint masses $(m,d)=(2,1),(3,1),(3,2)$ are $1/4,1/4,1/2$, respectively. Formula (1) gives these exactly.

## Relation to previously established work

The classical increasing-tree differential equation and inversion (3) are not new: see François Bergeron, Philippe Flajolet and Bruno Salvy, “Varieties of Increasing Trees,” CAAP 1992, LNCS 581, pp.25–50, [primary PDF, Thm.1, pp.29–30 (PDF pp.5–6)](https://algo.inria.fr/flajolet/Publications/BeFlSa92.pdf#page=5). Their nonplane root-degree function carries $1/j!$ and treats bounded degrees directly. The use of a pointed fringe statistic also belongs to the standard enumerative framework: Louisa Seelbach Benkner and Stephan Wagner, *Distinct Fringe Subtrees in Random Trees*, Algorithmica (2022), [DOI 10.1007/s00453-022-01013-y](https://doi.org/10.1007/s00453-022-01013-y), §4 increasing trees, Lemma 3 and root degree generating functions, studies unconditioned fringe counts, not selection among maximal-degree ties. The contribution here is specifically the combined degree-cap, fringe point, exact uniform-tie normalization, and extraction yielding (1).

The unmarked cap equation and its inverse are already explicit in Goh–Schmutz (2002), §2, Lemmas 4–5. The general marked additive-toll equation and integrating-factor method also occur in [Wagner (2015), §4.1, Eq. (5)](https://doi.org/10.1017/S0963548314000443) for unrestricted recursive trees and in [Ralaivaosaona–Wagner (2019)](https://doi.org/10.1017/S0963548318000585) for increasing trees. Neither computes the reciprocal multiplicity of the maximal-degree tie class. The earlier literature on recursive-tree maxima also gives the maximum-degree law or asymptotic joint depth/label information, for example W. M. Y. Goh and E. Schmutz, *Limit distribution for the maximum degree of a random recursive tree*, J. Comput. Appl. Math. 142 (2002), 61–82, [DOI 10.1016/S0377-0427(01)00460-5](https://doi.org/10.1016/S0377-0427(01)00460-5); L. Addario-Berry and L. Eslava, *High degrees in random recursive trees*, Random Structures Algorithms 52 (2018), 560–575, [arXiv:1507.05981](https://arxiv.org/abs/1507.05981); L. Eslava, *Depth of vertices with high degree in random recursive trees*, ALEA 19 (2022) 839–857, [primary PDF](https://alea.math.cnrs.fr/articles/v19/19-33.pdf); and B. Lodewijks, *On joint properties of vertices with a given degree or label in the random recursive tree*, Electron. J. Probab. 27 (2022), no.149, [DOI 10.1214/22-EJP877](https://doi.org/10.1214/22-EJP877), [arXiv:2204.09032v2, §1](https://arxiv.org/pdf/2204.09032v2#page=1). These are not fringe-size distributions, despite fixing or ranking large degree. The last paper explicitly states the joint degree, depth, birth label and distance scope.

Most closely related is the same authors' second paper, *A degree-biased cutting process for random recursive trees*, [arXiv:2408.05168v1, 9 August 2024, pp.2–3, Propositions 1.2–1.3, Eq.(1)](https://arxiv.org/pdf/2408.05168v1#page=3). It gives an exact fringe-size law and splitting property for a vertex sampled as the parent of a uniformly chosen edge: it is selected with weight its child degree divided by $n-1$, not conditioned to have maximal child degree. The text itself contrasts the two selection rules. Laura Eslava, Marco L. Ortiz and Minmin Wang's $k$-cut sequel, *Fluctuations in the k-cut numbers of random recursive trees*, [arXiv:2611.32740v1, November 2026, §1 p.1](https://arxiv.org/pdf/2611.32740v1#page=1), uses independent edge Poisson clocks and treats the fluctuations of the number of cuts in that different model. Richard Coll Josifov, Luc Devroye and Gábor Lugosi, *A study of centrality measures in random recursive trees* (2026), [author PDF, §5 p.28](https://luc.devroye.org/CollJosifov%2BDevroye%2BLugosi-Centrality-2026.pdf#page=28), explicitly cites Eslava–López–Ortiz and studies the degree center, root rank, its label and root distance; their usual (undirected) degree ranking is not the source's exact child-degree tie statistic. The cited section is not a fringe-size distribution.

Two later papers by Zixuan He, both dated 14 December 2026, directly solve different questions in the same original article. Their contributions are distinct:
- *Actual root-cut counts under degree-targeted deletion*, [WRS-P009673-v1, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009673/v/1/paper.pdf#page=2), solves the asymptotic growth rate of the actual number of cuts before the root. It does not derive the distribution (1).
- *Shapes and thresholds in the forest induced by high-degree vertices*, [WRS-P009674-v1, §2 Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009674/v/1/paper.pdf#page=2), gives an exact conditional parent-list sampler and an explicit degree-vector mass $\prod_{j=2}^n a_j/((n-1)!\prod_i d_i!)$, where $a_j$ is its available slot count. This supplies the distribution of the entire induced top-rank forest. Its sampled parent lists also determine any statistic of the original tree, including (by simulation or full marginalization) a fringe size. These exact sampling, degree-vector enumeration and conditioning results are thus antecedents, not contributions of the present formula. The formula (1) is instead a direct univariate-degree-cap computation of the first-ranked vertex's **marginal fringe-size law**, requiring no exponential-dimensional degree-vector summation or parent-list enumeration. The cited theorem's last assertion concerning nearest-selected ancestors still has only selected vertices and is not the fringe in the full original tree. The other results of that paper concern sparse induced components and pattern counts, not (1).

## AI Usage

OpenAI Dot developed the finite coefficient formula, proof and exposition.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the original question, mathematical proof and relevant prior work; the second review was blind to the first.
