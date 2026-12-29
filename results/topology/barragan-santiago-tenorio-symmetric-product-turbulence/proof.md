# Turbulence of symmetric product maps does not imply turbulence on a continuum (2016)

Alexey Kravatskiy

Research led by OpenAI Dot.

## The questions
A continuous surjection $f:X\to X$ on a compact metric space is called turbulent if there exist compact sets $K,L$, each having more than one point, with $|K\cap L|\le1$ and
$
 K\cup L\subset f(K)\cap f(L).
$
For a continuum $X$, denote by $F_n(X)$ the nonempty subsets of $X$ of cardinality at most $n$, with the Hausdorff metric. Write $F_n(f)(A)=f(A)$ and $SF_m^n(X)=F_n(X)/F_m(X)$ for $n>m\ge1$. The induced quotient map $SF_m^n(f)$ satisfies $SF_m^n(f)q=qF_n(f)$, where $q$ is the quotient map. In particular $SF_1^n=SF_n$ is the symmetric product suspension.

Barragán, Santiago-Santos and Tenorio ([Questions 5.7(i), (iii), p. 472](https://hrcak.srce.hr/file/250864#page=20)) asked whether turbulence of $F_n(f)$ or of $SF_n(f)$ implies turbulence of $f$. They later posed the same question for $SF_m^n(f)$ in [Question 4.6(iii), p. 33](https://polipapers.upv.es/index.php/AGT/article/download/11807/12423/54584#page=17). Illanes and Martínez-de-la-Vega ([Example 5.2](https://polipapers.upv.es/index.php/AGT/article/download/17492/15426/88484#page=7)) gave a counterexample on a disconnected compact metric space for $n=2$. We extend their example to a continuum and to all finite symmetric product quotients.

**Theorem.**
There is a path-connected plane continuum $X$ and a continuous surjection $f:X\to X$ which is not turbulent, although $F_n(f)$ is turbulent for every $n\ge2$ and $SF_m^n(f)$ is turbulent for every $n>m\ge1$.


## A fiber criterion
Suppose $T:Y\to Y$ is continuous on a compact metrizable space and $h:Y\to H$ is continuous into a Hausdorff space, with $hT=h$. Then $T$ is turbulent if and only if its restriction to some fiber of $h$ is turbulent. One implication follows by inclusion. For the other, suppose $K,L$ are turbulent witnesses, and put $K_z=K\cap h^{-1}(z)$, $L_z=L\cap h^{-1}(z)$. The fiber sets are compact; every point of their union has a preimage in both $K_z$ and $L_z$, since $hT=h$. Thus
$
 K_z\cup L_z\subset T(K_z)\cap T(L_z),\qquad |K_z\cap L_z|\le1.
$
If any union has two or more points, each of the two sets has two or more points and these witness turbulence of the fiber restriction. Otherwise every nonempty union is a common singleton: its preimages in both sets must be that point. This gives $K=L$ and $|K|\le1$, a contradiction.

## The disconnected example
For completeness we reproduce the construction of Illanes and Martínez-de-la-Vega ([Example 5.2, p. 241](https://polipapers.upv.es/index.php/AGT/article/download/17492/15426/88484#page=7)). Let $Z=\{0\}\cup\{1/k:k\ge1\}$, and for $j\ge1$ write $a_j=1/(3j-2)$, $b_j=1/(3j-1)$ and $c_j=1/(3j)$. Define $g:Z\to Z$ by
$
 \begin{aligned}
 g(0)&=0,&
 g(a_{2j-1})&=c_j,&g(a_{2j})&=b_j,\\
 g(b_{2j-1})&=g(c_{2j-1})=g(b_{2j})=g(c_{2j})=a_j.
 \end{aligned}
$
Every point has a preimage; continuity at the only nonisolated point $0$ follows because the output indices tend to infinity as the input indices do.

To verify non-turbulence, suppose $U=K\cup L$ is the union of hypothetical witnesses. Each point of $U$ has a preimage in $K$ and in $L$. A point $b_k$ or $c_k$ in $U$ has a unique preimage $a_j$, with $j=2k$ or $j=2k-1$, respectively, so $a_j\in K\cap L$. If $j\ge2$, a preimage of $a_j$ in $K$ belongs to $\{b_{2j-1},c_{2j-1},b_{2j},c_{2j}\}$. This preimage is in $U$, and its own unique preimage is an $a_i$ with $i\ge4j-3>j$, also in $K\cap L$. This is impossible. Thus $b_k$ and $c_k$ are excluded except possibly $c_1$. All $a_j$ for $j\ge2$ are excluded because their preimages are among the excluded points. In $\{0,a_1,c_1\}$ the points $a_1,c_1$ have only each other as preimages. If either is in $U$, both lie in $K\cap L$, a contradiction. Hence $U\subset\{0\}$, which is impossible.

Now define two subsets of $F_2(Z)$ by
$
 P=\{\{a_j,b_j\}:j\ge1\}\cup\{\{0\}\},\qquad
 Q=\{\{a_j,c_j\}:j\ge1\}\cup\{\{0\}\}.
$
Both are compact and nondegenerate, with intersection $\{\{0\}\}$. Under $F_2(g)$ each even-indexed pair in either family maps to $\{a_j,b_j\}$, and each odd-indexed pair maps to $\{a_j,c_j\}$, where the original index is $2j$ or $2j-1$. The singleton $\{0\}$ is fixed. It follows that
$
 P\cup Q\subset F_2(g)(P)\cap F_2(g)(Q).
$

## Passing to a continuum
Form the cone over $Z$ as a subset of the plane,
$
 X=\{(tz,t):z\in Z,\ 0\le t\le1\}.
$
This is compact as a continuous image of $Z\times[0,1]$; every point is joined to the origin by a line segment, so $X$ is path connected. Define $f(tz,t)=(tg(z),t)$ for $t>0$, and $f(0,0)=(0,0)$. At positive height the pair $(x,t)$ recovers $z=x/t$, hence $f$ is continuous there. At the apex both coordinates go to zero uniformly in $z$, since $g(Z)\subset[0,1]$. It is onto. The height $h(x,t)=t$ is a first integral: each positive fiber is conjugate to $g$, and the zero fiber is a singleton. The fiber criterion shows $f$ is not turbulent.

For any $n\ge2$, the continuous injection $J:F_2(Z)\to F_n(X)$ given by $J(A)=\{(z,1):z\in A\}$ intertwines $F_2(g)$ and $F_n(f)$. Its image is contained in the top fiber. The sets $J(P),J(Q)$ inherit compactness, nondegeneracy, the one-point intersection and the covering inclusion, proving turbulence of $F_n(f)$.

Fix $n>m\ge1$. Take $m-1$ distinct heights strictly between zero and one and let $M$ be the set of points $(0,t)$ at those heights (empty for $m=1$). All these points are fixed by $f$ and lie outside the top fiber. Put
$
 J_m(A)=M\cup J(A).
$
This is a continuous injection because intersection with the top fiber recovers $A$; adding the fixed finite set is continuous in the Hausdorff metric. We have $J_mF_2(g)=F_n(f)J_m$. A two-point set maps to an $(m+1)$-point set, while a singleton maps to an $m$-point set. Hence $qJ_m(P)$ and $qJ_m(Q)$ are compact nondegenerate sets whose only common point is the collapsed class of $F_m(X)$. Equivariance transfers the covering inclusion to the induced quotient map. These sets witness its turbulence. This completes the proof and answers the three stated questions negatively.

## AI Usage and Reviewers

The research and preparation of this note were led by OpenAI Dot. An independent OpenAI Dot agent checked the proofs, the original question statements, and the distinction from the 2022 disconnected example.

## AI Reviewers

The note was independently reviewed.
