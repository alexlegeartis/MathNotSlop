# A Sharp Threshold for Finite-Choice Projections (2024)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

Let $2\le m<n$ and let $K,K_1,\ldots,K_t$ be convex bodies in $\mathbb R^n$. In Problem 3.4, Soltan assumes that for each $m$-dimensional linear subspace $L$, the orthogonal projection of $K$ on $L$ is a translate (respectively a direct homothet) of the corresponding projection of some $K_i$. The reference may depend on $L$. He asks:

> Is it true that $K$ is a translate (directly homothetic copy) of one of the sets $K_1,\ldots,K_t$?
>
> [Soltan (2024), Problem 3.4, p. 143](https://matematicas.unex.es/~extracta/Vol-39-2/910_Soltan_JL.pdf#page=9).

**Theorem.** In both formulations, the conclusion holds for $t\le m$. For every $2\le m<n$ it fails with $t=m+1$, even with exact equality of the selected projections. Thus $m+1$ is the least possible number of reference bodies in a counterexample.

## Matching on an open set of planes

Write $h,h_i$ for the support functions of $K,K_i$. A projection on $L$ matches reference $i$ precisely when $h|_L=\alpha h_i|_L+\ell$ with $\ell$ linear on $L$, where $\alpha=1$ for translations and $\alpha>0$ for direct homotheties. In the latter case $\alpha$ equals
$$r_i(v)=\frac{h(v)+h(-v)}{h_i(v)+h_i(-v)}\qquad (v\in L\setminus\{0\}).$$
The denominator is positive. Matching is closed in every Grassmannian: near a fixed plane choose continuously varying orthonormal frames, read $\alpha$ from the width in the first coordinate (or set it to $1$), and read $\ell$ on the basis by subtraction. Taking limits preserves the support-function equation. Matching also restricts to every smaller subspace.

**Local lemma.** If every two-plane in a neighborhood of a two-plane $P$ matches reference $i$, then near every nonzero $v\in P$ one has $h=\alpha h_i+\ell$, with $\alpha$ constant and $\ell$ a linear form on $\mathbb R^n$. In the direct-homothety case, $r_i$ is locally constant there.

*Proof.* Take $w\in P$ independent of $v$ and sufficiently small balls about $w$ and $v$. Every pair $x,y$ from the respective balls spans a plane in the neighborhood. In the direct-homothety case all these matches have the same scale $\alpha$: $r_i(x)=r_i(y)$ for every such pair. For translations take $\alpha=1$. The function $f=h-\alpha h_i$ is linear on those spans, so $f(x+y)=f(x)+f(y)$ there. Fix $x=x_0$ in the first ball. Comparing $(x_0+s,y)$ and $(x_0,y+s)$ shows that, for $y$ in a smaller ball and for small $s$,
$$f(y+s)-f(y)=f(x_0+s)-f(x_0).$$
The right side is continuous and locally additive in $s$, by taking successive increments on the left. It is linear near zero by the continuous Cauchy equation: apply it along each coordinate axis, then add the coordinate increments. Thus $f$ is affine near $v$. Comparing $v$ and $(1+\delta)v$ for small $\delta$ and using positive homogeneity shows that the affine constant is zero.

## A simultaneous mismatch

Suppose $K$ does not match $K_i$ globally. We first find a linear subspace $E_i$ of codimension at least two such that every nonzero $v\notin E_i$ is contained in some two-plane mismatching $i$. If direct homotheties are being considered and $r_i$ is nonconstant, take $E_i=\{0\}$: choose a direction with width ratio different from $r_i(v)$ and span it with $v$.

In the other cases set $f=h-\alpha h_i$, where $\alpha$ is the constant width ratio for direct homotheties and is $1$ for translations. Matching is exactly linearity of $f$ on the plane. Let
$$D=\{u:\ f(x+su)=f(x)+s f(u)\ \text{for all }x\in\mathbb R^n,\ s\in\mathbb R\}.$$
It is a linear subspace: shifts in two such directions compose, and the defining equality gives $f(u+u')=f(u)+f(u')$ and $f(su)=s f(u)$. It is proper because $f$ is not globally linear. If every two-plane containing $v$ had linear restriction, then the identity defining $D$ would hold for every $x$ by a plane containing $v$ and $x$. Thus for codimension at least two take $E_i=D$. If $D$ has codimension one, choose $e$ transverse to $D$ and write $f(d+se)=f(d)+f(se)$. The restriction to $D$ is linear, and the two slopes of $s\mapsto f(se)$ differ, since $f$ is not globally linear. Every plane not contained in $D$ therefore has a nonlinear restriction; through any nonzero $v$ one can choose such a plane. Take $E_i=\{0\}$ in this case.

Now suppose neither of two references matches globally, while every two-plane matches one of them. Through any $v\notin E_1$, take a plane mismatching reference 1. That mismatch is open, so every nearby two-plane matches reference 2. By the local lemma, $\mathbb R^n\setminus E_1$ is covered by neighborhoods on which $h$ differs from a direct multiple of $h_2$ by a linear form (in the translation case the multiple is always $1$). The complement is connected, as $E_1$ has codimension at least two. In the homothety case the locally constant ratio $r_2$ is thus one constant $\alpha$ on the complement. The local linear forms of $h-\alpha h_2$ now agree on overlaps, and hence give one linear form on the connected complement. Continuity extends this identity across $E_1$, a contradiction. Hence some two-plane mismatches both references.

Inductively assume $t\ge3$ references all mismatch globally. Choose a $(t-1)$-plane mismatching the first $t-1$ references. Perturb it if necessary, retaining the mismatches by openness, until it contains a nonzero vector $v\notin E_t$. A plane contained in the proper subspace $E_t$ can always be tilted out of it. Adjoin a mismatching two-plane for reference $t$ through $v$. The combined span has dimension at most $t$, and mismatches all references. Enlarge it to a $t$-plane if necessary. The induction starts with the two-reference argument, and for a single reference the first part of this section supplies a mismatching two-plane. If $t\le m$, enlarge to an $m$-plane. Its failure to match any reference proves the rigidity assertion.

## A counterexample with \(m+1\) references

Let $K=B$ be the Euclidean unit ball, choose orthonormal vectors $e_1,\ldots,e_{m+1}$ and $1<c<\sqrt{(m+1)/m}$. Set $K_i=\operatorname{conv}(B\cup\{ce_i\})$. For every $m$-plane $L$,
$$\sum_{i=1}^{m+1}\|P_L e_i\|^2\le\operatorname{tr}P_L=m.$$
Some $i$ therefore has $\|P_L e_i\|\le\sqrt{m/(m+1)}$. The projected spike $cP_L e_i$ is inside $P_L B$, and $P_L K_i=P_L B$. But $K_i$ is not a ball: its support function equals $1$ on a nonempty open subset of the sphere, which for a ball forces center zero and radius $1$, yet $h_i(e_i)=c>1$. Hence no $K_i$ globally matches $B$ under either formulation. This proves sharpness.

## Related Work

The one-reference direct-homothety theorem is classical. [Soltan, Theorem 3.3](https://matematicas.unex.es/~extracta/Vol-39-2/910_Soltan_JL.pdf#page=9), credits Hadwiger (*Elemente der Mathematik* 18, 1963, 97–98) and Rogers (*Portugaliae Mathematica* 24, 1965, 99–103), and raises the finite-choice question immediately afterward. The proof here addresses the possibility that the matching reference changes from plane to plane. Targeted literature checks through December 2026 did not identify an earlier answer to this finite-choice question.

## AI Usage

OpenAI Dot developed the local support-function argument and simultaneous-mismatch induction, as well as the sharp projected-spike counterexample. The proof does not rely on computer search or formal verification.

## AI Reviewers

An independent OpenAI reviewer checked the original problem, the local additivity and connectedness arguments, the induction, and the exact spike projection bound.
