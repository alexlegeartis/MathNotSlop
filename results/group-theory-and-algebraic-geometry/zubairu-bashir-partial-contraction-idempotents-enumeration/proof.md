# Counting idempotent partial contractions of a finite chain (2018)

Note 2288. First published 29 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

An exact generating function counts idempotent partial contractions by chain length, image size and domain size, answering Zubairu and Bashir Ali (2018) and their 2021 partial-contraction refinement. The fixed set separates two independent tails; a rational matrix generating function for them gives a finite coefficient recurrence, with no monotonicity or injectivity restrictions.

M. M. Zubairu and Bashir Ali [4, Question (2), p. 379] asked for the number of idempotent partial contractions of a finite chain. In their follow-up [5, p. 240], they left the image-size counts for $3\le r\le n-3$ open for partial and full contractions. We count all idempotents of the partial semigroup by both sizes.

Let $[n]=\{1,\ldots,n\}$ for $n\ge1$, and let $CP_n$ be the semigroup of partial maps $f:D_f\to[n]$ satisfying

$$
 |f(a)-f(b)|\le |a-b|\qquad(a,b\in D_f).
$$

We include the empty map. A map is idempotent if $f^2=f$ as a partial map. Write $e_{n,r,k}$ for the number of these idempotents with image size $r$ (height) and domain size $k$ (width). We also allow $n=0$, when only the empty map occurs.

For a nonempty finite set $T\subseteq\{0,\ldots,D\}$ containing both $0$ and $D$, put

$$
 G_T(x)_{ij}=\frac{x^{\max(1,|i-j|)}}{1-x}\quad(i,j\in T),
 \qquad H_T(x,v)=\frac1{1-x}(I-vG_T(x))^{-1}\mathbf1.
$$

Write $H_{T,i}$ for coordinate $i\in T$. Since $G_T(0)=0$, the formal matrix inverse exists over $\mathbb Z[u,v][[x]]$. The recurrence below gives counting coefficients in $\mathbb N[u,v]$ using addition and multiplication only.

**Theorem 1.** The bivariate generating function in image size and domain size, with chain length marked by $x$, is

$$
\begin{split}
 E(x,u,v)&=\sum_{n\ge0}\sum_{r,k=0}^n e_{n,r,k}x^nu^rv^k\\
 &=\frac1{1-x}+
 \sum_{D\ge0}\ \sum_{\substack{T\subseteq\{0,\ldots,D\}\\0,D\in T}}
 (uv)^{|T|}x^{D+1}H_{T,0}(x,v)H_{T,D}(x,v).
\end{split}
\tag{1}
$$

In particular $|E(CP_n)|=[x^n]E(x,1,1)$. All sums in (1) are locally finite in $x$.

**Proof.** A partial self-map is idempotent if and only if it fixes every point in its image. Indeed, equality $f^2=f$, including equality of domains, means that whenever $f(a)$ is defined, $f(f(a))$ is defined and equals $f(a)$. Conversely, these two facts give equality of the partial maps. Consequently the image and the set of fixed points coincide. An empty image gives precisely the empty map.

Fix a nonempty fixed-point set $S$, and let $a=\min S$ and $b=\max S$. If a defined position $z$ lies between $a$ and $b$, the inequalities against the two fixed endpoints give

$$
 f(z)\le a+(z-a)=z,\qquad f(z)\ge b-(b-z)=z.
$$

Thus every defined position between $a$ and $b$ is fixed. This is the relative convexity proved in [5, Theorem 3, p. 235]. In particular every position of the interval not in $S$ is undefined.

Let $\ell=a-1$, $m=n-b$, $D=b-a$ and use the normalized set $T=S-a$. Then $n=\ell+D+1+m$, and $0,D\in T\subseteq\{0,\ldots,D\}$. The positions in the central interval are now completely determined. The only remaining choices are the partial maps on the tails of lengths $\ell$ and $m$ to the left and right, with values in $S$.

Describe a tail of length $L$ from an anchor whose label in $T$ is $i$ by a partial assignment of positions at distances $1,\ldots,L$ to labels in $T$. Require the contraction inequalities between all defined tail positions and the anchor at distance zero, and between all pairs of defined tail positions. Two such tails starting at the left and right anchors can be combined independently. To see this, within either tail the contraction property is exactly the one just imposed, and central points are fixed. For a point $p<a$ in the left tail and a central fixed point $c\in S$, the image distance is at most

$$
 |f(p)-a|+|c-a|\le(a-p)+(c-a)=c-p.
$$

The right tail and central point inequality follows the same way, using $b$. Finally for points $p<a$ and $q>b$, one has

$$
 |f(p)-f(q)|\le |f(p)-a|+(b-a)+|b-f(q)|
 \le (a-p)+(b-a)+(q-b)=q-p.
$$

This verifies all pairs in the combined domain. Every chosen label belongs to the fixed set, so the resulting partial map is idempotent. Conversely restriction of every idempotent with fixed set $S$ gives precisely these two tails: the restrictions and their combination are inverse constructions. Their selected positions, together with the central fixed points, are disjoint and exhaust the domain.

For each label $i\in T$ write $h_{T,i}(L;v)$ for the polynomial counting admissible tails of length $L$, with a factor $v$ for each selected position. There is one tail without selected positions, with weight 1. Otherwise let $s\in\{1,\ldots,L\}$ be its first selected distance, with label $j\in T$. Necessarily $|i-j|\le s$. The rest of the tail, shifted by $s$, is an admissible tail of length $L-s$ anchored at $j$. Conversely any such remaining tail can be combined with the first point. The inequalities involving the original anchor follow by the triangle inequality through label $j$, since the respective distances from the anchor add. All remaining inequalities hold by admissibility of the shorter tail. The first point and the shorter tail uniquely recover the original tail, and the number of selected points increases by one. Hence

$$
 h_{T,i}(0;v)=1,\qquad
 h_{T,i}(L;v)=1+v\sum_{s=1}^L\sum_{\substack{j\in T\\|i-j|\le s}}
 h_{T,j}(L-s;v).
\tag{2}
$$

This gives a finite induction, including empty tails.

Write $H_i=\sum_{L\ge0}h_{T,i}(L;v)x^L$. Taking coefficients using (2) gives

$$
 H_i=\frac1{1-x}+v\sum_{j\in T}\frac{x^{\max(1,|i-j|)}}{1-x}H_j.
$$

As the matrix multiplying $H$ after moving the sum to the left has constant coefficient $I$, its determinant has constant coefficient 1 and is a unit. Solving this formal linear system gives exactly $H=H_T(x,v)$.

For fixed $T$ and tail lengths, the choices of the two tails contribute $h_{T,0}(\ell;v)h_{T,D}(m;v)$. The $|T|$ central fixed points contribute $(uv)^{|T|}$. The central interval has length $D+1$ and contributes $x^{D+1}$. For each pair $\ell,m$ there is exactly one placement of $T$ in a chain of length $\ell+D+1+m$. Summing over the lengths therefore gives the corresponding term in (1). Every nonempty fixed set yields a unique triple $(D,T,\ell)$ within a given chain, and conversely every allowed triple gives a fixed set by translation. The empty map contributes $1/(1-x)$. Since spans $D\ge n$ cannot contribute to $[x^n]$, the expression is locally finite. This proves (1).

Normalized sets correspond to positive gap vectors: for $T=\{0=s_1<\cdots<s_r=D\}$ the gaps are $d_j=s_{j+1}-s_j$, and their partial sums recover $T$, including the singleton $r=1,D=0$. $\square$

## Finite coefficient formulas

For $r>0$, the width polynomial is

$$
 \sum_{k=r}^n e_{n,r,k}v^k=
 v^r\sum_{D=0}^{n-1}\sum_{\substack{T\subseteq\{0,\ldots,D\}\\0,D\in T,\,|T|=r}}
 \sum_{\ell=0}^{n-1-D}h_{T,0}(\ell;v)h_{T,D}(n-1-D-\ell;v).
\tag{3}
$$

At $r=0$ it is 1. The weights on the left are precisely obtained by extracting the coefficient of $u^r v^k$ in $[x^n]E$, since the exponent of $u$ is the image size and the exponent of $v$ the number of defined positions. A fixed point is defined, so $r\le k\le n$. At height $r=n$ all points are fixed; the identity is the only map.

For a shape of height $r$, (2) at $v=1$ takes $O(n^2r^2)$ arithmetic operations in increasing order of $L$. For $n\ge1$ there are $1+\sum_{D=1}^{n-1}2^{D-1}=2^{n-1}$ shapes of span $D<n$, by freely choosing the internal positions. The convolution and width-polynomial work (degree at most $n$) are polynomial per shape. This gives a singly exponential times polynomial arithmetic bound, rather than enumerating all $(n+1)^n$ partial maps, not a polynomial-time bound.

A shape of height one is the singleton with span zero. All choices of tail domain are allowed, with only one possible label, so $h_{\{0\},0}(L;v)=(1+v)^L$. Its series is $1/(1-(1+v)x)$, and (3) becomes $nv(1+v)^{n-1}$ for $n\ge1$ (zero for $n=0$). The rank-one polynomial is the binomial sum in [5, Remark 11, p. 239] with each term marked by its width. Its value at $v=1$ also recovers [2, Corollary 2.12], since rank-one maps are automatically order-preserving.

For height two the shape is exactly $T=\{0,D\}$ for a positive $D$. Swapping labels exchanges the tails. The equal row sums of $G_T$ are $(x+x^D)/(1-x)$, so the scalar transfer equation gives

$$
 H_{T,0}=H_{T,D}=\frac1{1-(1+v)x-vx^D}.
$$

The image-size-two part of (1) is consequently

$$
 (uv)^2\sum_{D\ge1}\frac{x^{D+1}}{(1-(1+v)x-vx^D)^2}.
$$

Evaluating the finite recurrence gives the following initial totals:
    
| $n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\lvert E(CP_n)\rvert$ | 1 | 2 | 6 | 21 | 74 | 262 | 925 |

| $n$ | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| $\lvert E(CP_n)\rvert$ | 3287 | 11753 | 42349 | 153723 | 562143 | 2070335 |

The recurrence is proved correct in Lean. The totals for $n=0,\ldots,5$ have explicit kernel numeral proofs; those for $n=6,\ldots,12$ are `#eval` evaluations only. A separate recurrence diagnostic gives the height totals $(1,32,32,8,1)$ at $n=4$ and $(1,192,466,202,53,10,1)$ at $n=6$; these lists are not individually kernel-checked. None of these evaluations is an input to the general proof.

## Related work and scope

The fixed-set characterization and relative convexity are in [5, p. 235, Theorem 3]; that follow-up counts heights $n-1,n-2$ (Theorem 9), rank one (Remark 11) and treats height two with width at least $n-1$ (Theorem 12). There is a discrepancy between the printed statement of their [Theorem 12, p. 239](https://dergipark.org.tr/en/download/article-file/1307229#page=7) and its proof. For $n\ge4$, the printed height-two, width-at-least-$n-1$ formula is

$$
 (n-1)^{n-2}+(n-2)^2 2^{n-3},
$$

whereas their case counts on pp. 239–240 sum to

$$
 (n-1)2^{n-2}+(n-1)(n-2)2^{n-3}+(n-2).
$$

Indeed, full width forces adjacent fixed points, with $n-1$ choices and two labels at each remaining position. Width $n-1$ either has adjacent fixed points and one omitted position outside them, or has fixed points at distance two with their midpoint omitted. In the latter case the contiguous tails must use the nearer fixed label. These cases are the source's own argument. At $n=4$, the kernel-checked counts $e_{4,2,3}=14$ and $e_{4,2,4}=12$ sum to $26$, not the printed $17$. The corrected general case sum is not separately formalized.

Ojo, Al-Kharousi and Umar [2, Lemmas 2.1–2.3] used fixed endpoints for order-preserving partial contractions and studied the order-decreasing subsemigroup. Their rank-one total is already unrestricted; their right waist means maximum image value, not width. Here labels may move in either direction. Umar and Zubairu [3, Lemma 10, p. 311] characterized fixed convex transversals for full contractions. Akinwunmi and Makanjuola [1] ([publisher PDF](https://njmajournal.com.ng/article/enumeration-of-partial-contraction-transformation-semi-groups.pdf)) studied partial-contraction semigroup cardinalities and associated parameters. Formula (1) answers $CP_n$ and its height refinement. Setting width to $n$ gives the full-contraction counts, not a separately counted result. We do not treat the other questions.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/122928ed62d1b9747e317c925700143988a5f402/results/group-theory-and-algebraic-geometry/zubairu-bashir-partial-contraction-idempotents-enumeration/lean) verifies the actual partial maps on $\operatorname{Fin}(n)$ (translation of $[n]$), idempotence, all-pairs contraction, tail and placement bijections, formal series and inverse, all height and width coefficients, and recurrence correctness. Numerical scope is as above; no machine complexity claim. All 27 modules were independently replayed, with 45 standard-only Main axiom reports and no additional mathematical premises.

## AI Usage
OpenAI Dot developed the counting argument, refined the proof and formalized it. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked sources, proof and formal correspondence, and replayed Lean. No human peer review is claimed.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/f1dc6426032d05d85892240556111e5ce3ea0c79/results/group-theory-and-algebraic-geometry/zubairu-bashir-partial-contraction-idempotents-enumeration/note.pdf) used gap vectors and successive transitions. We use equivalent normalized subsets, make the all-pairs tail split explicit, refine the source and numerical scope, and add formal verification. The count is unchanged.

## References

[1] Sulaiman A. Akinwunmi and Samuel O. Makanjuola. Enumeration of partial contraction transformation semi-groups. *Nigerian Journal of Mathematics and Applications*, 29(2):70–77, 2019. [doi:10.67897/njma.2019.non1bmd6](https://doi.org/10.67897/njma.2019.non1bmd6)

[2] Oladapo Adekunle Ojo, Fatma Salim Ali Al-Kharousi, and Abdullahi Umar. On the number of idempotent partial contraction mappings of a finite chain. *Open Journal of Discrete Mathematics*, 11(3):94–101, 2021. [doi:10.4236/ojdm.2021.113007](https://doi.org/10.4236/ojdm.2021.113007)

[3] A. Umar and M. M. Zubairu. On certain semigroups of contraction mappings of a finite chain. *Algebra and Discrete Mathematics*, 32(2):299–320, 2021. [doi:10.12958/adm1816](https://doi.org/10.12958/adm1816)

[4] M. M. Zubairu and Bashir Ali. On certain combinatorial problems of the semigroup of partial and full contractions of a finite chain. *Bayero Journal of Pure and Applied Sciences*, 11(1):377–380, 2018. [doi:10.4314/bajopas.v11i1.60s](https://doi.org/10.4314/bajopas.v11i1.60s)

[5] Muhammad Mansur Zubairu and Bashir Ali. On the idempotents of semigroup of partial contractions of a finite chain. *Osmaniye Korkut Ata University Journal of the Institute of Science and Technology*, 4(3):233–241, 2021. [doi:10.47495/okufbed.799385](https://doi.org/10.47495/okufbed.799385)
