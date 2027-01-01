# A rook-placement refinement of Wimberley’s q-Harer–Zagier identity (2013)

Note 1277. Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

**Abstract.** We prove a product formula for weighted rook placements with a prescribed number of occupied initial columns. A recurrence for arbitrary rectangular Ferrers boards either decreases the width bound when its last column is absent from the shape or deletes the last row. For square boards its individual terms are precisely the summands in Wimberley's 2013 conjectured identity, whose sum Stanton had already evaluated.

Wimberley's 2013 report [5, Conjecture 5.2, [p. 16](https://math.mit.edu/documents/spur/2012Wimberley.pdf#page=16), Eqs. (5.3)–(5.4)] proposes a $q$-rook identity. His 2014 preprint [6, [p. 16](https://arxiv.org/pdf/1412.3182v1#page=16), Remark 5.5] credits Dennis Stanton's basic-hypergeometric proof (private communication, 2013, [15] there), and still seeks a combinatorial proof. Propositions 5.6 and 5.9 treat $s=0$ and $k=n$. We count separately by actual occupied initial columns, also for rectangles. We do not claim first proof of the sum or a direct bijection to its product factors.

Write $[j]=1+q+\cdots+q^{j-1}$, $[j]!=\prod_{i=1}^j[i]$, and $T_j=\prod_{i=1}^j(1+q^i)$. Empty sums and products are $0$ and $1$, respectively. All polynomial identities below use these conventions, including $q=1$.

**Theorem 1.** For nonnegative integers $r,t,s,k$, take Ferrers boards with $r$ weakly increasing row lengths $s\le\mu_1\le\cdots\le\mu_r\le s+t$ (top to bottom). Place exactly one rook in each row, and at most one in each column. Let
$$
W_{r,t,s,k}(q)=\sum_{(\mu,C)}q^{\operatorname{inv}(C)+|\mu|-\binom{r+1}{2}}
$$
over board-placement pairs having exactly $k$ rooks in columns $1,\ldots,s$. Here $|\mu|=\sum_i\mu_i$, and $\operatorname{inv}(C)$ counts squares left after deleting each rook and the squares to its left in its row and below it in its column, as in [6, § 4, Figure 11, p. 13]. 

There are no such placements unless $k\le r$, $k\le s$, and $r-k\le t$. In the feasible range put $a=t-(r-k)$, $b=r-k$, $c=k$, and $N=a+2b+c$. Then

$$
W_{r,t,s,k}(q)=q^{r(s-k)+\binom{k}{2}}\frac{[s]!}{[s-k]!}
\frac{[N]!}{[a]![c]!\prod_{i=1}^b[2i]}
\frac{T_{a+b+c}T_b}{T_{a+b}T_{b+c}}.
\tag{1}
$$

The right side denotes a polynomial, not literal division at zero denominators. For $r=t=n$ this simplifies to

$$
q^{n(s-k)+\binom{k}{2}}[2n-1]_q!!
\begin{bmatrix}s\\k\end{bmatrix}_q
\begin{bmatrix}n\\k\end{bmatrix}_q\prod_{i=1}^k(1+q^{n+i}).
\tag{2}
$$

Here the Gaussian binomial is zero outside its usual nonnegative range, and $[2n-1]_q!!=\prod_{i=1}^{n}[2i-1]$ (the empty product for $n=0$ equals $1$). If $k>\min(n,s)$, the summand is defined as zero before evaluating any powers, so no negative exponent at $q=0$ is needed.

**Proof.** Write $W(a,b,c)=W_{b+c,a+b,s,c}(q)$ with $s$ fixed. The board width bound is $w=s+a+b$, and there are $b$ rooks in the new columns and $c$ in the old ones. Thus $a$ is the number of unoccupied new columns among the possible columns $s+1,\ldots,w$, whether or not those columns occur in the board.

In row $i$ the $i-1$ earlier rooks use distinct columns among the $\mu_i$ columns, and the current rook requires at least one more. There are exactly $\mu_i-i+1$ available columns before the current rook is placed. Its row contributes the weight $q^{\mu_i-i+d}$, where $d$ is the number of those available columns strictly to its right. Indeed, the squares in columns used by earlier rooks are cancelled, and the available squares to the left of the current rook and the rook square itself are also cancelled. Summing these row exponents gives the stated uncancelled-square weight, since $\sum_{i=1}^r i=\binom{r+1}{2}$. The exponents are nonnegative; counting rows and the two kinds of columns proves feasibility.

Consider a state $a+2b+c>0$. Split the placements into three disjoint sets.

- If the last row has length less than $w$, or there are no rows, the rightmost possible new column occurs in no row. Decreasing the available width by one identifies these placements with $W(a-1,b,c)$. This case is possible only for $a>0$: the $b$ new rooks already require at least $b$ new columns; when there are no rows, $a>0$ follows from the state condition.
- Otherwise the last row has length $w$. If its rook is in a new column, removing that row leaves a placement counted by $W(a+1,b-1,c)$. Conversely every such placement and every available new column gives a unique placement in this case. The number of available new columns is $a+1$. As the chosen column runs through them, its available-column rank from the right is $0,\ldots,a$, once each. The new row contributes in total $q^{a+s-c}[a+1]$ times the weight of the previous placement, since $\mu_i-i=w-(b+c)=a+s-c$.
- If the last rook is in an old column, removal gives $W(a,b,c-1)$. There are $s-c+1$ available old columns and $a$ available new columns. Each available old column therefore has rank $a+d_{\rm old}$, with $d_{\rm old}$ running once through $0,\ldots,s-c$. Its total contribution is $q^{2a+s-c}[s-c+1]$ times the weight of the previous placement.

This is an exact partition on actual board-placement pairs. With absent (negative-index) terms set to zero it gives

$$
\begin{aligned}
W(a,b,c)={}&W(a-1,b,c)\\
 &+q^{2a+s-c}[s-c+1]W(a,b,c-1)\\
 &+q^{a+s-c}[a+1]W(a+1,b-1,c),
\end{aligned}
\tag{3}
$$
starting at $W(0,0,0)=1$. Each predecessor reduces $a+2b+c$ by one.

For $0<q<1$ all required factorials are positive. Separate the factor
$$
 P(b,c)=q^{(b+c)(s-c)+\binom c2}[s]!/[s-c]!,\qquad E=W/P.
$$
For $c>0$ the old row factor in (3) transforms by
$$
 q^{2a+s-c}[s-c+1]P(b,c-1)=P(b,c)q^{2a+b}.
$$
This follows from the factorial ratio and the exponent identity
$$
 \begin{aligned}
 &(b+c-1)(s-c+1)+\binom{c-1}{2}+(s-c)\\
 &\qquad=(b+c)(s-c)+\binom c2+b.
 \end{aligned}
$$
For $b>0$, one fewer new rook gives
$$
 q^{a+s-c}[a+1]P(b-1,c)=P(b,c)q^a[a+1].
$$
Consequently
$$
\begin{aligned}
 E(a,b,c)={}&E(a-1,b,c)+q^{2a+b}E(a,b,c-1)\\
 &+q^a[a+1]E(a+1,b-1,c),
\end{aligned}
\tag{4}
$$
and $E(0,0,0)=1$.

Let $F$ be the product of the last two fractions in (1). For $N>0$ put $x=q^a,y=q^c,z=q^b$. Directly from the products, the three proposed terms in (4), divided by $F(a,b,c)$, are

$$
\frac{(1-x)(1+xz)}{(1-xyz^2)(1+xyz)},\quad
\frac{x^2z(1-y)(1+yz)}{(1-xyz^2)(1+xyz)},\quad
\frac{x(1-z)(1+yz)}{1-xyz^2}.
$$

The appropriate numerator vanishes when its predecessor would have a negative index. The sum is $1$, since

$$
\begin{aligned}
&(1-x)(1+xz)+x^2z(1-y)(1+yz)\\
&\qquad+x(1-z)(1+yz)(1+xyz)\\
&=(1-xyz^2)(1+xyz).
\end{aligned}
$$

Also $F(0,0,0)=1$. Induction on $N$ proves $E=F$, hence (1) on $0<q<1$. Multiplying (1) by its product denominator gives a polynomial identity there, and therefore everywhere. The denominator is not the zero polynomial, since it is strictly positive on that interval.

In the square case $a=c=k$ and $b=n-k$. Using $\prod_{i=1}^b[2i]=[b]!T_b$ and $[2n]!=[2n-1]_q!![n]!T_n$, the remaining ratio is $T_{n+k}/T_n=\prod_{i=1}^k(1+q^{n+i})$. Combining the factorials gives (2). The Gaussian binomials $B(n,k)=\bigl[\begin{smallmatrix}n\\k\end{smallmatrix}\bigr]_q$ are the polynomials determined by $B(n,0)=1$, $B(0,k+1)=0$ and $B(n+1,k+1)=B(n,k)+q^{k+1}B(n,k+1)$; the factorial formula on $0<q<1$ follows from $[k+1]+q^{k+1}[n-k]=[n+1]$ whenever $k\le n$. Thus (2) is a polynomial identity including the infeasible values, where a Gaussian factor is zero.

To recover the historical identity let $Y(n,s)$ be the set of all boards with $n$ rows of lengths from $s$ to $s+n$. For a fixed board, the rank of the rook from the right among the available columns has every value $0,\ldots,\mu_i-i$ once, irrespective of earlier rook choices. If some $\mu_i<i$, the first violation has $\mu_i=i-1$ and contributes $[0]=0$, so there is no placement and the board term is defined as zero before evaluating negative powers. Consequently
$$
 \sum_{\mu\in Y(n,s)}\prod_{i=1}^{n}q^{\mu_i-i}[\mu_i-i+1]
 =\sum_{k=0}^{\min(n,s)} W_{n,n,s,k}(q).
$$
Replacing each $W$ by (2) gives exactly Wimberley's (5.3)–(5.4). At $q=1$, Pascal recursion gives the ordinary binomials. The count is $(2n-1)!!\binom{s}{k}\binom{n}{k}2^k$, already obtained for exactly $k$ by Kerov [3, [1997 Russian original](https://www.mathnet.ru/eng/znsl471), p. 142, Eq. (5.1)].

$\square$

## Relation to earlier work
The word *above* in Wimberley [6, §5, p. 16] conflicts with Figure 11 and Eq. (4.7); we follow the figure. The row statistic is Garsia–Remmel's [2], and the boundary correspondence is Kerov's [3] (see [6, §2]). Recurrence (4) gives the coefficients of $U^aQ^bD^c$ in $(U+D)^N$ when $DU=q^2UD+Q,\ QU=qUQ,\ DQ=qQD$. Indeed, $DU^a=q^{2a}U^aD+q^{a-1}[a]U^{a-1}Q$ for $a\ge1$ by induction. Moving $D$ past $Q^b$ supplies $q^b$, the contraction from $a+1$ supplies $q^a[a+1]$, and the $U$ term increments $a$.
Mansour, Oussi and Schork [4, Theorem 3.3, Eqs. (23)–(24), §3.4.3, Eqs. (69)–(71)] give general coefficient sums: take $X=D,Y=U,Z_p=Q$, with their $p=q$, other parameter $q^2$, and $s=0,h=1$. Their evaluated specialization (75)–(79), following Blumen [1, Lemma 1; arXiv v1, Lemma 2.1], instead sets $p$ to the square of the other parameter, reversing the relation here. Blumen's Lemma 2 (arXiv v1, Lemma 2.2) expands a different three-generator binomial with a squared middle generator. The general recurrence and earlier sum are known; no firstness is claimed.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9b7cac6252c86af0105ffc1fbb7f54dcdccc59df/results/combinatorics-and-graph-theory/wimberley-q-harer-zagier-rook-refinement/lean) verifies the actual board-placement enumeration, feasibility, the rectangular polynomial identity with nonzero denominator polynomial, the square refinement, both historical sum equalities, and the specialization at $q=1$, including empty and infeasible cases. The proof checks row ranks, the three-way partition and the product recurrence with no additional mathematical premises. All eighteen modules were independently replayed and the thirteen Main axiom reports contain only standard Lean axioms. The normal-ordering comparison above is contextual mathematics, not an additional claim of formalization.

## AI Usage
OpenAI Dot developed the argument, formalized it and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, the proof and formal correspondence and replayed Lean. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/fe5361994a2d89131a8307d82a07c5bfc8eed3cb/results/combinatorics-and-graph-theory/wimberley-q-harer-zagier-rook-refinement/note.pdf) obtained the same recurrence through opening and closing columns in a boundary word. We instead split actual boards by their final row, clarify the source convention, the polynomial evaluations and earlier algebraic results, and add formal verification. The results are unchanged.

## References

[1] Sacha C. Blumen. [Two generalisations of the binomial theorem](https://www.austms.org.au/wp-content/uploads/Gazette/2006/Mar06/blumen.pdf). *Gazette of the Australian Mathematical Society* 33(1):39–43, 2006. [arXiv:math/0512233v1](https://arxiv.org/abs/math/0512233v1)

[2] Adriano M. Garsia and Jeffrey B. Remmel. q-counting rook configurations and a formula of Frobenius. *Journal of Combinatorial Theory, Series A* 41(2):246–275, 1986. [DOI](https://doi.org/10.1016/0097-3165(86)90083-X)

[3] S. V. Kerov. Rooks on Ferrers boards and matrix integrals. *Journal of Mathematical Sciences* 96(5):3531–3536, 1999. [DOI](https://doi.org/10.1007/BF02175831)

[4] Toufik Mansour, Lahcen Oussi, and Matthias Schork. Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. III: The binomial formula. *The Ramanujan Journal* 71(3), article 38, 2026. [DOI](https://doi.org/10.1007/s11139-026-01492-5) · [arXiv:2607.11693v1](https://arxiv.org/abs/2607.11693v1)

[5] Max Wimberley. [Rook Placements on Young Diagrams: Towards a q-Analogue of the Harer–Zagier Formula](https://math.mit.edu/documents/spur/2012Wimberley.pdf). MIT SPUR report, 2013.

[6] Max Wimberley. Towards a q-analogue of the Harer–Zagier formula via rook placements, 2014. [arXiv:1412.3182v1](https://arxiv.org/abs/1412.3182v1)
