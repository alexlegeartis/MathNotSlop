# Linear Bounds for Close Sperner Systems in a Finite Grid (2020)

## Question

For \(Q=\{0,1,\ldots,q-1\}\), a set \(A\subseteq Q^n\) is \(\{1\}\)-close Sperner if for all distinct \(a,b\in A\),
\[
 \min\{d_<(a,b),d_>(a,b)\}=1,\qquad
 d_<(a,b)=|\{i:a_i<b_i\}|,\quad
 d_>(a,b)=|\{i:a_i>b_i\}|.
\]
Nagy and Patkós explicitly conjectured that for any fixed \(q\), its largest possible size is at most \(C_qn\), in the April 2020 [revision, p. 7](https://arxiv.org/pdf/1908.01744v3#page=7) and the [2021 journal article, p. 795](https://doi.org/10.1007/s00373-021-02280-2). Patkós's 2019 preprint had asked the broader cardinality question; the exact linear-order question was also posed by Nagy in [2023 workshop abstracts, p. 14](https://www.renyi.hu/~emlektab/Eml%C3%A9kt%C3%A1bla14(1).pdf#page=16). Their prior general upper bound was \(O_q(n^{q-1})\).

## Theorem

For every \(q\ge2\) and \(n\ge1\),
\[
 |A|\le q\bigl(1+2(q-1)^{q+1}\bigr)\bigl(1+(q-1)n\bigr).
\]
This is of optimal order \(n\) for fixed \(q\).

## Proof

Define a matrix indexed by any \(B\subseteq A\) by \(M(B)_{ab}=d_<(a,b)-1\). Since
\[
 {\bf1}_{a_i<b_i}=\sum_{t=0}^{q-2}{\bf1}_{a_i=t}{\bf1}_{b_i>t},
\]
each coordinate contributes at most \(q-1\) rank-one terms and the all-ones matrix contributes at most one. Therefore
\[
 \operatorname{rank}M(B)\le1+(q-1)n. \tag{1}
\]

**Equal-sum block.** Write \(K_q=1+2(q-1)^{q+1}\). We claim
\[
 |B|\le K_q\operatorname{rank}M(B) \tag{2}
\]
whenever all points of \(B\) have the same coordinate sum. For nonempty \(B\), choose \(a^0\in B\). The diagonal entries are \(-1\), so \(\operatorname{rank} M(B)\ge1\). For \(a\ne a^0\), let \(D(a)=\{i:a_i\ne a_i^0\}\), \(r(a)=|D(a)|\), and \(p(a)=|\{i:a_i>a_i^0\}|\).

The one-close condition makes one of the two sign counts exactly one. Equality of coordinate sums makes the total positive and negative magnitudes agree. A single deviation has magnitude at most \(q-1\), so the other side has at most \(q-1\) deviations. Hence \(2\le r(a)\le q\) and \(p(a)\in\{1,r(a)-1\}\). For \(m=|B|\ge2\), some subfamily \(B_0\subseteq B\setminus\{a^0\}\) of size at least \((m-1)/(2(q-1))\) has a common pair \((r,p)\).

Independently choose values \(c_i\) uniformly from \(Q\setminus\{a_i^0\}\). Retain \(a\in B_0\) if \(a_i=c_i\) for every \(i\in D(a)\). By averaging some fixed assignment retains \(B_1\) of size at least \((m-1)/(2(q-1)^{q+1})\), since each retention probability is \((q-1)^{-r}\ge(q-1)^{-q}\).

Any two distinct retained points \(a,b\) agree on the intersection of their supports and outside the support union. Their two disjoint support differences have equal size \(k\), and each has the same number \(u\) of positive deviations from \(a^0\), because their total positive counts are equal and on their common support the entries agree. Therefore \(d_<(a,b)=d_>(a,b)=u+(k-u)=k\). The one-close condition forces \(k=1\). All off-diagonal entries of \(M(B_1)\) vanish and all diagonal entries equal \(-1\), so \(\operatorname{rank} M(B)\ge|B_1|\). Combining this with the diagonal lower bound of one proves (2), including the singleton case.

**Ordering the sums.** Partition \(A\) into at most \(q\) residue classes of coordinate sum modulo \(q\). Within such a class \(C\), order points by increasing sum and group equal sums into blocks \(B_s\). If the row point \(a\) has strictly larger sum than the column point \(b\), their difference of sums is at least \(q\). It is impossible to have just one coordinate with \(a_i>b_i\), because its positive contribution is at most \(q-1\). Hence \(d_<(a,b)=1\) and \(M(C)_{ab}=0\).

Thus \(M(C)\) is block upper-triangular with diagonal blocks \(M(B_s)\). Its rank is at least the sum of the ranks of those blocks: combine one full-rank nonzero square minor from each diagonal block into a block-upper-triangular minor whose determinant is their product. Equations (1) and (2) give
\[
 |C|\le K_q\sum_s\operatorname{rank}M(B_s)
 \le K_q\operatorname{rank} M(C)
 \le K_q(1+(q-1)n).
\]
Summing over the \(q\) residue classes proves the bound.

For the known lower growth order, take \((q-1,0,\ldots,0)\) and, for \(i=2,\ldots,n\), \(h=1,\ldots,q-1\), the point with coordinates \(q-1-h\) in position 1, \(h\) in position \(i\), and zeros elsewhere. For two points with the same active coordinate, precisely two comparisons go oppositely. For different active coordinates, they already give one comparison in each direction and the first coordinate can add to at most one direction. Each compares with the initial point in both directions once. The size is \((q-1)(n-1)+1\), establishing the order. The case \(q=1\) has only one point.

## Related Work

The original 2021 paper treats the Boolean case and uses ordering by set size for its linear-algebraic bounds. In the grid, ordering alone does not resolve equal coordinate sums; the compatible-coordinate extraction supplies proportional rank lower bounds on those blocks. The distinct results on Boolean restricted differences of [Xu–Yip](https://arxiv.org/abs/2210.02409) and [Ge–Xu–Zhao](https://arxiv.org/abs/2607.22298) do not impose the q-ary coordinate comparison condition. No optimal finite maximum or sharp \(C_q\) is claimed.


## AI Usage

OpenAI Dot developed the comparison-matrix proof.

## AI Reviewers

An independent OpenAI Dot reviewer checked the full proof and scoped primary-source and literature evidence. No formal verification is claimed.
