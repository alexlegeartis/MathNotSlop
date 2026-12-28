# Enumerating interval orders by width (2018)

## Source and statement

Keller and Young, *Hereditary Semiorders and Enumeration of Semiorders by Dimension*, [arXiv:1801.00501v1, p. 25](https://arxiv.org/pdf/1801.00501v1#page=25), 2018; [Electronic Journal of Combinatorics 27(1) (2020), #P1.50, p. 29](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p50/pdf#page=29), DOI [10.37236/8140](https://doi.org/10.37236/8140). They ask to enumerate interval orders or semiorders by width. The objects counted are isomorphism classes of finite unlabeled posets.

> **Paraphrase.** How many interval orders (or semiorders) have a prescribed width? [Keller and Young (2018), p. 25](https://arxiv.org/pdf/1801.00501v1#page=25).

Let \(I_w(x)=\sum_{n\ge0}I(n,w)x^n\), where \(I(n,w)\) counts \(n\)-element interval orders of width at most \(w\). Set \(I_0=1\). For \(w\ge1\) let \(\mathcal C_w\) be the \(2^{w-1}\) compositions of total at most \(w-1\), including the empty composition \(e\).

For each \(a=(a_1,\ldots,a_k)\in\mathcal C_w\), let \(1\le s\le w-\sum a_i\), and set \(b=(a_1,\ldots,a_k,s)\). For every integer tuple \(c\) with \(0\le c_i\le b_i\), \(\sum c_i\ge1\), add \(x^s\) to the entry \((M_w)_{a,\operatorname{red}(b-c)}\), where red deletes zeros. Then
\[
 I_w(x)=((\mathrm{Id}-M_w)^{-1})_{e,e}.
\]
This series is rational and the exact-width series is \(I_w-I_{w-1}\). The full bivariate series is \(1+\sum_{w\ge1} y^w(I_w-I_{w-1})\).

## Proof

**Canonical intervals.** A classical unique representation uses a multiset of closed integer intervals on \(1,\ldots,m\), each endpoint occurring as both a left and a right endpoint. To prove uniqueness, list the distinct strict downsets of a nonempty interval order as \(\emptyset=D_1\subsetneq\cdots\subsetneq D_m\). Assign each element \(p\) an interval \([\ell(p),r(p)]\), where \(D(p)=D_{\ell(p)}\) and \(r(p)\) is the largest index \(j\) with \(p\notin D_j\). Then \(r(p)\ge\ell(p)\); \(p<q\) iff \(r(p)<\ell(q)\). Every left endpoint occurs by definition. Each right endpoint \(j<m\) occurs on an element of \(D_{j+1}\setminus D_j\), and a maximal element has right endpoint \(m\).

Conversely the strict downsets of a multiset satisfying these endpoint conditions are precisely the sets ending before each integer \(i\). These sets are distinct and in the requisite order, so reconstruction returns the multiset. Isomorphism classes therefore correspond exactly to such multisets, equivalently to Fishburn matrices, including the empty one. Antichains correspond to pairwise intersecting intervals; they have a common point, which can be chosen integer. Width is the largest number of copies containing any integer endpoint.

**Sweep.** Immediately after an endpoint retain the positive multiplicities of the still-open intervals, grouped by original left endpoints in increasing order. At the next endpoint introduce \(s\ge1\) intervals. The number covering that endpoint is \(\sum a_i+s\); impose the width bound \(w\). Close \(c_i\) intervals from each current group with at least one closure, ensuring every endpoint is also a right endpoint. Reduce by deleting exhausted groups. The surviving total is at most \(w-1\).

The copies with the same pair of endpoints are unlabeled; thus there is one choice per specified multiplicity, no binomial factor. Distinct tuples producing the same reduced state remain distinct transitions. Retaining each surviving group's original left endpoint reconstructs a unique multiset from every detailed walk beginning and ending at \(e\). Conversely each multiset determines its full walk. Intermediate visits to \(e\) are permitted. Every walk weighs \(x^n\), where \(n\) is the sum of numbers of newly introduced copies. The empty walk accounts for the empty order.

There are \(2^{t-1}\) compositions of \(t\ge1\), so the stated number of states follows. Every transition has positive degree, and consequently \(\sum_{j\ge0}M_w^j=(\mathrm{Id}-M_w)^{-1}\) exists formally. The denominator determinant has constant term one, proving rationality. Exact width is extracted by subtraction.

For \(w=1\), \(I_1=(1-x)^{-1}\); at \(w=2\), the states \(e,(1)\) give
\[
 M_2=\begin{pmatrix}x+x^2&x^2\\x&2x\end{pmatrix},
 \quad I_2=\frac{1-2x}{(1-x)(1-2x-x^2)}.
\]
This special case was already obtained by Stanley (2012), Theorem 3.4.

## Semiorder specialization

A semiorder has no induced \(3+1\), in addition to no induced \(2+2\). Equivalently, as shown by Keller and Young (Lemma 4 of the published paper), no interval strictly contains another at both endpoints in the canonical representation. A \(3+1\) forces the isolated interval strictly to contain the middle chain interval. Conversely, for \([a,b]\supset[c,d]\) with \(a<c\le d<b\), the canonical intervals ending at \(c-1\) and starting at \(d+1\) provide the other two chain elements while the outer interval meets all three.

In the sweep, this condition means that an interval from a later-starting group cannot close while an earlier-starting one remains open. Accordingly, for each positive number \(h\) of closures there is exactly one multiplicity tuple: remove copies starting earliest first. A record of \(s\) up-steps followed by \(h\) down-steps at each endpoint is precisely a Dyck path of semilength \(n\) with height at most \(w\). Its maximal successive up-runs and down-runs reconstruct the endpoint transitions uniquely. First-return decomposition gives
\[
 S_0=1,\qquad S_w=\frac1{1-xS_{w-1}}\quad(w\ge1).
\]
Thus exact width is enumerated by \(S_w-S_{w-1}\), recovering the classical bounded-height Dyck-path result.

## Related Work and scope

The canonical representation is classical (Fishburn; Bousquet-Mélou, Claesson, Dukes and Kitaev). [Engel Shaposhnik (2016)](https://hdl.handle.net/1721.1/104603), Chapter 2 (Definition 2.2.1 and Corollary 2.2.2), gives the same up-run/down-run Dyck-path projection and identifies peak heights with interval overlaps. Theorem 1.1.2 counts antichains of individual interval orders; Lemma 2.3.1 and Proposition 2.3.2 give the inverse for semiorders. The classical semiorder recurrence is an immediate consequence. Counting total antichains across orders differs from counting orders by their maximum antichain cardinality. The contribution is the rational finite matrix for every width in interval orders, not width two or the classical semiorder specialization. [Stanley (2012), Theorem 3.4](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2012/0003/0003/JOC-2012-0003-0003-a002.pdf#page=15) gives the width-two series. [Gowravaram (2013), Problem 6.1](https://math.mit.edu/research/highschool/primes/materials/2013/Gowravaram.pdf#page=16) asks the broader avoidance problem for arbitrary patterns containing a three-element antichain; only pure antichain avoidance is addressed here.

## AI Usage and independent review

OpenAI Dot developed the finite-state formulation and assisted in producing the proof and consulting the sources. A separate OpenAI Dot researcher independently reviewed the mathematical argument, original question and relevant previous results. No absolute priority or formal verification claim is made.

