# Positive integer coefficients for Laguerre composition

## Question

Jair Taylor's [2013 thesis, Chapter 6, p. 26](https://digital.lib.washington.edu/server/api/core/bitstreams/e59b7bb5-d7d4-437e-bcea-ca17e8e3e087/content#page=34), [2013 arXiv v1, Section 6, p. 20](https://arxiv.org/pdf/1306.6232v1#page=20), [FPSAC 2013 proceedings, p. 1111](https://doi.org/10.46298/dmtcs.2369), and [published 2014 article, Section 6, p. 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p1/pdf#page=21) ask whether composing the normalized Laguerre polynomials yields nonnegative integer basis coefficients when the inner index is positive, and suggest seeking a combinatorial interpretation.

The normalization is
\[
 \sum_{n\ge0}\ell_n(t)x^n=\exp\left(\frac{tx}{1+x}\right),
 \qquad \ell_n(t)=(-1)^nL_n^{(-1)}(t).
\]
Thus \(\ell_0=1,\ell_1=t\), and expanding the exponential gives, for \(h\ge1\),
\[
 \ell_h(t)=\sum_{a=1}^h (-1)^{h-a}\binom{h-1}{a-1}\frac{t^a}{a!}.
\]
These form a basis of the polynomial space over \(\mathbb Q\) by their distinct degrees and nonzero leading coefficients.

**Theorem.** For every \(i\ge0,j\ge1\), all coefficients \(c_{i,j,k}\) in
\[
 \ell_i(\ell_j(t))=\sum_{k\ge0}c_{i,j,k}\ell_k(t)
\]
are nonnegative integers.

## Known product interpretation

A Carlitz word has no identical adjacent letters. A factorization is an ordered list of nonempty words; identical letters across separate factor boundaries are allowed. Taylor's [Corollary 2.6, p. 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p1/pdf#page=9) states that the coefficient of \(\ell_k(t)\) in \(\prod_{r=1}^a\ell_{n_r}(t)\) counts ordered lists of \(k\) nonempty Carlitz words on a labeled alphabet of size \(a\), with letter \(r\) used precisely \(n_r\) times overall.

For completeness, let \(F\) be the generating series for all Carlitz words including the empty word, with letter variables \(x_1,\ldots,x_a\). If \(F_r\) counts the nonempty ones ending in letter \(r\), then \(F_r=x_r(F-F_r)\) and \(F=1+\sum_rF_r\). Set \(S=\sum_r x_r/(1+x_r)\), so \(F=(1-S)^{-1}\), and \(W=F-1=S/(1-S)\) is the series of nonempty Carlitz words. An ordered list of \(k\) such words has series \(W^k\). The identity
\[
 \prod_r\exp\left(\frac{tx_r}{1+x_r}\right)
 =\exp(tS)=\sum_{k\ge0}\ell_k(t)W^k
\]
gives the product interpretation upon extracting the coefficient of \(\prod_r x_r^{n_r}\).

## Insertion comparison and positivity

Assume \(i,k\ge1,j\ge2\). For \(a\ge1\), let \(\Omega_a\) be the finite set of ordered factorizations into \(k\) nonempty Carlitz words with \(a\) **unlabeled** color classes, each having exactly \(j\) occurrences over all factors. Only simultaneous permutations of color names are identified; neither factors nor positions are permuted. Since each color occurs, the symmetric group acts freely on labeled factorizations. Writing \(d_a=|\Omega_a|\), the product theorem gives
\[
 d_a=[\ell_k]\frac{\ell_j(t)^a}{a!}.
\]

A factor of length \(L\) has \(L+1\) gaps, including both ends. Hence each \(F\in\Omega_a\) has \(N=aj+k\) gaps across its factors, with a gap at the end of one factor distinct from that at the beginning of the next. Select \(j\) distinct gaps and insert one occurrence of the same fresh color into each. The new factorization belongs to \(\Omega_{a+1}\), with a distinguished new color class. Every old factor remains nonempty, and within any factor two fresh letters are separated by an old letter. Deletion of the distinguished class recovers the predecessor; the number of old letters preceding each deleted occurrence in its factor recovers the gap selection. Thus the insertion is injective into pairs \((F',C)\) consisting of an element of \(\Omega_{a+1}\) and a distinguished class. In particular,
\[
 (a+1)d_{a+1}\ge\binom{aj+k}{j}d_a.
\]
When \(a=1\), the binomial coefficient is at least \(j+1\ge2=a(a+1)\). When \(a\ge2\), \(N\ge2a+1\) and \(2\le j\le N-2\), so binomial symmetry and unimodality give
\[
 \binom{N}{j}\ge\binom{N}{2}\ge a(2a+1)\ge a(a+1).
\]
Therefore \(d_{a+1}\ge a d_a\).

Using the displayed basis formula and the unlabeled interpretation, we have
\[
 c_{i,j,k}=\sum_{a=1}^i(-1)^{i-a}T_a,\qquad
 T_a=\binom{i-1}{a-1}d_a.
\]
For \(a<i\),
\[
 T_{a+1}\ge(i-a)T_a\ge T_a.
\]
All \(T_a\) are nonnegative integers. Pair the consecutive signed summands from the end of the sum: each pair is nonnegative, and the possible unpaired first summand is \(T_1\ge0\). Thus \(c_{i,j,k}\) is a nonnegative integer.

If \(i=0\) the composition equals 1; if \(j=1\) it equals \(\ell_i(t)\). For \(i,j\ge1\), \(c_{i,j,0}=0\) since all positive-index basis elements and the composition vanish at zero. The result holds in all cases.

## Combinatorial interpretation by matching

Fix \(i,k\ge1,j\ge2\), and set
\[
 \mathcal C_a=\{(F,S):F\in\Omega_a,\ S\subseteq\{1,\ldots,i-1\},\ |S|=a-1\}.
\]
Its size is \(T_a\). For each negative level \(a=i-1,i-3,\ldots\ge1\), pair it with the positive level \(a+1\). The bipartite insertion graph has these two classes of objects as its sides. A left object \((F,S)\) has an edge for every new marked position \(e\notin S\) and every \(j\)-element gap selection: insert the fresh color into those gaps and add the mark \(e\), giving the right object \((F',S\cup\{e\})\). Keep parallel edges distinct by their insertion data.

Each left vertex has multidegree \((i-a)\binom{aj+k}{j}\). A right vertex has at most \(a(a+1)\) incident edges, because choosing one of its \(a\) marks to delete and one of its \(a+1\) color classes to remove uniquely determines the predecessor and gap selection if valid. Invalid choices, including those leaving an empty factor, creating a forbidden adjacency or repeating an old gap, have no edge. For any subset \(B\) of left objects, counting incident edges with multiplicities gives
\[
 a(a+1)|N(B)|\ge(i-a)\binom{aj+k}{j}|B|\ge a(a+1)|B|.
\]
Hall's marriage theorem on the underlying simple graph therefore gives a matching saturating the left side.

To choose one definite matching, encode each unlabeled factorization by naming the classes \(1,2,\ldots\) in order of first occurrence in the concatenated factors, and recording the resulting word, ordered cut positions and increasing mark list. This gives a finite lexicographic order on each side. In left-vertex order, choose the lexicographically first list of distinct matched right vertices among the saturating matchings. Take all unmatched positive vertices across the paired levels and, for odd \(i\), all of the unpaired class \(\mathcal C_1\). Their disjoint union has cardinality \(c_{i,j,k}\). In the exceptional cases use the singleton or empty set according to the coefficients in the proof. This is a finite combinatorial interpretation based on the actual insertion relation, not a claim of a simpler natural bijection or matching-free closed form.

## Related work and scope

The product theorem is due to [Taylor (2014)](https://doi.org/10.37236/3500). The background generalized rook theory is due to [Gessel (1989)](https://doi.org/10.1007/978-1-4684-0637-5_13); the new argument concerns composition rather than product linearization. [Su (2026), Theorems 14.1 and 37.2](https://doi.org/10.5281/zenodo.25629815) use the normalized Laguerre factors for different word enumeration and multiplicity recovery questions. A direct earlier answer to the composition question was not identified in the sources checked. The four versions identify one historical question, and no claim is made about Taylor's other concluding questions.

Research led by OpenAI Dot; a separate OpenAI Dot researcher independently checked the mathematical proof, the exact primary question and scoped priority. No formal verification is asserted.
