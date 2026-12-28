# An infinite family of Wilf-equivalences in interval orders (2013)

## Source and theorem

Nihal Gowravaram, *Enumeration of Subclasses of (2+2)-free Partially Ordered Sets*, MIT PRIMES research paper dated 26 December 2013, [p. 17](https://math.mit.edu/research/highschool/primes/materials/2013/Gowravaram.pdf#page=17), Conjecture 6.3 asks for the Wilf-equivalence of \(2+1+1\) and the diamond among interval orders; Open Problem 6.4 asks for other nontrivial equivalences.

> **Paraphrase.** Are the disjoint union of a two-element chain and two singletons, and the diamond, Wilf-equivalent in interval orders? Are there other nontrivial Wilf-equivalences? [Gowravaram (2013), p. 17](https://math.mit.edu/research/highschool/primes/materials/2013/Gowravaram.pdf#page=17).

Let \(C_2\) be the two-element chain and \(A_k\) the \(k\)-element antichain. For all \(k\ge1\) and \(n\ge0\), the number of unlabeled \(n\)-element interval orders avoiding the induced pattern \(Q_k=C_2\sqcup A_k\) equals the number avoiding \(P_k=1\oplus A_k\oplus1\). Here \(\sqcup\) is disjoint union and \(\oplus\) ordinal sum. Their common generating function is explicitly rational using matrices of order \(2^{k-1}\); at \(k=2\) it is
\[
 \frac{(1-x)(1-3x)}{1-5x+6x^2-x^3}.
\]

## Proof

### Canonical intervals and two statistics

A nonempty interval order has a unique canonical multiset of closed integer intervals on \(1,\ldots,m\), each integer used as both a left and a right endpoint (equivalently, a Fishburn matrix). Its strict order is \([a,b]<[c,d]\) iff \(b<c\). To see the bijection, list its distinct strict downsets in increasing order \(\emptyset=D_1\subsetneq\cdots\subsetneq D_m\). Assign each \(p\) endpoints \(\ell(p)\) with \(D(p)=D_{\ell(p)}\), and \(r(p)\), the largest \(j\) with \(p\notin D_j\). Then \(r(p)\ge\ell(p)\) and comparisons agree. Left endpoints all occur by definition; right endpoints \(j<m\) arise from \(D_{j+1}\setminus D_j\), and a maximal element gives right endpoint \(m\). Conversely, the sets of intervals ending before each integer are the distinct downsets by the nonempty endpoint conditions; reconstruction gives the multiset back. The empty order has the empty multiset.

Define, with multiplicity and empty maxima equal to zero,
\[
 g=\max_{1\le j<m}\#\{[a,b]:a\le j<b\},
 \quad h=\max_{1\le j\le m}\#\{[a,b]:1<a\le j\le b<m\}.
\]
An induced \(Q_k\) exists iff \(g\ge k\). If \(k\) copies span the gap from \(j\) to \(j+1\), the intervals ending at \(j\) and starting at \(j+1\) provide the chain, incomparable to each mutually intersecting copy. Conversely any isolated copy in \(Q_k\) meets both chain intervals, so spans the gap immediately after the right endpoint of the first chain element.

An induced \(P_k\) exists iff \(h\ge k\). For \(k\) interior intervals meeting at an integer, choose a lower interval ending one less than their smallest left endpoint, and an upper interval starting one more than their largest right endpoint. These exist by canonical endpoint conditions. Conversely the middle antichain of an induced \(P_k\) consists of interior pairwise-intersecting intervals, hence all contain a common integer.

### Operations

Set \(U=(1-x)^{-1}\), \(L=xU=U-1\). A state is a composition of total at most \(k-1\), including the empty composition \(e\); there are \(2^{k-1}\) states. For a starting state \(a=(a_1,\ldots,a_r)\), the matrix \(D\) counts all tuples of deletions \(0\le d_i\le a_i\), with destination the positive entries of \(a_i-d_i\) in order, counted separately per tuple. No deletion contributes the identity. The matrix \(J\) appends a positive number \(t\) with weight \(x^t\) if the sum remains at most \(k-1\). Let \(R=L\,\mathrm{Id}+UJ\) and \(C=UD-\mathrm{Id}\). Products act from left to right with starting states in rows. The constant term of \(R\) is zero.

### Counting \(Q_k\)-avoiders

Sweep endpoints left to right. The pending groups consist of open interval copies grouped by original left endpoints in increasing order. The condition \(g<k\) is exactly the cap \(k-1\) immediately after each endpoint. At an endpoint first choose old closures by \(D\). Introduce \(s\ge1\) intervals, of which \(t\ge0\) survive. For \(t=0\), the total weight over \(s\ge1\) is \(L\); for \(t>0\), summing \(s\ge t\) gives \(Ux^t\). This is \(R\). The forbidden cases with no ending interval have no old closure and \(s=t>0\), counted exactly by \(J\). Hence \(M=DR-J\). Every detailed walk from \(e\) to \(e\) reconstructs the canonical multiset by retaining original left-endpoint indices and recording closure multiplicities. Each multiset gives its unique detailed walk. Repeated copies with equal endpoints are indistinguishable; choices at different original left endpoints remain distinct even if reduced states coincide. Intermediate visits to \(e\) and the empty walk are allowed.
\[
 F_Q=((\mathrm{Id}-M)^{-1})_{ee}.
\]
The formal inverse exists because every endpoint introduces a positive number of copies.

### Counting \(P_k\)-avoiders

For \(m=0,1\) all orders are antichains, contributing \(U\). Otherwise split the intervals into \([1,j]\), \(1\le j<m\), with multiplicity \(a_j\); \([i,m]\), \(1<i\le m\), with multiplicity \(b_i\); \([1,m]\), multiplicity \(z\); and the interior intervals \([i,j]\) with \(1<i\le j<m\). At the boundaries column 1 forces \(a_1\ge1\), row \(m\) forces \(b_m\ge1\), and \(z\ge0\) is arbitrary. This also supplies row 1 and column \(m\), giving combined weight \(L^2 U\).

Sweep only interior endpoints \(j=2,\ldots,m-1\), maintaining interior pending groups. First introduce \(s\ge0\) interior copies: if none, then \(b_j>0\) is required for a nonempty row, giving weight \(L\); otherwise \(b_j\) is arbitrary, giving \(UJ\). This is \(R\), with the cap now applied before closures, exactly the condition \(h<k\). Then perform interior closures by \(D\); if there is a positive closure \(a_j\) is arbitrary, whereas no closure forces \(a_j\ge1\). Hence the operation is \(C=UD-\mathrm{Id}\). The interior sweep from \(e\) to \(e\) reconstructs each full canonical multiset with its boundary multiplicities. The interior walk can be empty, corresponding to \(m=2\). Thus
\[
 F_P=U+L^2U((\mathrm{Id}-RC)^{-1})_{ee}.
\]

### Identity and evaluation

Since \(U-L=1\) and \(R=L\,\mathrm{Id}+UJ\),
\[
 U(\mathrm{Id}-M)=U\,\mathrm{Id}-UDR+UJ
                 =\mathrm{Id}+R-UDR=\mathrm{Id}-CR.
\]
Therefore \(F_Q=U((\mathrm{Id}-CR)^{-1})_{ee}\). The formal geometric series gives
\[
 (\mathrm{Id}-CR)^{-1}=\mathrm{Id}+C(\mathrm{Id}-RC)^{-1}R.
\]
The \(e\)-row of \(D\) is the identity row, so the \(e\)-row of \(C\) is \(L\) times the identity row. The \(e\)-column of \(J\) vanishes, so the \(e\)-column of \(R\) is \(L\) times the identity column. Taking the \(ee\) entry proves
\[
 F_Q=U+UL^2((\mathrm{Id}-RC)^{-1})_{ee}=F_P.
\]
Rationality follows from the finite matrices of rational entries with inverses defined formally at \(x=0\). Equality for every \(k\) also proves equidistribution of \(g,h\) at each size.

For \(k=2\), the two states are \(e,(1)\), and
\[
 D=\begin{pmatrix}1&0\\1&1\end{pmatrix},\quad
 J=\begin{pmatrix}0&x\\0&0\end{pmatrix},\quad
 M=\begin{pmatrix}L&xL\\L&2L\end{pmatrix}.
\]
The required entry is \((1-2L)/((1-L)(1-2L)-xL^2)\); substituting \(L=x/(1-x)\) gives the displayed rational function, with initial counts \(1,1,2,5,14,42,131,417,1341,\ldots\).

## Related Work and scope

The canonical representation is classical. Gowravaram already enumerated diamond avoidance (Theorem 4.5, pp. 12–13); this is not new. [Mansour and Shattuck (2012), Theorem 3.3](https://arxiv.org/pdf/1207.3755v1#page=11) independently enumerated \(0123\)-avoiding ascent sequences by the same rational function, a distinct restriction. Here the equality of the two poset avoidance counts is established for every \(k\). The \(k=2\) result confirms Conjecture 6.3; at \(k\ge3\) the patterns have different heights and connectedness, so they are neither isomorphic nor dual. They are different from the previously known equivalences in the source and answer the existential Open Problem 6.4. No full classification of all equivalences or resolution of other open problems in the paper is claimed.

[Liu, Kitaev and Zhang (2026), p. 3](https://arxiv.org/pdf/2604.06735v3#page=3), describe a related manuscript by Liu, Kitaev, Lv and Zhang, submitted in 2025, on joint avoidance of a specified set of five poset patterns. The list includes the diamond but not \(Q_2\); the full manuscript was unavailable for inspection. No absolute priority claim is made.

## AI Usage and independent review

OpenAI Dot developed the two finite-state enumerations and the matrix identity and assisted in producing the proof and consulting the sources. A separate OpenAI Dot researcher independently reviewed the mathematics, source and previous work. No formal verification claim is made.

