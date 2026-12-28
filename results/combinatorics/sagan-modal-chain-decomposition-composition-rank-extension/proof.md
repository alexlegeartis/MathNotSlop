# A modal chain decomposition for a rank extension of composition ideals

## Question

Sagan's [published §3.3, p. 410 (2009; online 2008)](https://emis.de/ft/43810#page=6) asks for a modal chain decomposition of the componentwise composition ideal \(K(\ell^k)\), or of a related poset with the same ranks, to give a combinatorial proof of its known unimodality.

For a finite cap tuple \(c=(c_1,\ldots,c_k)\) of positive integers, let \(X_c\) consist of the words \(u=(u_1,\ldots,u_j)\) where \(0\le j\le k\) and \(1\le u_i\le c_i\). Rank is \(|u|=\sum_i u_i\). The original ideal \(K(c)\) orders the words componentwise after padding trailing zeros. A modal chain decomposition (MCD) partitions a graded poset into saturated chains, all passing through one common rank.

## The related poset

For \(k>0\) put \(\ell=c_1\), \(d=(c_2,\ldots,c_k)\). Define \(R_c\) by the transitive closure of these upward moves:

1. Increase any existing part by one within its cap, or append a part of size one if a position is available.
2. Reset the first part: \((\ell,x)\to(1,y)\) for \(x,y\in X_d\) satisfying \(|y|=|x|+\ell\).

The empty cap tuple gives the singleton poset. Each move increases rank by exactly one. This guarantees acyclicity and that each edge is a cover. The ordinary moves give a path from the minimum empty word to every word and from every word to the maximum \(c\). Thus \(R_c\) is a graded extension of \(K(c)\) on exactly the same rank sets.

**Theorem.** Every \(R_c\) admits an MCD.

## Proof

Induct on \(k\). The empty tuple has a singleton chain. For nonempty \(c\), suppose the tail \(R_d\) has modal chains \(D_1,\ldots,D_N\) with common rank \(m\). Chain \(D_i\) contains exactly one word of each rank of an interval \([a_i,b_i]\), with \(a_i\le m\le b_i\). Set

\[
I(t)=\{i:a_i\le t\le b_i\}.
\]

The sets \(I(t)\) are increasing by inclusion for \(t\le m\), and decreasing for \(t\ge m\). Let \(e\) be the \(N\)-th smallest of the \(2N\) values \(a_i+\ell,b_i+1\), counting multiplicities, and set \(M=\max(m,e)\). All event values are positive and all \(a_i+\ell\le m+\ell\), so \(1\le M\le m+\ell\le |c|\).

We have

\[
 |I(r-\ell)|\le |I(r)|\quad(r<M),\qquad
 |I(r-\ell)|\ge |I(r)|\quad(r\ge M).
\]

Indeed, for \(r\le m\), \(I(r-\ell)\subseteq I(r)\), and for \(r\ge m+\ell\), the reverse inclusion holds. In the intervening range \(m\le r\le m+\ell\),

\[
 I(r-\ell)=\{i:a_i+\ell\le r\},\qquad
 I(r)=\{i:b_i+1>r\}.
\]

The reverse inequality holds exactly when the number of event values not exceeding \(r\) is at least \(N\), that is, \(r\ge e\). This also handles the weak inequalities at the endpoints.

At rank zero match the empty word to \((1)\). For every rank pair \(r,r+1\) with \(r\ge 1\), first match each lower word \((a,x)\), \(a<\ell\), to \((a+1,x)\). This bijects all such lower words with the upper words of first part greater than one.

The remaining lower words are \((\ell,x)\) with \(|x|=r-\ell\); the remaining upper words are \((1,y)\) with \(|y|=r\). Each lower word corresponds to a unique label in \(I(r-\ell)\), and each upper word to one in \(I(r)\). Match common labels first and then the remaining labels in any fixed linear order until the smaller set is exhausted. Every pair is a reset edge. The displayed inequalities guarantee that the matching saturates the lower rank for \(r<M\), and the upper rank for \(r\ge M\). If \(\ell=1\) there are simply no first-part increase pairs; the reset rule still applies.

The union of all these matchings is a collection of disjoint directed paths, with indegree and outdegree each at most one. Since ranks increase by one along all edges, their components are saturated chains. Each vertex below rank \(M\) has a successor; each vertex above \(M\) has a predecessor. Hence every chain passes through \(M\), establishing the theorem inductively.

For rectangular caps \(c=(\ell,\ldots,\ell)\), following these chains gives successive injections up to \(M\) and reverse injections thereafter. This supplies the published combinatorial proof of unimodality without invoking the known algebraic theorem. The poset extension was specified before constructing the chains; only ordinary increases and the first-letter resets are used.

## The proposed modal rank

The suggested rank \(\lceil k(\ell+1)/2\rceil-1\) need not be a maximum. For \(k=29,\ell=2\), a composition of \(n\) with \(j\) parts has \(n-j\) parts equal to two, so

\[
c^{29,2}(n)=\sum_{j=\lceil n/2\rceil}^{\min(29,n)}\binom{j}{n-j}.
\]

This gives the exact comparison \(c^{29,2}(42)=131901368>131688362=c^{29,2}(43)\). The suggested rank is 43. It cannot be modal in any MCD on these rank sets.

## Scope and related work

Sagan proved the rank-unimodality result algebraically; the achievement here is the direct combinatorial construction in a specified related poset. His [July 2007 preprint, Question 3.6](https://arxiv.org/pdf/0707.1052v1#page=7) asks for an MCD of the actual componentwise ideal \(K(c)\). The May 2008 author revision and final published question explicitly permit a related poset with the same ranks. Our reset edges need not be comparisons in \(K(c)\), so we do not claim to resolve the stronger preliminary question.

Zhong's [symmetric-chain theorem for fixed-length weak compositions](https://doi.org/10.1007/s00026-022-00624-0) concerns rank-symmetric products of chains. Vatter's [2026 survey](https://doi.org/10.46298/dmtcs.17543) reproduces the algebraic proof and distinguishes generalized subword order. Ari's [2026 preprint](https://hexagonmath.org/2612.05927v1) concerns the broader rank-unimodality question for generalized subword ideals. None of these results is asserted to be new here.

OpenAI Dot developed the argument and checked the primary source. A separate OpenAI Dot researcher independently reviewed the proof, both source versions and the exact rank example, including checks on small cap tuples. No human referee report or formal verification is claimed.
