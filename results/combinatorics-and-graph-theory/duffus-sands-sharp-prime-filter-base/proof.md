# Equality and fixed-rank asymptotics for the Duffus–Sands inequality (1999)

Note 1243. Alexey Kravatskiy. First published 24 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We revisit the optimal exponential base in the Duffus–Sands prime-filter inequality for finite distributive lattices. Both original questions were answered and Lean-verified by Jaime Nistal with OpenAI Codex on 4 December 2026. Adopting his analytical residual-chain proof, we identify the equality cases at the sharp base: Boolean lattices and a single nine-element lattice. We also give a fixed-rank asymptotic: if $c_n$ is the infimum of sufficient bases greater than one for lattices with $n$ join-irreducibles, then $\log c_n\sim 2\log(n)/n$. These companions are distinguished from the prior solutions; we make no firstness claim.

For a finite distributive lattice $L$, write $N=|L|$, $n=|J(L)|$, and $u(a)=|\{x\in L:a\le x\}|$ for a join-irreducible $a\in J(L)$. Duffus and Sands [1], p. 98, equation (7) and the final two problems, ask for the least universal $c>1$ satisfying
$$
\sum_{a\in J(L)}c^{u(a)}\ge n c^{N/2},
$$
and whether each fixed $c>1$ suffices for all sufficiently large finite distributive lattices. Their Theorem 1 proves the inequality for $c=4$; their nine-element example supplies the sharp lower witness. The case $c=1$ is tautological, and we do not address the separate general-lattice equation (3) or Frankl's general conjecture.

Jaime Nistal with OpenAI Codex [2] gave both exact answers in a paper dated 4 December 2026, Theorems 1–2, preceding this note's first addition. Its immutable source commit also contains Lean proofs: [DuffusSandsSharpLattice.lean](https://github.com/n1stal/conjecture-lab/blob/b2a017a46a996a4df8485e2711d8e4bac2d78e34/research/duffus-sands-1999/lean/DuffusSandsSharpLattice.lean) establishes sharpness and [DuffusSandsLattice.lean](https://github.com/n1stal/conjecture-lab/blob/b2a017a46a996a4df8485e2711d8e4bac2d78e34/research/duffus-sands-1999/lean/DuffusSandsLattice.lean) the eventual result. We adopt the analytical lift count and residual-chain inequalities of that earlier proof, refine their strictness to classify equality at the threshold, and present the fixed-rank logarithmic asymptotic companion, not stated in that paper. The two original historical answers are not new here.

**Theorem 1.** Let $q_*>1$ be the unique root of $3q^8-4q^7+1=0$ in $(1,\infty)$. The inequality above holds for every finite distributive lattice if and only if $c\ge q_*^2$ (for $c>1$). At $c=q_*^2$, equality occurs exactly for Boolean lattices, including the one-element lattice, and for the nine-element lattice consisting of the Boolean lattice on three atoms with one extra greatest element. For each $n\ge2$, let $c_n$ be the infimum of bases $c>1$ sufficient for every such lattice with $n$ join-irreducibles. Then $c_n\le n^{2/(n-1)}$ and $$\lim_{n\to\infty}\frac{\log c_n}{2\log n/n}=1.$$ In particular each fixed $c>1$ works for all sufficiently large $N$. The universal threshold and the last consequence reproduce Nistal’s earlier results; equality and the fixed-rank limit are companion statements.

**Proof.**

### Counting ideals

Represent \(L\) by the order ideals of \(P=J(L)\) using Birkhoff's theorem. Conversely, for every finite poset \(P\), the lattice of its lower ideals is a finite distributive lattice and its join-irreducibles are exactly the principal nonempty ideals, ordered as \(P\). Thus the universal and fixed-rank lattice questions are precisely the corresponding poset questions, in both directions. Put \(M=\min P,\ t=|M|,\ Q=P\setminus M,\ r=|Q|\), and \(q=\sqrt c\). Write \(\delta_a=2u(a)-N\) and \(S_P(q)=\sum_{a\in P}q^{\delta_a}\); the identity \(q^{\delta_a}=c^{u(a)}/c^{N/2}\) shows that the desired normalized inequality is \(S_P(q)\ge t+r\).

In the pairing used by Duffus and Sands [1], pp. 93–94, for each minimal \(a\), insertion and deletion of \(a\) biject ideals omitting \(a\) with ideals containing \(a\) but no strict successor. Consequently \(\delta_a\) is the number of ideals containing a strict successor of \(a\), and is nonnegative.

For a lower ideal \(K\) of the induced subposet \(Q\), let \(R(K)\subseteq M\) consist of all minima below some point of \(K\), and \(m(K)=|R(K)|\). The ideals of \(P\) restricting to \(K\) consist of \(K\), the forced minima \(R(K)\), and an arbitrary subset of \(M\setminus R(K)\). The fiber has \(2^{t-m(K)}\) elements. This gives
\[
 \sum_{a\in M}\delta_a=\sum_{K\text{ ideal of }Q}m(K)2^{t-m(K)}.
\]
Every nonempty \(K\) has at least one forced minimum. If \(1\le m\le t\), then \(m2^{t-m}\ge m(1+t-m)\ge t\). The \(r\) distinct nonempty principal ideals of \(Q\) therefore give \(\sum\delta_a\ge tr\). If \(Q\) is not a chain, the union of principal ideals of two incomparable elements is another nonempty ideal, so the stronger estimate \(\sum\delta_a\ge t(r+1)\) holds. These are Nistal’s lift counts [2], Section 2, Lemma 3, which we use in the proof below.

For \(q\ge1\) and integers \(z,b\), discrete Bernoulli gives \(q^z\ge q^b+(z-b)(q-1)q^b\). For negative powers this follows from ordinary Bernoulli at \(q^{-1}\) and \(q^{-1}-1\ge1-q\). Applying this supporting line at \(b=r\) yields \(\sum_{a\in M}q^{\delta_a}\ge t q^r\); at \(b=r+1\) it yields \(tq^{r+1}\) if \(Q\) is not a chain. The full sum is strictly larger than the minimal sub-sum whenever \(r>0\).

For a fixed poset, validity at \(q=p>1\) persists at every \(q\ge p\), including strict validity. Indeed \(p=e^{\theta\log q}\), with \(\theta=\log p/\log q\in(0,1]\). Convexity of the exponential gives \(p^z\le\theta q^z+(1-\theta)\) termwise. Summing and dividing by positive \(\theta\) proves the assertion.

### Size-dependent upper bound and logarithmic asymptotic

For \(n=t+r\ge2\), the concavity of \(\log\) on \([1,n]\) gives \(\log t\ge(t-1)\log n/(n-1)\). Hence \(q\ge n^{1/(n-1)}\) implies \(tq^r\ge n\). This proves \(c_n\le n^{2/(n-1)}\) for the infimum of sufficient bases \(c>1\) at fixed \(n\). Since \(N\le2^n\), every fixed \(c>1\) works whenever \(N\) is sufficiently large, answering the latter question.

For a matching asymptotic lower bound, take the ordinal sum of \(t=\lceil 2\log n/\log 2\rceil\) mutually incomparable points and a chain of \(r=n-t\) points; \(t,r>0\) for all sufficiently large \(n\). The ideals are the \(2^t\) subsets of the minima and the \(r\) ways to add a nonempty prefix of the chain after including all minima. Thus \(N=2^t+r\), each minimum has surplus \(r\), and each chain point surplus at most \(r-2^t\). Put \(q=\exp((1-\varepsilon)\log n/n)\) for any fixed \(0<\varepsilon<1\). The first group contributes at most \(t n^{1-\varepsilon}<n/2\) eventually, since \(t=O(\log n)\). Since \(2^t\ge n^2\ge2n\) and \(r\le n\), the second group contributes at most \(nq^{-n}=n/n^{1-\varepsilon}\le n/2\) eventually. Consequently \(S_P(q)<n\) eventually. Monotonicity of validity forces \(c_n\ge q^2\). Taking the logarithmic lower bound for each \(\varepsilon\), together with the upper bound, proves the claimed limit.

### Sharp universal threshold and equality

The poset consisting of three incomparable minima and a common greatest element has nine ideals. Its surplus list is \((1,1,1,-7)\). The normalized sum is \(3q+q^{-7}\). For \(q>1\), this is at least \(4\) precisely when \(\sum_{j=1}^7q^{-j}\le3\), because \(3q+q^{-7}-4=(q-1)(3-\sum_{j=1}^7q^{-j})\). Multiplying the equality by \(q^7\) gives the polynomial \(3q^8-4q^7+1=0\). This polynomial is negative at \(127/100\) and positive at 2, by direct rational substitution. The intermediate value theorem supplies a root \(q_*>127/100>5/4\). The sum of reciprocal powers decreases strictly on \(q>1\), so that root is unique there. The witness establishes necessity and equality there.

Following Nistal [2], Section 4, we prove sufficiency and refine the strict inequalities to classify equality by induction on \(|P|\) at \(q=q_*\). For an antichain, all surpluses vanish and equality holds, including the empty poset. For a unique minimum and \(r>0\), that minimum lies below all other points. Removing it gives \(N-1\) ideals and leaves every other upper count unchanged. The minimum's surplus is \(N-2\). Thus by induction and \(N\ge |P|+1\),
\[
 S_P(q)\ge q^r+r/q>r+1.
\]
The strict inequality follows from \(q^r\ge1+r(q-1)\) and \(q-1+q^{-1}>1\). 

If \(t\ge4\), \(t(q-1)>1\), so \(tq^r\ge t+tr(q-1)\ge t+r\). For \(t=2,r\ge6\) and \(t=3,r\ge3\), the checks \(2(127/100)^6>8,\ 3(127/100)^3>6\) and induction in \(r\) give the same conclusion: multiplying a sufficient bound \(t+r\) by \(q\) covers the next integer whenever \((q-1)(t+r)\ge1\). If \(t=2,3\) and \(Q\) is not a chain, use the stronger \(tq^{r+1}\) with \(r\ge2\), starting with \(2(127/100)^3>4,\ 3(127/100)^3>5\). All these full inequalities are strict because the nonminimal summands are positive. 

It remains to consider \(Q\) a chain, \(t=2\) and \(1\le r\le5\), or \(t=3\) and \(1\le r\le2\). Every nonempty ideal of \(Q\) is principal. For \(b\in Q\), let \(D_b\) be its minimal predecessors and \(w_b=2^{t-|D_b|}\). The count formulas are
\[
 N=2^t+\sum_{b\in Q}w_b,\qquad
 \delta_a=\sum_{b:\,a\in D_b}w_b\ (a\in M),\qquad
 u(b)=\sum_{x\in Q:\,b\le x}w_x.
\]
The predecessor sets nest in chain order; this is precisely why the remaining estimates are small. Test strict inequalities at \(p=5/4<q_*\), then transfer strictness to \(q_*\).

For two minima, if at least one predecessor set is a singleton, their common minimum \(a\) belongs to every \(D_b\): every nonempty singleton predecessor set must be the same by nesting. The weights have total at least \(r+1\), so \(\delta_a\ge r+1\). The sum of the two minimal surpluses is \(2r\) because each nonempty principal ideal contributes \(2\). Consequently the minimal sum at \(p\) is at least \(p^{r+1}+p^{r-1}\): apply the supporting line at \(r+1,r-1\) to the two surpluses; their opposite deviations cancel with a nonnegative net coefficient. The least \(b\in Q\) has upper count \(\sum w_x\), hence surplus at least \(r-3\). Therefore \(S_P(p)\ge p^{r+1}+p^{r-1}+p^{r-3}>r+2\) for all five integer values \(r=1,\ldots,5\), by exact rational arithmetic.

Otherwise all predecessor sets contain both minima. Then all weights equal 1, every minimum has surplus \(r\), and the least chain point has surplus \(r-4\). If \(r\ge2\), the second least has surplus \(r-6\). Thus the bound \(2p^r+p^{r-4}+\mathbf1_{r\ge2}p^{r-6}>r+2\) follows by five exact substitutions.

For three minima, if some predecessor set omits a minimum then its contribution to the surplus sum is \(4\) rather than \(3\); total minimal surplus is at least \(3r+1\). The supporting line gives a minimal sum at least \(2p^r+p^{r+1}>r+3\) for \(r=1,2\). If all predecessor sets are full, \(N=8+r\) and each minimum has surplus \(r\). For \(r=2\), the least and second least have surpluses \(-6,-8\), giving \(3p^2+p^{-6}+p^{-8}>5\). For \(r=1\) this is exactly the four-point witness, with equality at \(q_*\). 

All non-antichain cases other than the witness are strict, which determines the equality cases at the universal threshold. An antichain has every subset as an ideal and hence gives a Boolean lattice; conversely, the join-irreducibles of a finite Boolean lattice are its atoms, forming an antichain. The exceptional case has exactly three minima below one common greatest element and hence the specified nine-element ideal lattice. Induction closes and proves the least universal base \(c_*=q_*^2\). $\square$

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/dd18940d1ac6257b1a2e619c1808abe259e11027/results/combinatorics-and-graph-theory/duffus-sands-sharp-prime-filter-base/lean) verifies the actual finite distributive lattice statements using the Birkhoff representation already formalized in Mathlib, the exact normalized ideal counts, the universal threshold, the eventual result, equality and the fixed-rank asymptotic; no external mathematical theorem parameters remain. All 23 accepted modules independently replayed, and all 17 audited declarations use standard Lean axioms (grade A). Nistal’s earlier Lean files for the sharp threshold and eventual statements are explicitly credited above. The present Lean implementation verifies an adopted sharp proof and separate companion results; the earlier Lean code or reported replay was not independently run as part of this verification. No formalization-priority claim is made.

## AI Usage

OpenAI Dot developed the fixed-rank estimate and equality refinement and the present Lean formalization. The sharp universal proof uses the earlier analytical argument of Jaime Nistal with OpenAI Codex, not an independently developed proof of the historical questions.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the primary question and earlier exact proof and Lean artifacts, and independently replayed all accepted modules of this note. This is AI review.

## Revision history

The earlier finite enumeration is replaced by Nistal’s residual-chain argument, with strictness made explicit for the equality classification. Attribution is corrected because both original questions and their Lean formalization predate this note. The fixed-rank asymptotic is retained and its finite estimates are simplified. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/duffus-sands-sharp-prime-filter-base/note.pdf) remains available.

## References

[1] Dwight Duffus and Bill Sands. An inequality for the sizes of prime filters of finite distributive lattices. *Discrete Mathematics*, 201:89–99, 1999.
[doi:10.1016/S0012-365X(98)00313-6](https://doi.org/10.1016/S0012-365X(98)00313-6)

[2] Jaime Nistal. [The optimal Duffus–Sands exponential mean and its large-lattice limit](https://github.com/n1stal/conjecture-lab/blob/b2a017a46a996a4df8485e2711d8e4bac2d78e34/papers/duffus-sands-1999/paper.tex). Conjecture Lab, research assisted by OpenAI Codex, 4 December, 2026.
