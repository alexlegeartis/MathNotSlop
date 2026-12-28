# Eventual stabilization of exact-multiplicity taxicab numbers (2024)

Alexey Kravatskiy

## Abstract
Benfield, Lippard and Roy conjectured that for each fixed exponent and exact multiplicity the generalized taxicab minimum eventually either increases by one at every step or is undefined at every step. We establish the dichotomy by combining the classical fixed-length Waring theorem with a uniform bound on the excess over the number of summands.

## The question
For integers \(k\ge2\), \(j\ge1\) and \(m\ge2\), let \(\operatorname{Taxicab}(k,j,m)\) denote the least positive integer expressible as a sum of exactly \(j\) positive integer \(k\)-th powers in exactly \(m\) ways, disregarding order, or undefined if there is none.

[Benfield, Lippard and Roy (2024), Conjecture 1.6, p. 3](https://arxiv.org/pdf/2404.08190v1#page=3) asks whether for each fixed \(k,m\ge2\) there exists \(J\) such that either
\[
\operatorname{Taxicab}(k,j+1,m)=\operatorname{Taxicab}(k,j,m)+1\quad (j\ge J),
\]
or the minimum is undefined for every \(j\ge J\). The journal version, published online in December 2024, numbers this assertion [Conjecture 1.7, p. 3](https://doi.org/10.1007/s11139-024-00968-6).

For \(E\ge0\), let \(P_k(E)\) count its unordered partitions into positive parts \(i^k-1\), \(i\ge2\), allowing repetitions and counting the empty partition of zero. Put \(A_{k,m}=\{E\ge0:P_k(E)=m\}\).

**Theorem.** For each \(k,m\ge2\), the set \(A_{k,m}\) is finite, and for every sufficiently large \(j\), the integers with exactly \(m\) unordered representations as a sum of \(j\) positive \(k\)-th powers are exactly \(\{j+E:E\in A_{k,m}\}\). Thus the minimum is eventually undefined if \(A_{k,m}\) is empty, and otherwise eventually equals \(j+\min A_{k,m}\).

## Proof
Write \(w_i=i^k-1\) for \(i\ge2\), and let \(P_{k,j}(E)\) count only those partitions counted by \(P_k(E)\) that have at most \(j\) parts.

Representations of \(L\) in exactly \(j\) positive \(k\)-th powers correspond bijectively to partitions of \(E=L-j\) into at most \(j\) parts \(w_i\): subtract one from each summand and omit zeros. The inverse restores the ones. Thus the representation count is \(P_{k,j}(E)\), and for every fixed \(E\ge0\),
\[
P_{k,j}(E)=P_k(E)\qquad(j\ge\lfloor E/w_2\rfloor).
\]

The crucial issue is to bound \(E\) uniformly in \(j\). Zenkin's fixed-length positive-power representation theorem, as stated in [Benfield and Lippard (2025), Theorem 1.1, p. 2](https://arxiv.org/pdf/2404.08193v2#page=2), asserts that for each \(k\ge2\) there exists \(j_0\) such that every sufficiently large integer is a sum of exactly \(j_0\) positive \(k\)-th powers. By applying this to \(E+j_0\) and subtracting the ones, some \(B\ge0\) satisfies \(P_{k,j_0}(E)\ge1\) for every \(E\ge B\).

Since \(w_4=(2^k+1)w_2\), put \(E_0=mw_4\) and \(H=m(2^k+1)\). For \(r=0,\ldots,m\), partition \(E_0\) into \(r\) copies of \(w_4\) and \((m-r)(2^k+1)\) copies of \(w_2\). All \(m+1\) partitions are distinct and use at most \(H\) parts.

If \(E\ge B+E_0\), take any partition of \(E-E_0\) into at most \(j_0\) parts and append it to each of these \(m+1\) partitions. Adding the same multiplicity vector is injective. Thus the resulting partitions are distinct and each contains at most \(H+j_0\) parts, proving the uniform inequality
\[
P_{k,j}(E)\ge m+1\qquad(E\ge B+E_0,\ j\ge H+j_0).
\]
The same inequality holds for \(P_k(E)\), so \(A_{k,m}\subset[0,B+E_0)\) is finite.

Set \(M=B+E_0\) and \(J=\max\{H+j_0,\lfloor(M-1)/w_2\rfloor,1\}\). For every \(j\ge J\) and \(0\le E<M\), the partition count equals the unrestricted \(P_k(E)\). For every \(E\ge M\), the count exceeds \(m\). Negative \(E\) is impossible. It follows that the complete set of integers with exactly \(m\) representations is \(\{j+E:E\in A_{k,m}\}\). Taking its minimum, when nonempty, gives the claimed dichotomy.

## Related Work
The final source, [Theorem 1.3 p. 2 and Section 7 p. 16](https://d-nb.info/1363060198/34), already gives a fixed-\(j\) search bound \(N^k(m,j)=(mj+a(k,j)+1)^k\) when \(a(k,j)\), the largest integer nonrepresentable using exactly \(j\) positive \(k\)-th powers, exists. This is not a uniform cutoff for the excess \(L-j\) as \(j\) varies. Their Section 7 retains the eventual shift/nonexistence assertion as a conjecture.

Li's 2026 squares-only [uniform excess bound, Section 7](https://doi.org/10.5281/zenodo.25267594), and the related [formalization of OEIS A374486](https://github.com/lefttosolve2/open-math-agents/blob/54cae718b4814be10513960ec0d3676fba1ba7cf/proofs/oeis-a374486.lean), already give the square-case stabilization mechanism. This note proves the full arbitrary-exponent formulation using the established Zenkin result and a multiplicity construction. Dinitz, Games and Roth's 2019 seed conjecture instead concerns a growing exponent and at-least multiplicity. No new Waring theorem, square-only result, or formula for the least eventual threshold or stable offsets is claimed.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently checked the proof and original statements and identified the squares-only uniform bound to be credited. No human or Lean verification of this note is claimed.

## References
- Brennan Benfield, Oliver Lippard and Arindam Roy. End behavior of Ramanujan's Taxicab numbers. [arXiv:2404.08190v1](https://arxiv.org/abs/2404.08190v1), 2024; *The Ramanujan Journal* 66 (2025), Article 17, published online December 25, 2024. [DOI](https://doi.org/10.1007/s11139-024-00968-6).
- A. A. Zenkin. Waring's problem from the standpoint of the cognitive interactive computer graphics. *Mathematical and Computer Modelling* 13 (1990), no. 11. [DOI](https://doi.org/10.1016/0895-7177(90)90060-Z).
- Brennan Benfield and Oliver Lippard. Integers that are not the sum of positive powers. [arXiv:2404.08193v2](https://arxiv.org/abs/2404.08193v2), 2025, Theorem 1.1.
- Hongmin Li. The last descent of partitions into squares minus one. [rStation](https://rstation.ai/problems/math/papers/161), December 16, 2026. [DOI](https://doi.org/10.5281/zenodo.25267594).
- lefttosolve2/open-math-agents. Prove the infinitude and coinfinitude conjecture for A374486, November 30, 2026. [Lean source](https://github.com/lefttosolve2/open-math-agents/blob/54cae718b4814be10513960ec0d3676fba1ba7cf/proofs/oeis-a374486.lean).
- Jeffrey H. Dinitz, Richard A. Games and Robert L. Roth. Seeds for Generalized Taxicab Numbers. *Journal of Integer Sequences* 22 (2019), Article 19.3.3. [arXiv:1901.09053v1](https://arxiv.org/abs/1901.09053v1).
