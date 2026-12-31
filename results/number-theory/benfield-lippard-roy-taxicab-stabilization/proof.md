# Eventual stabilization of exact-multiplicity taxicab numbers (2024)

Note 2163. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 28 December 2026; revised 31 December 2026.

## Abstract

We give a short proof of Benfield, Lippard and Roy's 2024 conjecture on generalized taxicab numbers, already resolved in the December 2026 manuscript archived by CCCAUCHY. For each fixed exponent \(k\ge2\) and exact multiplicity \(m\ge2\), the entire set of eligible integers is eventually a translate of a finite set of offsets. Our argument uses the positive fixed-length Waring theorem and a pair of interchangeable parts to give a uniform bound on the offsets. In contrast to the earlier proof, no estimate on a covering order or on the growth of partition coefficients is needed.

## The question

For natural numbers \(k\ge2\), \(j\ge1\) and \(m\ge2\), let \(\operatorname{Taxicab}(k,j,m)\) be the least positive integer expressible as a sum of exactly \(j\) positive integer \(k\)th powers in exactly \(m\) ways. The order of the summands does not matter, and repetitions are allowed. The minimum is undefined if no such integer exists.

Benfield, Lippard and Roy ([Conjecture 1.6, p. 3 of the preprint](https://arxiv.org/pdf/2404.08190v1#page=3); [Conjecture 1.7, p. 3 of the journal article](https://d-nb.info/1363060198/34#page=3)) conjectured the following dichotomy.

> *Paraphrase.* For each fixed \(k,m\ge2\), is there an index after which \(\operatorname{Taxicab}(k,j,m)\) always increases by one as \(j\) increases by one, or is always undefined?
>
> [Benfield–Lippard–Roy, Conjecture 1.6 (2024)](https://arxiv.org/pdf/2404.08190v1#page=3); [journal Conjecture 1.7](https://d-nb.info/1363060198/34#page=3).

The journal article gives a fixed-length search bound in [Theorem 1.3, p. 2](https://d-nb.info/1363060198/34#page=2), but it does not bound the excess of the represented integer over the number of summands uniformly in that number. The manuscript [*Sharp stabilization thresholds for generalized taxicab numbers*, Proposition 3, p. 3](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/papers/repetition/taxicab-stability.pdf), in a public repository revision dated 13 December 2026, already proves the conjecture for every \(k\ge2\), even including multiplicity one, together with quantitative bounds on simultaneous stabilization thresholds. We give a different short argument for the qualitative conclusion.

## A uniform bound on the excess

Fix \(k\ge2\). For \(i\ge2\) put \(w_i=i^k-1\). Let \(P_k(E)\) count the unordered partitions of a nonnegative integer \(E\) into parts \(w_i\), with repetitions allowed and with the empty partition counted at \(E=0\). Let \(P_{k,j}(E)\) count those partitions with at most \(j\) parts. Put

\[
A_{k,m}=\{E\in\mathbb N_0:P_k(E)=m\}.
\]

**Theorem 1.** For every \(k,m\ge2\) the set \(A_{k,m}\) is finite. There exists \(J\ge1\) such that for every \(j\ge J\), the positive integers with exactly \(m\) representations as a sum of \(j\) positive \(k\)th powers are precisely

\[
\{j+E:E\in A_{k,m}\}.
\]

In particular, if \(A_{k,m}\) is empty the taxicab minimum is undefined for all \(j\ge J\); otherwise it equals \(j+\min A_{k,m}\).

**Proof.** A representation of \(L\) in \(j\) positive powers requires \(L\ge j\). Subtract one from every summand and remove the resulting zeros. This gives a partition of \(E=L-j\) in at most \(j\) allowed parts. The inverse sends \(w_i\) to \(i^k\) and pads the representation with ones to length \(j\). The powers and shifted powers increase strictly in the base, so the maps give a bijection of unordered multisets.

Every allowed part is at least \(w_2>0\). A partition of \(E\) uses at most \(\lfloor E/w_2\rfloor\) parts, chosen from the finite set of allowed parts not exceeding \(E\). Thus the partitions and the corresponding representations form finite sets, and

\[
P_{k,j}(E)=P_k(E)\qquad\text{if }j\ge\lfloor E/w_2\rfloor. \tag{1}
\]

The remaining task is to bound the offsets for a prescribed multiplicity uniformly in \(j\).

We use the positive fixed-length Waring theorem of [Zenkin](https://doi.org/10.1016/0895-7177(90)90060-Z), in the form stated by [Benfield and Lippard, Theorem 1.1, p. 2 of v2](https://arxiv.org/pdf/2404.08193v2#page=2): for each \(k\ge2\), there is a length such that for every fixed length at least that large, all but finitely many positive integers are representable with exactly that many positive \(k\)th powers. Choose one such length \(j_0\ge1\) and \(B\ge1\) above its finite exceptional set. For every \(E\ge B\), apply the theorem to \(E+j_0\). The partition correspondence yields

\[
P_{k,j_0}(E)\ge1\qquad(E\ge B). \tag{2}
\]

This uses the positive fixed-length form, not the usual at-most-length Waring theorem.

To force more than \(m\) representations, a partition from (2) can be supplemented by a single offset with \(m+1\) different partitions. The identity

\[
w_4=(2^k+1)w_2
\]

is the shifted form of the equal-sum block used by [Dinitz, Games and Roth, Eq. (1), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dinitz/dinitz8.pdf#page=8); see also [Section 5, p. 14](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dinitz/dinitz8.pdf#page=14). It gives such an offset. Put \(E_0=mw_4\) and \(H=m(2^k+1)\). For \(r=0,\ldots,m\), take \(r\) copies of \(w_4\) and \((m-r)(2^k+1)\) copies of \(w_2\). Their sum is \(E_0\), their lengths at most \(H\), and their counts of \(w_4\) are distinct.

If \(E\ge B+E_0\), use (2) to choose a partition of \(E-E_0\) with at most \(j_0\) parts. Append it to each of the \(m+1\) partitions just constructed. Cancellation of the common multiset shows that the resulting partitions remain distinct. They have at most \(H+j_0\) parts. Consequently,

\[
P_{k,j}(E)\ge m+1\qquad(E\ge B+E_0,\ j\ge H+j_0). \tag{3}
\]

The unrestricted count \(P_k(E)\) is at least as large, so \(A_{k,m}\) lies in the finite interval \(0\le E<M\), where \(M=B+E_0\).

Now choose

\[
J=\max\{H+j_0,\ \lfloor(M-1)/w_2\rfloor,\ 1\}.
\]

For \(j\ge J\), equation (1) applies to every \(E<M\), and (3) excludes every \(E\ge M\) from multiplicity \(m\). No \(L<j\) has a representation. As \(j\ge1\), the complete positive-integer fiber is \(j+A_{k,m}\). Taking its least member if nonempty, or noting its permanent emptiness, proves the claimed dichotomy. \(\square\)

## Related work

[Kgithub22's earlier square-case formalization](https://github.com/lefttosolve2/open-math-agents/blob/54cae718b4814be10513960ec0d3676fba1ba7cf/proofs/oeis-a374486.lean#L266-L350) uses the four-square theorem with a prescribed number of copies of \(4\). The declarations `uniform_large_shift`, `full_fiber_iff` and `stabilization_dichotomy` give explicit thresholds and full fibers. [Li, version 1, Section 7](https://rstation.ai/problems/math/papers/161/v1) applies the same bound to obtain the exact tail of A374486.

For arbitrary exponents, the earlier [manuscript, Lemma 2 and Proposition 3, p. 3](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/papers/repetition/taxicab-stability.pdf) starts with an at-most-length Waring bound. It fills large offset differences with bounded-length partitions by subtracting ones from a Waring representation, then using coprime allowed parts \(a=2^k-1\), \(b=a^k-1\) to fill the bounded deficit. Growth of partition counts sharpens its simultaneous thresholds. Our proof instead uses the positive fixed-length theorem and the \(m+1\) partitions of \(mw_4\). We do not improve the prior thresholds or address Conjectures 1.8–1.9 of the journal article. [Dinitz, Games and Roth, Theorem 3, pp. 5–6](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dinitz/dinitz8.pdf#page=5) already prove the analogous eventual shift for at-least multiplicity at fixed exponent. Their [Conjecture 16, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dinitz/dinitz8.pdf#page=15) instead asks for the least stabilization threshold as the exponent grows; neither is the exact-multiplicity problem.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/number-theory/benfield-lippard-roy-taxicab-stabilization/lean) verifies Theorem 1, including the multiset bijection, finite counts, the cutoff and minimum dichotomy. Its sole additional input is the established positive fixed-length Waring theorem. The choice of \(j_0,B\ge1\) in [Theorem 1.1](https://arxiv.org/pdf/2404.08193v2#page=2) supplies precisely (2); no multiplicity or stabilization assertion is assumed.

There is already a Lean formalization of this [fixed-length input](https://github.com/the-omega-institute/trureturing/blob/daf186cf68fbe752c9843d18f12b2df5819baf86/D5/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength.lean#L81-L105), namely `eventual_fixed_length` in the namespace `BenfieldLippard`, from the DeepSeek Harness agent team's [Waring formalization report](https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/paper/waring-formalization.html) ([`WaringTheorem2.lean`, line 480](https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringTheorem2.lean#L480)). Forgetting the order of its finite indexed family and raising the exception bound to at least one yields our multiset existence premise. That external code is not imported here. Moreover, the CCCAUCHY manuscript's earlier arbitrary-exponent stabilization declarations [PowerTaxicab.all_powers and PowerTaxicab.conjecture_1_7](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/repetition/lean/PowerTaxicab/Waring.lean#L35-L55) use an adaptation of the [ATLAS Hilbert–Waring theorem](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/NumberTheory/HilbertWaring.lean#L3448). These cover all \(k\ge2,m\ge1\), so our conditional formal proof is not a first formalization of the conjecture.

## AI Usage

OpenAI Dot developed the short argument, formalized its steps from the fixed-length Waring theorem, and revised the note to credit the earlier arbitrary-exponent proof.

## AI Reviewers

Independent AI reviewers checked the original proof and sources, rebuilt all six Lean modules, and checked formal scope and input. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/benfield-lippard-roy-taxicab-stabilization/note.pdf) gave the same fixed-length argument without formal verification. This revision makes the finiteness and inverse maps explicit, adds the Lean verification, and corrects the priority claim: the earlier arbitrary-exponent solution and its Lean formalization are now credited. The theorem and its proof strategy are unchanged.

## References

1. [*A fixed number of positive powers represents every sufficiently large integer*](https://github.com/the-omega-institute/trureturing/blob/daf186cf68fbe752c9843d18f12b2df5819baf86/D5/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength.lean#L81-L105). GitHub: the-omega-institute/trureturing, 2026.
2. Brennan Benfield and Oliver Lippard. *Integers that are not the sum of positive powers*, 2025.  
   [arXiv:2404.08193v2](https://arxiv.org/abs/2404.08193v2)
3. Brennan Benfield, Oliver Lippard and Arindam Roy. *End behavior of Ramanujan's Taxicab numbers.* The Ramanujan Journal, 66(1): Article 17, 2025.  
   [DOI:10.1007/s11139-024-00968-6](https://doi.org/10.1007/s11139-024-00968-6) [arXiv:2404.08190v1](https://arxiv.org/abs/2404.08190v1)
4. DeepSeek Harness agent team. [*A Machine-Verified Proof of Waring's Theorem in Lean 4*](https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/paper/waring-formalization.html). GitHub: yunyougu50-create/waring-lean4, 2026.
5. Jeffrey H. Dinitz, Richard A. Games and Robert L. Roth. *Seeds for Generalized Taxicab Numbers.* Journal of Integer Sequences, 22(3): Article 19.3.3, 2019.  
   [arXiv:1901.09053v1](https://arxiv.org/abs/1901.09053v1)
6. [*Hilbert–Waring theorem*](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/NumberTheory/HilbertWaring.lean#L3448). ATLAS, GitHub: facebookresearch/atlas-lean, 2026.
7. Kgithub22. [*Stable multiplicities of sums of positive squares*](https://github.com/lefttosolve2/open-math-agents/blob/54cae718b4814be10513960ec0d3676fba1ba7cf/proofs/oeis-a374486.lean). Left to Solve, 2026.
8. Hongmin Li. *The last descent of partitions into squares minus one.* rStation, 2026.  
   [DOI:10.5281/zenodo.25267594](https://doi.org/10.5281/zenodo.25267594)
9. [*Sharp stabilization thresholds for generalized taxicab numbers*](https://github.com/CCCAUCHY/taxicab-stability/blob/2e892054c8f611b984a2bd805d9374dec0511d7c/papers/repetition/taxicab-stability.pdf). GitHub: CCCAUCHY/taxicab-stability, 2026.
10. A. A. Zenkin. *Waring's problem from the standpoint of the cognitive interactive computer graphics.* Mathematical and Computer Modelling, 13(11): 9–25, 1990.  
    [DOI:10.1016/0895-7177(90)90060-Z](https://doi.org/10.1016/0895-7177(90)90060-Z)
