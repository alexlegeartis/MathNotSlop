# Whole pattern-avoiding permutation classes for descent sets and volume partitions

For a pattern \(p\) and an equivalence relation on \(S_n\), let \(\widetilde{\mathcal A}_n(p)\) comprise the individual permutations whose entire equivalence class avoids \(p\).

## Conjecture 7.1

If \(D\) is a prescribed descent set and \(r=|D|+1\), the positions split into \(r\) nonempty increasing runs. Every decreasing subsequence takes at most one entry from each run.

Equality is attainable. Put consecutive intervals of values into the runs, with all entries of an earlier run greater than all entries of a later run, and list each interval in ascending order. This representative has descent set \(D\) and a decreasing subsequence with one entry per run. Thus the greatest attainable decreasing subsequence length in a class is \(r\). The whole class avoids classical \(321\) precisely when \(|D|\le1\), proving Conjecture 7.1.

To enumerate the Grassmannian permutations, concatenate a subset of \([n]\) listed in ascending order with its complement in ascending order. The identity has \(n+1\) preimages, the other permutations each have one, and therefore the count is \(2^n-n\). This count and the Grassmannian inclusion in \(321\)-avoidance were known (Vella 2003, Sect. 2.2.2 and the discussion preceding Proposition 2.8, OEIS A000325); the assertion proved here is the converse for the whole descent class.

## Conjecture 7.2

In Young's cited April 2010 preprint, arXiv:1004.4159v1, the volume equivalence is defined using the regions \(C_\pi=\{x\in\prod_{a=1}^n[0,W_a]:x_{\pi(1)}\ge\cdots\ge x_{\pi(n)}\}\), for generic \(W_1<\cdots<W_n\). Its Theorem 1.2 and proof identify equality of volume polynomials with equality of the running prefix minima \(m_k=\min(\pi(1),\ldots,\pi(k))\). The journal version has the same definition and result.

The bivincular pattern \((123,\varnothing,\{0,1\})\) asks for a subsequence \(1,2,\ell\) with \(\ell>2\); adjacent positions are not required. Let \(i=\pi^{-1}(1)\) and \(j=\pi^{-1}(2)\) when \(n\ge2\). Its occurrence is equivalent to \(i<j<n\).

The running prefix minima fix the position \(i\) and record \(2\) precisely if \(j<i\). If this happens, all representatives avoid. Otherwise \(j>i\) throughout the class. If \(i=n-1\) then \(j=n\) and all representatives avoid. If instead \(i\le n-2\), swap the entry \(2\) with that at position \(i+1\). Both are after \(1\), preserving the running minima, and the resulting entries at \(i,i+1,i+2\) realize the pattern.

The exact criterion for whole-class avoidance is hence \(j<i\) or \((i=n-1,j=n)\). The disjoint cases give \(n!/2\) and \((n-2)!\) permutations. Thus the count is
\[
 n!/2+(n-2)!\quad(n\ge2)
\]
and \(1\) for \(n=1\). In particular the literal conjecture's count at \(n=3\) should be \(4\), not \(5\).

### Increasing-coordinate convention

If one uses inequalities \(x_{\pi(1)}\le\cdots\le x_{\pi(n)}\), the region for a permutation is Young's original region for its reversal. Equivalence is then equality of running suffix minima. The suffix minima record the position of \(1\), and record \(2\) exactly when \(j>i\), fixing \(j\) in that case. Consequently the entire class avoids exactly when \(j<i\) or \(j=n\). These cases give the count \(n!/2+(n-1)!=(n+2)(n-1)!/2\) for \(n\ge2\), and \(1\) for \(n=1\), which is precisely A038720 with its index shifted by one.

Young's informal prose in the April preprint p. 2 and journal p. 714 mentions increasing rank order, but the next displayed event uses decreasing inequalities. The increasing-coordinate variant therefore explains the conjectural numerical sequence without changing the literal cited definition or asserting a convention of Knuth's earlier talk.

The two earlier numerical sequences and Young's exact equivalence theorem are credited. Baril–Petrossian 2015 treats distinct equivalence relations and counts represented classes within avoiding families. The proof here concerns the universal quantifier over each full equivalence class. A separate mathematical/source reviewer verified both arguments and corrected the historical convention attribution. The scoped priority search identified no exact earlier resolution; complete access to Kitaev's 2011 book was unavailable.
