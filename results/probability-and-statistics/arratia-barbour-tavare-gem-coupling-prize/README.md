# A Better Coupling of Age-Ordered Cycles and GEM (2006)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

**Refutation** · ★4

The [\$100 conjecture of Arratia, Barbour and Tavaré](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=4) concerns the cost of coupling permutation cycles in age order with GEM. Exchanging two equally likely events preserves both laws and reduces the common-uniform coupling’s expected $\ell_1$ cost by at least $(10^{-19}/32)\log n$ for all sufficiently large $n$. The optimal coefficient remains open for age order. This result does not settle the problem for ranked cycles.

The proof uses the expected decrease of a harmonic number twice. It counts the opportunities for the exchange in Section 4 and proves the authors’ Theorem 5.1 directly in Section 5.

The [full refutation](https://github.com/alexlegeartis/MathNotSlop/blob/786b0efc6f49338c81d5e2e3e7afb67d414400f7/results/probability-and-statistics/arratia-barbour-tavare-gem-coupling-prize/lean/ABT.lean#L31-L43) is verified in Lean 4.29.0 with Mathlib.

[PDF](note.pdf) · [Lean proof and build instructions](https://github.com/alexlegeartis/MathNotSlop/blob/786b0efc6f49338c81d5e2e3e7afb67d414400f7/results/probability-and-statistics/arratia-barbour-tavare-gem-coupling-prize/lean/README.md) · [Citation](CITATION.bib)

## AI Usage

OpenAI Dot developed the exchange and the original proof. OpenAI Codex (Astra 6.3 Max) developed the harmonic-number argument, the direct proof of Theorem 5.1 and the complete formalization.
