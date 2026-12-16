# Integral points for two distinct rational maps (Corvaja–Sookdeo–Tucker–Zannier, 2012)

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

[Original question, §7](https://arxiv.org/html/1201.1313v1#S7) · [Written proof](solution.md) · [LaTeX source](note.tex) · [PDF](note.pdf)

Corvaja, Sookdeo, Tucker and Zannier asked for Zariski non-density on the complement of the second pullback of the diagonal for two rational maps, assuming their second iterates have disjoint critical-value sets. They already observed that Vojta’s conjecture implies this. We make the implication effective using [OpenAI’s effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) and give a separate reduction using a smooth projective cyclic cover.

Under the same disjointness condition, the additional result computes a finite list of the sufficiently deep integral pairs after excluding coordinates with finite backward orbit for the opposite map. For any two wandering starting points over a fixed number field there is a uniform computable bound on the smaller index. An exceptional row can be infinite, even over the rationals. Arbitrary pairs of maps without the disjointness condition are not covered. This is a proof via reduction using the cited December 2026 theorem, not a Lean formalization.

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) proposed the reductions and the inverse-image argument, and drafted the proof.

**AI Reviewers.** A separate OpenAI Dot pass checked both reductions, the deep finite-list argument, and the infinite-row example.
