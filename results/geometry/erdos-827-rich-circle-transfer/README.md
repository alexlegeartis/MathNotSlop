# Rich Circles and Subsets with Distinct Circumradii

**Question.** Would a subquadratic bound on rich unit circles improve the guarantee for a subset whose triples have different circumradii?

**Answer.** Yes. The now-proved Erdős #104 implies that the size required to guarantee a \(k\)-point subset in Erdős #827 is \(o(k^5/\log k)\). The pertinent quantity is the number of equal-radius pairs of disjoint triples. The transfer also identifies a quadratic-richness obstruction to attaining the former upper-bound scale.

**Result.** Unconditional improved upper bound \(n_k=o(k^5/\log k)\), using the subsequent externally verified proof of Erdős #104 and the earlier SLOP transfer. The sharp order for #827 remains open. **Date:** 9 December 2026; updated 26 December 2026.

Alexey Kravatskiy. Research led by OpenAI Dot.

- [External #104 theorem and independent replay](https://erdosproblems.ai/wiki/library/discrete_geometry/thverg_2026_erdos_101_102_104_588_655_lean/erdos_104)
- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)
- [Exact finite checks](check.py), run with python3 check.py.
- [Lean verification and published theorem input](lean/README.md).
