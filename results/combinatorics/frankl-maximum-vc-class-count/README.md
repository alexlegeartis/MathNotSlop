# The sharp logarithmic count of maximum VC classes

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

**Original question (1989).** Estimate the number of maximum classes of fixed VC dimension on a labeled ground set. This attribution to Peter Frankl is explicit in [Alon–Moran–Yehudayoff, Theorem 11 and the preceding paragraph](https://proceedings.mlr.press/v49/alon16.pdf#page=11). They obtained the order of magnitude of the logarithm and noted a remaining factor of d+1 between the leading bounds.

**Result.** For every fixed d≥2, the logarithm of the number of maximum classes is asymptotic to binomial(n,d) log n. The lower bound comes from independent one-coordinate lifts, each with a private omitted trace. The upper bound is the established cube-connectedness argument. The exact d=1 count was already known. The finite count and the sharp second-order term for d≥2 are not claimed.

[Note](note.pdf) · [TeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Citation](CITATION.bib)
