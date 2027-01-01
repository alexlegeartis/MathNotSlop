# Quadratic lower bound for footrule Metropolis mixing (1995)

Note 694. First published 23 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

For every fixed $0<\theta<1$, the random-transposition Metropolis chain with unnormalized Spearman footrule, from identity, remains at total variation distance tending to one at every proposal time $t_n=o(n^2)$. In particular the $1/4$-mixing time is bounded below by a positive constant depending on $\theta$ times $n^2$. This refutes the proposed $n\log n$ sufficiency in Diaconis–Saloff-Coste (1995, Remark 3; journal version 1998). The actual ordered proposal clock counts holds and rejected moves; no upper bound, cutoff, changing-temperature or other-metric result is claimed.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib) · [BibTeX](CITATION.bib)
- [Diaconis–Saloff-Coste (1995), Remark 3 p.114](https://doi.org/10.1145/225058.225095) · [1998 journal Remark 3 p.22](https://doi.org/10.1006/jcss.1998.1576) · [Diaconis ICM 1998 §5.4](https://doi.org/10.4171/DMS/1-1/3)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d275ed73d196775909ed047b75b8713bc942b6f4/results/probability-and-statistics/diaconis-saloff-coste-footrule-metropolis/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/dc0474c0c5d5474086cb303dbaaf653d35a1be64/results/probability-and-statistics/diaconis-saloff-coste-footrule-metropolis/note.pdf)

The revised proof retains the fixed-prefix test, replaces simultaneous toggling by an adjacent-pair induction and first-exit analysis by an additive recurrence for the actual law. Grade A: all eleven modules independently replayed, no external theorem premises; fifteen Main axiom reports standard-only. The ordinary finite irreducible/aperiodic convergence theorem is explained on paper, not required for the lower bound. [Zhen Wang's subsequent 30 December 2026 preprint](https://doi.org/10.5281/zenodo.25795141) obtains the same fixed-parameter obstruction by a distinct cut-load drift and adjacent-label orientation argument, also implying subquadratic distance tending to one. The note's repository date is earlier, but no firstness or independent-discovery inference is claimed.
