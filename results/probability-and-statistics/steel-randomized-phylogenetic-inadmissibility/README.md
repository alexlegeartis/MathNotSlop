# Finite-sample inadmissibility of randomized maximum parsimony and maximum likelihood (2006)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot and OpenAI Codex (Astra 6.3, Max reasoning).

[Steel’s original questions, p. 1](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf) · [PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib)

**Both conjectures hold with full-support randomized topology ties.** On the three binary trees with four labelled leaves, changing only six ordered alignments improves correct reconstruction on two trees at every positive finite branch vector. It leaves success on the third unchanged. The result holds for maximum parsimony with $k\ge 2$ sites and profile maximum likelihood with $k\ge 4$ sites. The sites follow the four-state Jukes–Cantor model with common edge lengths.

Steel leaves ties unspecified. The baseline and rival give positive probability to every optimizing topology and zero to all others. Profile likelihood uses the supremum over positive finite lengths. The theorem includes uniform ties and allows order-dependent randomization. It makes no claim about deterministic ties.

The two-site uniform-tie MP result of [Nyam-Osor (2026)](https://github.com/gameruchral71-ctrl/parsimony-inadmissibility/blob/4a749eb7bcdcb440591a3dfda6cea5f2a714054d/paper/main.tex) implies the full-support, all-length MP conclusion by a simple extension. The MP argument here is an analytic alternative; the unconditional profile ML proof addresses the earlier conditional likelihood result.

## Lean replay

[Maximum parsimony](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L9-L10) · [Profile maximum likelihood](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L13-L14) · [Uniform ties](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L17-L20) · [Proof crosswalk, build and axiom reports](lean/README.md)

Lean 4 checks Theorem 1, including the global likelihood bound and the rival’s full support, using only Mathlib. The [previous proof](https://github.com/alexlegeartis/MathNotSlop/blob/2cf8ffd8a63b5feef668d474d8bbd4db3035df30/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/proof.md) used seven and eight leaves. The formalization covers the revised quartet proof.
