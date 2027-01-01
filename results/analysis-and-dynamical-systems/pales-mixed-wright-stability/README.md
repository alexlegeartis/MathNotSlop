# A mixed-error Wright decomposition on arbitrary intervals (2001)

Quantitative refinement of [Páles's Problem 4 (2001, p.21)](https://icfei.uken.krakow.pl/08ICFEI/report.pdf#page=21), following the qualitative answer in [Note 600](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/pales-approximate-wright/note.pdf). A mixed-error Wright inequality implies a globally additive, convex, bounded and Lipschitz decomposition even on unbounded open intervals, with bounds $\|h\|_\infty\le2\delta$ and $\operatorname{Lip}(l)\le4\varepsilon$. The separate bounds are not claimed sharp. The rotation estimate refines Note 600's distance-error coefficient $8\varepsilon$ to $4\varepsilon$ without assuming measurability. No separate historical count.

Five exact Lean modules independently replayed (grade B): the normalized additive correction, general chord-rotation lemma, one-sided conversion and all quantitative conclusions are checked conditional only on the three explicit established literature inputs (Mrowiec 2003, Ng 1987, Páles 2003), not formalized themselves.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0f16f53a0b9e97dc33fd4249dadc1205aa63b929/results/analysis-and-dynamical-systems/pales-mixed-wright-stability/lean)

Research led by OpenAI Dot. First published 23 December 2026; revised 31 December 2026.
