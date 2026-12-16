# Waldschmidt's Sharp Abelian Density Conjecture (1998)

Written by Alexey Kravatskiy.

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

- [Proof in Markdown](solution.md)
- [LaTeX source](note.tex)

A subgroup of rank $\ell>0$ on a $K$-simple abelian variety of dimension $g$ over a fixed real number field $K$ covers the real identity component with Néron–Tate radius $H^{-\ell/(2g)+o(1)}$. We also show that, for any abelian variety over $K$ and any subgroup of its $K$-points, the real closure consists exactly of the components met in its Zariski closure.

The sharp covering question is in [Waldschmidt's 1998 course-note revision, Ch. V, Conjecture 1.1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/TPR.pdf#page=73) and in [his 1999 journal publication, Conjecture 1.1, p. 29](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BD04C48C612D4403464B09B1B259269B/S002776300000698Xa.pdf/density-measure-of-rational-points-on-abelian-varieties.pdf#page=3). The qualitative subgroup question is [Prasad 2002/2004, Conjecture 1](https://www.math.iitb.ac.in/~dprasad/mazur.pdf#page=1), after [Mazur 1992](https://doi.org/10.1080/10586458.1992.10504244).

The proof uses the December 2026 Period Orbit Bound as a preprint input. The rate also uses the integer Curve Period Subspace Theorem, which has an [independent Lean replay](https://math.mit.edu/~drew/leopoldt/#curveperiodsubspace). The two deductions in this note are not formalized in Lean.

[PDF](note.pdf)
