# Complete-Intersection Blocks and Stars in Hereditary Families

| | |
|---|---|
| Area | Extremal set theory and graph theory |
| Problem | [Borg's sharp hereditary $t$-intersection conjecture (2009)](https://doi.org/10.1112/jlms/jdn062) and [Holroyd–Talbot (2003), Conjecture 12](https://arxiv.org/abs/math/0307073). |
| Result | At the sharp minimum-facet threshold $(t+1)(r-t+1)$, every complete-intersection block family is bounded by the average $t$-star centered in its defining block. At $\mu\ge 2r$, the star bound also holds when each pair intersects inside a fixed core of at most six vertices. |
| Status | Unconditional for canonical blocks and Hilton–Milner-type families, including all intersecting trace patterns on up to six vertices; unrestricted conjectures open. |
| Author | Alexey Kravatskiy |

**Proof completed:** 14 December 2026.

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Block checks](check.py) · [Hilton–Milner checks](hm-check.py) · [Five-core certificate](verify_core5.py) · [Six-core certificates](certificates-six-core.json) · [Exact six-core replay](verify-six-core.py)

The checks verify the binomial transfer in 32,430 simplex cases and 402 hereditary cases. The five-core extension uses a nine-term coefficient identity, also verified by the symbolic replay. The six-core extension uses exact certificates uniform for every rank. No Lean verification is claimed.
