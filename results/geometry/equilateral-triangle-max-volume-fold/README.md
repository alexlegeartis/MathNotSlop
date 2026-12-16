# The Maximum Volume Folded from an Equilateral Triangle (2007)

**Status:** Exact solution for a fixed equilateral triangle and comparison with the square. This case is used in [the full regular-polygon theorem](../akiyama-nakamura-volume-conjecture/).

The maximizing Alexandrov gluing of a unit-area equilateral triangle is unique up to symmetry and has volume \(0.05574488<V<0.05574490\). The folding parameter is specified by a sextic polynomial and a rational isolating interval. The square has a larger maximum.

- [Note (PDF)](note.pdf)
- [Proof](solution.md)
- [Original triangle classification](https://doi.org/10.1007/978-3-540-30540-8_4)
- [2007 regular-polygon conjecture, section 3.3](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf#page=20)
- [Fixed-square proof](../unit-square-max-volume-fold/)

Run both verification scripts with Python 3 and SymPy. The first checks the seven triangulations and all parameter cells; the second checks the sharper bounds and the polynomial for the unique maximum.

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and code. **AI reviewers:** Independent OpenAI Dot reviews checked the gluing families, developments and derivative certificate and replayed both scripts.
