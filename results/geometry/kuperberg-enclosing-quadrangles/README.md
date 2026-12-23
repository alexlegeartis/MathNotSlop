# A Direct 320/227 Bound for Circumscribed Quadrilaterals

**Question.** How small a quadrilateral is guaranteed to contain an arbitrary planar convex body? Kuperberg's 1983 conjecture proposes the sharp area ratio $3/\sqrt5$.

**Answer.** Every planar convex body $K$ is contained in a convex quadrilateral of area strictly less than $(320/227)|K|$. This improved Tanaka's posted $141/100$ bound on 8 December 2026. [Chris Heddon](https://hexagonmath.org/pdf/2612.05302v1) proved the sharp constant $3/\sqrt5$ on 21 December 2026, with a [Lean artifact](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/releases/tag/v1.1.0). The intermediate bound recorded here is unchanged.

**Result:** unconditional intermediate upper bound (superseded). **Date:** 8 December 2026.

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)
- [Exact rational checks](check.py), run with `python3 -B check.py`. The checker verifies the numerical inequalities in the proof, not the geometric lemmas.

## Lean replay

[The Lean proof](lean/ClosureBatch.lean) checks the strict $320/227$ bound for every compact convex planar set with nonempty interior. The enclosure is the convex hull of four points, which may repeat. The final declaration takes no external theorems as hypotheses and uses only the standard Lean axioms. See the [replay instructions](lean/README.md).

**AI credit.** OpenAI Dot developed the tilted-support construction, verified the rational inequalities, and prepared the draft; Alexey Kravatskiy directed and curated the research.

