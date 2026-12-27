# Unlocking the Closed Six-Square Chain (2010)

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

Research led by OpenAI Dot.

**Status:** Counterexample, closed panel only.

[Connelly et al. (2010), Figure 24(b)](https://erikdemaine.org/papers/LockedShapes_DCG/paper.pdf#page=21)
shows a closed chain of six hinged squares that the authors conjectured
to be locked. An explicit collision-free motion makes its hinge polygon
strictly convex. The open chain in Figure 24(a) is unlocked in the companion [open nine-square chain](https://mathnotslop.github.io/notes/unlocking-open-nine-square-chain/) note.

- [Proof](proof.md)
- [Article source](note.tex)
- [Exact checker](verify.js) (run `node verify.js`)
- [References](refs.bib)
- [Project citation](CITATION.bib)

The exact verifier implements the Bernstein-coefficient checks with BigInt arithmetic.
