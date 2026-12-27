# Unlocking the Open Nine-Square Chain (2010)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

**Status:** Counterexample to the claimed lockedness of Figure 24(a), exact open configuration in the touching-and-sliding model.

The nine-square chain from [Connelly et al. (2010), §7, p. 460](https://pi.math.cornell.edu/~connelly/pdf/10.1007_s00454-010-9262-3.pdf#page=22) unfolds to a straight core by eleven single-hinge rotations through 45 degrees. The exact all-angle certificate checks both square separation and core simplicity. This is the open companion to [the separate closed Figure 24(b) result](../unlocking-closed-six-square-chain/).

- [Proof](proof.md)
- [Article source](note.tex)
- [Exact checker](verify.py) (run `python3 verify.py`, without `-O`)
- [References](refs.bib)
- [Project citation](CITATION.bib)

The [exact verifier](verify.py) evaluates the 8,640 signs as pairs of rational numbers for Q(√2).
