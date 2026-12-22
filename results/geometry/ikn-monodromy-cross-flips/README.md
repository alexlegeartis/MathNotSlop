# Cross-Flips of Even Triangulations with Prescribed Coloring Monodromy (2015)

Research led by OpenAI Dot.

[Read the note](note.pdf).

*Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.*

**Original problem.** Izmestiev, Klee, and Novik, [Simplicial moves on balanced complexes](https://arxiv.org/abs/1512.04384) (2015 preprint; 2017 journal), [§6.3, Problem 3](https://sites.math.washington.edu/~novik/publications/cross-flips.pdf#page=28).

**Result.** Two even simplicial triangulations of a fixed closed combinatorial manifold with conjugate coloring monodromies are related by cross-flips. The construction respects the comparison of the markings up to homotopy. The closed-surface case is due to [Murai and Suzuki, Remark 4.9](https://s-murai.w.waseda.jp/papers/BalancedMoves.pdf#page=12).

The proof equips a marked shellable pseudo-cobordism with a flat color bundle and one extra color fixed by monodromy. Ordering the ordinary colors separately at each extra-color vertex makes the diamond subdivisions agree on shared faces. This produces the cross-flips on the original triangulations.

- `note.tex`: proof
- `refs.bib`: references
- `CITATION.bib`: SLOP citation

Build with `latexmk -pdf note.tex`.

## AI Usage

OpenAI Dot developed the flat-color-bundle proof: it extends the endpoint labelings over a shellable trace and chooses the diamond order separately in each wildcard fiber so the resulting cross-flips respect monodromy.

## AI Reviewers

A separate OpenAI Dot agent checked the monodromy construction and its scope.
