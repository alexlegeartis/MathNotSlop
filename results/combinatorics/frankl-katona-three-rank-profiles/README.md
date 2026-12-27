# Three ranks are needed for 3-wise intersecting Sperner profiles

**Original question.** Peter Frankl and Gyula O. H. Katona, [*Polytopes Determined by Hypergraph Classes*, §8, p. 242](https://www.renyi.hu/~pfrankl/1985-2.pdf#page=10), 1985.

**Result.** An eleven-point 3-wise intersecting Sperner family has weighted profile value 6972, whereas every family supported on at most two ranks has value at most 6930. This refutes the dominating-profile conjecture, not the unweighted extremal theorem. The note gives the exact integer recursion for the two-rank bound (223 nodes).

- [Note](note.pdf)
- [LaTeX source](note.tex) · [Exact verifier](verify.py)
- [References](refs.bib)
- [Citation](CITATION.bib)

## AI Usage
OpenAI Dot selected the question, developed the exact weighted witness and wrote the integer verifier. An independent OpenAI review checked the arguments and replayed 223 nodes and 112 bound leaves. No human or Lean verification is asserted.

[Proof](proof.md)

Run `python3 verify.py` for the exact 223-node certificate.
