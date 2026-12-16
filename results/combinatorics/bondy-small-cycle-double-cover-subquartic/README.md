# Bondy’s Small Cycle Double Cover Conjecture (1990) for Graphs of Maximum Degree Four

Every finite simple bridgeless graph on $n\ge 1$ vertices with maximum degree at most four has a cycle double cover with at most $n-1$ cycles. Cycles are simple and are counted individually; a cycle may occur twice. This settles the full maximum-degree-four case of [Bondy’s 1990 conjecture](https://doi.org/10.1007/978-94-009-0517-7_4), including graphs with both cubic and quartic vertices. The unrestricted conjecture is not addressed.

- [Manuscript (PDF)](note.pdf) and [LaTeX source](note.tex)
- [Statement and proof](solution.md)
- [Exact local verifier](verify.js)

Run `node verify.js`. No packages are required. The verifier checks 1,555 exact patterns and five explicit base covers; it does not enumerate graphs by order. The proof uses [the ordinary cycle double cover theorem](https://arxiv.org/abs/2607.16356v2) only after reducing to a triangle-free graph, where counting the lengths of the cycles gives the required bound.

Posted by Alexey Kravatskiy. Part of [SLOP](https://mathnotslop.github.io/).

**AI usage.** OpenAI Dot with GPT-6.3 Astra (Max) developed the proof and exact verifier. OpenAI Dot separately replayed all finite checks. The proof is not formalized in Lean.

Assisted by OpenAI Dot.
