# The Jeśmanowicz Conjecture (1956)

**Alexey Kravatskiy** · 15 December 2026

Part of [Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** For every positive Pythagorean triple $(a,b,c)$ and every positive common multiplier $N$, the equation $(aN)^x+(bN)^y=(cN)^z$ has only the positive integer solution $(x,y,z)=(2,2,2)$.

The [1956 statement](https://doi.org/10.14708/wm.v1i2.2796) allows arbitrary common multipliers. This proof treats all of them. Our [earlier proof](../abc-square-implies-primitive-jesmanowicz/) treats only primitive triples without scaling.

**Status:** Proof via reduction to proved results, with exact finite checks. Not formalized in Lean.

[Proof outline](solution.md) · [Full proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Verification manifest](VERIFIERS.md)

Compile `note.tex` twice with pdfLaTeX, keeping `sections/` beside it. Run `node verify/run-all.js` from this directory to reproduce all 17 exact checks.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the reductions and certificates, implemented the checks, and drafted the proof.

## AI Reviewers

Separate OpenAI Dot reviewers (Astra 6.3, Max reasoning) checked the local height arguments and signature reductions and independently repeated the exact computations.

The precise per-case data, including the Runge integer coefficient lists and triangular recurrences, are indexed in [VERIFIERS.md](VERIFIERS.md). The earlier primitive argument's [pinned companion verifier](https://github.com/alexlegeartis/MathNotSlop/blob/c18789e0823c2aecd9818e4a75ceeb79e375c78b/results/number-theory/abc-square-implies-primitive-jesmanowicz/verify.js) is preserved as the multiplier-one input.