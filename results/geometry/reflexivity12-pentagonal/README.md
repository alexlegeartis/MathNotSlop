# Reflexivity of twelve points with at least five hull vertices (2009; TOPP 66)

**Later result (16 December 2026).** A separate [four-vertex-hull example](../reflexivity12-counterexample/) shows that the unrestricted worst-case value is four. The at-least-five-hull-vertices result below is unaffected.

**16 December 2026.** Every 12-point set in general position in the plane with at least five hull vertices has a simple polygonalization with at most three reflex vertices. An explicit integer example with a pentagonal hull requires three. The unrestricted twelve-point question also includes triangular and quadrangular hulls, which are not resolved here.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex)
- [Singleton ears: verifier](reflexivity12-singletons-proof.js) · [Two-point ears: verifier](reflexivity12-two-point-ear-proof.js) · [Marked atlas](reflexivity12-n9-marks.json)

Replay with Node.js from this directory:
```sh
sha256sum -c SHA256SUMS
node reflexivity12-two-point-ear-proof.js --rebuild-atlas
node reflexivity12-singletons-proof.js --both
```

The first verifier closes 297 marked nine-point cores. The second checks 196 leftover ten-point cores and the sharp integer example; its 1,002 unpruned leaves and 1,487,215 certified subtrees are counted separately.

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max). **AI reviewers:** a separate GPT-6.3 Astra (Max) run rederived the two-point-ear coverage and regenerated the atlas; OpenAI Dot reran both full certificates and checked the sharpness example.

The singleton replay can be split into `--two-single` and `--one-three`; the optional `--no-prune` disables the conservative subtree certificate. Neither replay enumerates all twelve-point order types.
