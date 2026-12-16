# Empty heptagon or empty seven-vertex pseudo-triangle (2010)

An explicit set of **30 points** in general position has no empty convex heptagon and no seven-vertex pseudo-triangle, even if the latter is not required to be empty. In the notation of [Bhattacharya and Das, §5.4 Remark 2](https://arxiv.org/pdf/1011.0517v1#page=13), this gives \(E(7,7)\ge 31\). The exact value remains open. The result is distinct from the threshold \(F(7,7)\) where convex heptagons need not be empty.

- [Proof and rational coordinates (PDF)](note.pdf) · [LaTeX](note.tex)
- [Exact verifier for both statements](verify.py) · [Independent convex hull check](verify_independent.cpp) · [Verification output](check.txt)

Part of [SLOP](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max); a separate OpenAI Dot check used convex hulls to reproduce the heptagon count. Not formalized in Lean.
