# Erdős’s smooth sums (1992): sharp endpoint order in a prescribed band

Part of [SLOP](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy. Assisted by OpenAI Dot (Astra 6.3, Max reasoning).

For pairwise coprime fixed bases \(A,B,C>1\) and a fixed ratio \(\lambda>1\), consider all distinct monomials \(A^i B^j C^k\) in a prescribed band \([t,\lambda t)\). For every sufficiently large scale, their subset sums fill a central interval, leaving margins of optimal order \(t\log t/\log\log t\). The normalized lower limit for the minimum symmetric margin is at least one. If the ratio is rational, representations can be recovered in polynomial time in the bit length of the scale.

This is a fixed-band refinement of the [prior central-interval theorem of Hou, Shakov, Kudeba, and Principia Harness](https://github.com/antoshashakov/Principia-Math-Solutions/blob/ea33fd0a7482f2d19d0cf2ae1745f1e4d22cb076/erdos123/Solution.lean#L28-L44), not a new solution to the already proved eventual problem allowing the band to vary with the target. It is also distinct from the universal five-smooth ratio theorem for all positive targets.

[Proof (PDF)](note.pdf) · [LaTeX source](note.tex) · [Algorithm](algorithm.md)
