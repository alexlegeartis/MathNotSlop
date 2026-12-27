# No quadratic five-cycles for rational quadratic polynomials (2015)

For every rational $c$, the map $z^2+c$ has no point of exact period five over any quadratic field. Its fifth dynatomic polynomial has no irreducible quadratic factor over the rationals. This proves [Wang–Zhang’s Conjecture 1.4](https://arxiv.org/pdf/1504.00985v2#page=3) and removes the hypothesis in [Krumm’s Theorem 4.15](https://arxiv.org/pdf/1508.03830#page=20). The proof does not classify points when $c$ itself is quadratic.

- [Article (PDF)](note.pdf)
- [LaTeX source](note.tex)
- [Proof in Markdown](solution.md)
- [Verification instructions](replay.md)

**Companion result.** [Krumm’s full affine trace-pair question (PDF)](trace-pair.pdf): the rational points are exactly `(1, 8, −2)` and `(−2, −1, −4/3)`. The sieve no longer assumes that the traces lift to periodic points. See the [replay instructions](trace-pair-replay.md).

Posted by Alexey Kravatskiy for [SLOP](https://github.com/alexlegeartis/MathNotSlop).

Assisted by OpenAI Dot.

The accompanying Python and JavaScript verifiers reproduce the rational-coefficient congruences and finite-field calculations with the tails bounded by the stated valuation estimate.

See [trace-pair exact reproduction](trace-pair-replay.md) and [verification instructions](replay.md).
