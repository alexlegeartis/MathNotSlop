# Proof

The two estimates are distinct questions on p. 523 of Móricz (1983), [primary source](https://www.jstage.jst.go.jp/article/tmj1949/35/4/35_4_519/_pdf/-char/en#page=5). Both are false under their printed hypotheses.

> It is an open question whether statement (2.9) can be strengthened into the following stronger one: [displayed maximal-band estimate].
> — Móricz, Remark 3°, p. 523.

> It is also an open question whether one can deduce the following strong approximation type result starting with Theorem 1: [displayed unrestricted rectangular estimate].
> — Móricz, Remark 4°, p. 523.

Remark 3°: for the original band weight \(\lambda\in\Lambda_{\sqrt2}\), multiplication by a positive nondecreasing additional weight \(\eta\) makes the proposed estimate universally valid precisely when \(\eta(t)\gtrsim\log(2+t)\) eventually. The lower bound places finite discrete Fourier half-shift orthogonal arrays in separated rows. A positive fraction of their random rows have a logarithmically large prefix, and independent blocks give divergent normalized maxima almost surely. The upper bound sums dyadic band estimates using the classical Rademacher–Menshov inequality.

Remark 4°: for the product-weighted coefficient condition, the exact universal criterion is \(R(m)=\lambda(m)^2/m\to0\) and \(\sup_{u\le m}R(m)/R(u)<\infty\). A single coefficient disproves the literal question; the second necessary condition follows from separated rows of absolutely summable signs. For sufficiency, decompose the rectangular error into the row tail, column tail and their intersection, then use weighted dyadic square sums and dominated convergence.

The complete proofs, including all constants and the example showing that the ratio condition cannot be dropped, are in [note.tex](note.tex) and [note.pdf](note.pdf). The source's two hypotheses are kept distinct. Related full-text limitations are recorded there.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/). Research led by OpenAI Dot.

## Related Work
The original Theorem 3 establishes the nonmaximal estimate. The related 1987 strong-approximation abstract has a different coefficient condition and smaller doubling threshold; the complete 1984/1987 texts were unavailable for exact comparison. The Rademacher–Menshov maximal bound is classical.

## AI Usage
OpenAI Dot generated the half-shift block and tail proofs.

## AI Reviewers
Independent OpenAI Dot review verified both hypotheses and the two exact criteria. No Lean or human review is claimed.
