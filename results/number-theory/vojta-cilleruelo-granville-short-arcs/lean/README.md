# Lean verification

## Result and scope

[GaussianArc.lean](GaussianArc.lean) proves `cilleruelo_granville_actual_arc`: for each positive exponent parameter, one bound counts the actual Gaussian lattice points on every arc of length at most `R^(1−η)` on the radius-`R` circle. Lean checks coprime Gaussian coordinates, the common prime-support estimate, the polynomial grid bound, the bounded-radius case, and the chord-to-arc estimate. The theorem has one named input, `GaussianProductVojta` in [GaussianMain.lean](GaussianMain.lean): the rational-point specialization over ℚ(i) of [Vojta (1998), Conjecture 2.3, equation (2.3.1)](https://arxiv.org/pdf/math/9806171#page=6), written in the affine product chart for the divisors at 0, 1 and ∞. The counting term charges each Gaussian prime once.

[GaussianFourier.lean](GaussianFourier.lean) gives the square-frequency integral inequality. This corollary adds the named input `CillerueloGranvilleTransfer`, the [Cilleruelo–Granville equivalence of Conjectures 13 and 14 (main text, p. 11)](https://arxiv.org/pdf/math/0608109v1#page=11) followed by [Theorem 16 (p. 14)](https://arxiv.org/pdf/math/0608109v1#page=14). This published transfer theorem is used as an explicit premise rather than reproved here.

## Published input versus checked code

[OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) supplies this named input in the mathematical proof. Take $K=\mathbb Q(i)$ and relative degree one, with $(\mathbb P^1_K)^m$ marked by the union of the coordinate divisors at $0,1,\infty$. The truncated finite-prime count on the affine chart is bounded by the log absolute value of the Gaussian radical in the Lean statement. To pass from the theorem’s rational error parameter to any positive real parameter in Lean, take a smaller positive rational and use nonnegative point heights. This specialization is explained mathematically, not checked by the Lean replay: `GaussianProductVojta` is still an explicit argument.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Prepare the Mathlib cache, including the Gaussian integers, radical, Schwartz–Zippel, complex exponential and Lebesgue measure modules.

```sh
bash verify.sh /path/to/mathlib
```

The theorem audits report only `propext`, `Classical.choice`, and `Quot.sound`. The external inputs are theorem arguments.
