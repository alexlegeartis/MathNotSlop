# The Jeśmanowicz Conjecture (1956)

**Alexey Kravatskiy** · 15 December 2026

Part of [Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** For every positive Pythagorean triple $(a,b,c)$ and every positive common multiplier $N$, the equation $(aN)^x+(bN)^y=(cN)^z$ has only the positive integer solution $(x,y,z)=(2,2,2)$.

The [1956 statement](https://doi.org/10.14708/wm.v1i2.2796) allows arbitrary common multipliers. This proof treats all of them. Our [earlier proof](../abc-square-implies-primitive-jesmanowicz/) treats only primitive triples without scaling.

## Proof

The [full proof](note.pdf) provides the analytic bounds, local calculations, and finite-search certificates. Its main steps are as follows.

1. **Reduction.** Normalize to a primitive triple and take $N>1$, since the case $N=1$ is covered by the earlier proof. The Le–Yang–Fu reduction ([Fujita–Le, Lemma 2.6](https://doi.org/10.1017/S0004972720001148)) puts any exceptional solution in the form $A^rN^{r-t}+B_2^s=C^t$ with $r>t>s$, $B=B_1B_2$ and $B_1^s=N^{t-s}$. The three terms are pairwise coprime. An elementary argument excludes $r\ge 2t-2$.
2. **Spectral bounds.** The [prime-order witness](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) of OpenAI restricts the possible exponents. The [absolute spectral height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex), applied with the test intervals in the paper, reduces the cases $t\ge7$ to contradictions or explicit finite ranges.
3. **Small exponents.** The remaining signatures have $t=4,5,6$. We exclude them by elementary inequalities, two more spectral estimates, and integral polynomials that give explicit Runge bounds. The bounded ranges are checked in exact arithmetic.

## Reproducing the checks

From the [source package](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/number-theory/jesmanowicz-conjecture/), run `node verify/run-all.js`. The 17 checks cover the exponent table, numerical bounds, and finite searches. See the [verification manifest](VERIFIERS.md) for the counts and pinned inputs. This is not a Lean formalization.

Feng, Cao and Wang [also claimed the full result in 2024](https://www.preprints.org/manuscript/202404.1559). The introduction of our paper identifies a step not justified in their proof and explains the different argument used here. We make no priority claim.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the reductions and certificates, implemented the checks, and drafted the proof.

## AI Reviewers

Separate OpenAI Dot reviewers (Astra 6.3, Max reasoning) checked the local height arguments and signature reductions and independently repeated the exact computations.
