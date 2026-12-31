# Sharp double-exponential Nash and heat profiles (2014)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1444

[Original questions: Marco Biroli and Patrick Maheux, Section 5, p. 206 (iii)–(v)](https://www.impan.pl/shop/publication/transaction/download/product/87846#page=18), [p. 207 after (5.1)](https://www.impan.pl/shop/publication/transaction/download/product/87846#page=19), [journal DOI](https://doi.org/10.4064/cm137-2-4). The authors' [2010 preprint, Section 4.2](https://hal.science/hal-00465177v1), discusses the loss of exponent before the precise published questions.

**Status: proved.** Both sharp double-exponential heat orders at a common optimal Nash order are attained by explicit diagonal killing and Bernoulli refresh semigroups; all three sharpness existence questions (iii)–(v) hold throughout their stated ranges. For the separate conjecture after (5.1), the Davies–Simon diffusion's optimal entropy profile satisfies $H_0(t)\sim\exp(1/t-3)$ for $t\downarrow0$, stronger than the requested exponential-order lower bound. The complete attainable interval for double-exponential orders and nonultracontractivity examples are additional consequences of the same constructions, not another original question. No claim concerns the broad Section 5 (i)–(ii).

[Paper (PDF)](note.pdf) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/biroli-maheux-sharp-nash-heat-profiles/note.pdf)

First published 25 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Formal verification

Grade B for the complete four original questions and the stated companions. Twenty-six independently replayed Lean modules check actual $L^2$ form models and optimal profiles, diagonal and product norm computations and Nash estimates, exact leading heat and entropy asymptotics, the full double-exponential interval and the failure of ultracontractivity in the stated slow-rate regimes. The representation uses measurable real function representatives, actual integrals and the finite form-energy limit, not a surrogate norm. The explicit established external inputs are:

- general diagonal, independent-coordinate refresh and direct-sum semigroup and form constructions, countable product measure and conditional approximation ([Fukushima–Oshima–Takeda 2011, Thms 1.3.1 and 1.4.1, Lemma 1.3.4](https://doi.org/10.1515/9783110218091), [O’Donnell 2014/2021, Defs. 8.26–8.27 and Prop. 8.28](https://arxiv.org/abs/2105.10386v1));
- ordinary entropy tensorization and Jensen ([Eskenazis–Shenfeld 2024, §7 Eq. (107)](https://arxiv.org/abs/2303.00784v2), [Biroli–Maheux 2014, Lemma 2.1](https://doi.org/10.4064/cm137-2-4));
- the classical smooth compact ground-state transformation and weighted-domain entropy upper estimate ([Biroli–Maheux, Thm. 4.1 and Eq. (4.5)](https://www.impan.pl/shop/publication/transaction/download/product/87846#page=15), [Bakry–Concordet–Ledoux 1997, Prop. 3.1](https://doi.org/10.1051/ps:1997115));
- the known one-way comparison estimates used for interval necessity ([Coulhon 1996, Props. II.1–II.2](https://doi.org/10.1006/jfan.1996.0140), [Biroli–Maheux (1.6), (1.11)](https://doi.org/10.4064/cm137-2-4)).

No new profile relation is an input. In particular the discrete tangent bound for the product series, moving-test translation and potential lower estimate, and all optimized profile conclusions are checked internally. The precise statements make those external inputs explicit; no assumption-free formalization is claimed. No earlier full Lean proof of these exact questions was identified in the bounded targeted searches. The prior comparison theory, infinite-torus heat estimates, entropy tensorization and potential upper bound are credited in the paper.

Separate AI reviewers checked the source and proofs, verified the external input scope, and independently replayed all 26 exact modules with standard Lean axioms only reported. No human expert review is claimed.

## Reproduction

Use Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Keep output files separate from the sources:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
while IFS= read -r m; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done < ORDER.txt
```

See [Lean README](https://github.com/alexlegeartis/MathNotSlop/tree/5c9e8afa2de5dd371f3d0b4be5ba3f081eb971d5/results/analysis-and-dynamical-systems/biroli-maheux-sharp-nash-heat-profiles/lean) for the build order.
