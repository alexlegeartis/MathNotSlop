# Sharp Stieltjes bounds with opposite endpoint slopes (2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1004

[Original question: Kikianty–Dragomir–Cerone, Problem 2, p. 551 (2009)](https://files.ele-math.com/articles/jmi-03-53.pdf#page=9), [DOI](https://doi.org/10.7153/jmi-03-53); also [Kikianty, Open Problem 5.3.5, p. 94 (2010)](https://vuir.vu.edu.au/15793/1/EderKikiantyThesis.pdf#page=112).

**Status: proved.** Both bounds remain sharp under the opposite endpoint slopes, even with smooth integrands and smooth integrators. For each fixed nondecreasing integrator, we find the exact closure of the discrepancy range and the infimum of the upper-bound surplus by one-variable extremization. The lower bound is sharp precisely for a point-mass Stieltjes measure, and the upper bound precisely when either endpoint carries no mass. The variance and endpoint-mass corrections are optimal. Open Problem 1 concerning norm-power coefficients is distinct.

[Paper (PDF)](note.pdf) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/kdc-opposite-slopes-stieltjes/note.pdf)

First published 23 December 2026; revised 31 December 2026.

Research led by OpenAI Dot.

## Formal verification

Grade A for the full result: twenty-one exact independently replayed Lean modules verify the literal Riemann–Stieltjes integral representation for continuous integrands and arbitrary nondecreasing integrators, including endpoint jumps; both limiting envelopes for differentiable, twice differentiable and $C^\infty$ functions; sharpness for a fixed measure; optimal variance and endpoint-mass corrections; and nonzero sharpness examples with smooth integrators. The proof uses the actual normalized nonatomic curvature measure and calibrated real-analytic approximants rather than assuming these as inputs. No outside theorem premises or custom axioms are required. The source's second-derivative expression is checked for analytic witnesses, which is sufficient for its twice-differentiable sharpness problem, without incorrectly assuming every twice-differentiable function is $C^2$.

The original discrepancy and inequality antecedents are credited to Dragomir–Fedotov (1998) and the original paper; Gryszka (2025) provides related absolute bounds. An earlier separate Lean proof of general Riemann–Stieltjes integration by parts is available at [commit 6219df75, HasStieltjesIntegral.by_parts, line 78](https://github.com/Garald1/mathlib-at-ICERM26/blob/6219df7547e0afcb8e38d479357302c8c155a23c/Mathlib/Analysis/BoxIntegral/Stieltjes/IntegrationByParts.lean#L78) (23 November 2026 [PR #7](https://github.com/leanprover-community/mathlib-at-ICERM26/pull/7), open in inspected version). It verifies the general identity, not this exact sharpness question; its code is not imported or replayed here. The present formalization uses actual Mathlib's Stieltjes measures and proves the bridge to tagged sums and the needed identities. Targeted searches did not locate an earlier exact Lean proof of the complete question.

Separate AI reviewers checked the source question, the mathematical proof and formalization. Independent replay checked all 21 unchanged modules, with all Main axiom reports restricted to the usual standard Lean axioms. No human expert review is claimed.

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

See [Lean README](https://github.com/alexlegeartis/MathNotSlop/tree/a5a41e9e84995e867ce5c8d432743648f2350674/results/analysis/kdc-opposite-slopes-stieltjes/lean) for the build order.
