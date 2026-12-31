# Dense non-openness of constant-width projections in every codimension (2006)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2019

**Status: proved.** [Lidiya Bazylevych (2006), Question 2, p. 228](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf#page=4) asks about density of non-openness points of Euclidean constant-width projection. For every $n>m\ge2$ and $d>0$, non-openness points are dense even for orthogonal projection from compact convex bodies of width $d$ in $\mathbb R^n$ to bodies of the same width in a linear $m$-subspace. If the printed target literally allows all positive widths, non-openness follows immediately from width preservation. The substantive fixed-width statement is fully proved, with the original planar-target cases and diameter-edge mechanism credited. No claim is made about Question 1, all non-openness points, or general normed spaces.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/091c20fa2b84a4c8d4468b954843b3693c21cb5e/results/convex-geometry-and-geometric-probability/bazylevych-dense-nonopenness-constant-width-projection/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/convex-geometry-and-geometric-probability/bazylevych-dense-nonopenness-constant-width-projection/note.pdf)

First published 27 December 2026; revised 31 December 2026. Research led by OpenAI Dot. The revised proof uses a full second-order Taylor patch, signed homogeneous lift, finite closed-cover diameter path, midpoint shrinkage and quantitative support-point and Hausdorff estimates. The conclusions are unchanged.

## Formal verification

Grade B: the thirty-one independently replayed Lean modules verify `Baz.bazylevych_question2` for actual finite-dimensional real inner-product spaces, all dimensions and widths in the original range. They include the precise source difference-ball equivalence, actual orthogonal projection, fixed- and all-width target openness, localized jet construction, signed perspective lift and global estimates, homogeneous support criterion, finite pinching-set path, quantitative diameter-completion approximation and exterior-coordinate obstruction.

The exact three external established mathematical inputs are:

- `Baz.SmoothDensityPrior`: positive-curvature smooth approximation preserving width, from [Grinberg–Zhang (1999), Theorem 5.4, p. 96](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/S0024611599001653#page=20), with width normalization as described in the proof.
- `Baz.CompletionPrior`: every set of diameter $d>0$ in a finite-dimensional Euclidean space has a containing constant-width body of width $d$. See [Eggleston (1965)](https://doi.org/10.1007/BF02759749) and [He–Martini–Wu (2023), introduction and Section 4.9](https://doi.org/10.1007/s43037-023-00266-1). This supplies existence only, not the proved Hausdorff estimate.
- `Baz.ReuleauxPrior`: density of planar width-$d$ bodies with finite pinching sets, recalled in [Bazylevych (2006), p. 227](https://mathvisnyk.lnu.edu.ua/VLUsMath-66/VisnM-66-225.pdf#page=3), citing [Blaschke (1915)](https://doi.org/10.1007/BF01458221). The diameter-path conclusion is proved, not assumed.

Their mathematical application is verified; these three results themselves are not reproved in Lean, and no further theorem-shaped premise is assumed. Earlier related Lean ingredients include the Tau Ceti library's [support-function attainment](https://github.com/TauCetiProject/TauCeti/blob/6c82dc346a050aea55607fb0893b6f43e66bc70a/TauCeti/Analysis/Convex/SupportFunction.lean#L374) (4 December 2026) and [width–difference-body support identity](https://github.com/TauCetiProject/TauCeti/blob/b704d89c385cea4afe743ccdd4e5dfa6dd391fbb/TauCeti/Analysis/Convex/Width.lean#L153) (6 December 2026). They are formalized ingredients, not proofs of Question 2 and not imported assumptions in this packet. The related BodiesOfConstantWidth roadmap has proposed targets, not a finished completion theorem in the inspected review. No earlier formalization of this exact question was found by targeted searches.

An independent AI reviewer checked the source question, mathematical proof, three external mathematical inputs and all thirty-one modules by fresh replay. The fourteen Main axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Bodies Fiber Projection SupportEstimate Nearest Completion Plane Cover Chains Arc NonOpen Support JetRules JetSupport Patch Frame ArcFromJet ChartBound HomLift Perspective LiftBound Analytic Eigen Original Homogeneous SupportConvex SupportBody Bump Taylor Final Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
