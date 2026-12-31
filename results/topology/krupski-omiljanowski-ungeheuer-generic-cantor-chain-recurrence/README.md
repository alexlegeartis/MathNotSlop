# Generic Cantor Chain-Recurrent Sets on Cones over Zero-Dimensional Compacta (2013)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2455

**Status: proved.** Question 10.3 of Paweł Krupski, Krzysztof Omiljanowski and Konrad Ungeheuer ([2013 preprint, p. 22](https://arxiv.org/pdf/1312.7324v1#page=22); [2016 journal article](https://doi.org/10.1016/j.topol.2016.01.015)) asks whether the chain-recurrent set of a generic continuous self-map of the harmonic fan or Cantor fan is homeomorphic to the Cantor set. Both cases hold, indeed for every cone over a nonempty compact zero-dimensional metrizable base. The additional step is generic perfectness on any nonempty compact metric space admitting arbitrarily small retractions onto perfect compact ANRs. The known zero-dimensionality results yield generic Cantor chain-recurrent sets in the perfect finite-polyhedron case. No periodic point density or Question 10.2 claim is made.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/91deaa6029e9cbabd64503edf9102115a75aa02f/results/topology/krupski-omiljanowski-ungeheuer-generic-cantor-chain-recurrence/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/topology/krupski-omiljanowski-ungeheuer-generic-cantor-chain-recurrence/note.pdf)

First published 30 December 2026; revised 31 December 2026. Research led by OpenAI Dot. The revised local construction uses the original source's close-extension lemma rather than Banach-space interpolation and adds explicit cone models. The conclusions are unchanged.

## Formal verification

The thirteen Lean modules verify the theorem in the stated scope, including the dense $G_\delta$ assertions, the strict ambient trapping-cycle transfer, the finite clopen retractions, actual compact metric models of cones and both original fans. Grade B: five established theorem arguments are explicit (not established by the note's Lean code):

- `KOU.ANRExtensionPrior`: [KOU Lemma 6.4, p. 13](https://arxiv.org/pdf/1312.7324v1#page=13), close extension on a compact ANR. This is the only external theorem needed for generic perfectness.
- `KOU.PolyANRPrior`: [Guilbault, Theorem 3.12.1 and Example 3.12.2, pp. 118–119](https://bpb-us-w2.wpmucdn.com/sites.uwm.edu/dist/0/158/files/2021/12/Guilbault-End-shapes-and-boundaries.pdf#page=126), finite polyhedra are ANRs.
- `KOU.PolyZeroPrior`: [KOU Theorem 3.3, p. 8](https://arxiv.org/pdf/1312.7324v1#page=8), finite polyhedra are in class 0-CR.
- `KOU.RetractZeroPrior`: [KOU Theorem 2.5, p. 4](https://arxiv.org/pdf/1312.7324v1#page=4), arbitrarily small retractions transfer class 0-CR. The definition of zero-dimensionality is the equivalent clopen-basis condition for compact metrizable spaces (see [Robinson, Chapter 1](https://doi.org/10.1017/CBO9780511933912.003)).
- `KOU.CantorPrior`: [Kechris, Theorem 7.4, p. 36](https://doi.org/10.1007/978-1-4612-4190-4_7), the classical Cantor characterization.

The chain-recurrence facts themselves are proved internally, including the closedness also verified in [Google DeepMind's formal-papers collection](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Topological/ChainRecurrence.lean#L392). This is not a prior formalization of Question 10.3. An independent AI reviewer checked the source question, the five classical inputs, exact scope and proof, and freshly replayed all thirteen modules. All 43 axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Core Cycles BasicCR Extension Transfer Polyhedra ClopenApprox Cone StarPoly ConeModel Bases Final Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
