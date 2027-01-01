# Lean formalization of Note 1346

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Basic, FoldMeasure, Displacement, NearIdentity, Determine, GroupStep, Symmetry, ProjectionGap, HeartCentered, Translate, GeneralHeart, Wasserstein, TransportBound, Coordinate, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

## Earlier formalized ingredients

Tau Ceti [KantorovichRubinstein.lean L77](https://github.com/TauCetiProject/TauCeti/blob/1d59b4061908cbb166c9a43898289447c3095a10/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/KantorovichRubinstein.lean#L77), first native file commit 24 September 2026 17:16:12Z, SHA7af85cebb75485910b692aad61d06fed4c80c47d80a3078064c3900ec212a26c: ofReal_integral_sub_integral_le_wassersteinEDist_one, integrable real 1-Lipschitz f and arbitrary measures on a pseudo-extended-metric space. Applying to f and −f gives absolute weak duality; compact carriers in our Euclidean situation ensure test integrability. This is precisely the generic inequality, not separation from the symmetry group. Their stronger KR duality is not used. Later pin 5434c912132b5018c8595730abaa13164a69a990 L125 has the corresponding statement, native SHA27732435331c2a6877ef7066a67f5e05f7e362f1142d190a738199d6560fd3c5.

Tau Ceti [FiniteMeasure/Ext.lean L303](https://github.com/TauCetiProject/TauCeti/blob/e1672c4451d4d050a4debf483e9d539c83da3600/TauCeti/MeasureTheory/Measure/FiniteMeasure/Ext.lean#L303), native commit 27 November 2026 18:30:38Z, SHAa22da7c3177bb9d236d636b38af858d5bd7d2f8349328e4836b3888350076d3e: ext_of_forall_integral_eq_of_lipschitzWith for finite measures on a pseudoemetric Borel space, requiring equality only on real 1-Lipschitz functions bounded by one. Our all-test hypothesis implies this; proof also uses scaled distance indicators. Earlier inspected 50aa13356b916c089c08f51fd15c87c694416067 lacks that declaration, so the exact ingredient is present by November 27, not inferred from earlier creation of the file. Current pin 5434c912132b5018c8595730abaa13164a69a990 same exact declaration L303, native SHA79f9d3468248d742… . Neither Tau Ceti result is imported or independently replayed here; our local proof establishes both ingredients. No prior entire symmetry or heart theorem was identified. Exact source registry and native history receipts retained privately; no priority over these ingredients claimed.

