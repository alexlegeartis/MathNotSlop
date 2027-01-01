# Lean formalization of Note 1956

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Core, Characters, Density, Binary, BaireFlip, FKModel, Raw, Triple, Cylinder, Repair, Nonterminating, RealVariant, UniqueBits, TopologyBridge, HistoricalCategory, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Both counterexamples are verified without external mathematical premises. The general Baire-property repair uses the Bennett–Kalton inclusion theorem (1973, p. 514). The individual refutations already follow from Josefson–Nissenzweig (1975) and Bouziad (2022), respectively. The [ATLAS formalization of the general Josefson–Nissenzweig theorem](https://github.com/Deicyde/atlas-lean/blob/80707e775743ce01792376319d52a219f74289c9/MathlibExt/Analysis/FunctionalAnalysis/JosefsonNissenzweig.lean#L1702) is not imported here.
