# Lean formalization of Note 341

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Residues, Progressions, Moments, MassData, RootPatterns, ClassMean, AllPrimes, Radical, Valuations, RootMembership, RelationClassification, BinarySpace, RelationCount, Pairing, Annihilator, Conductor, GaloisData, LiftCoset, RadicalProduct, LiftSign, CycloSetup, ExactVectorSet, LiftExplicit, FrobeniusPrior, PatternDensity, TailFormula, PrimeIndex, ExplicitMean, GeometricBound, FinalMean, Examples, RealCutoff, Main.

See Main.lean for the statements and the Verification section of the note for their scope.
 
The [August 2026 Lean proof in the plby repository](https://github.com/plby/lean-proofs/blob/0933f2eaf38927ab07ca56524df85645df6c653e/src/latest/ErdosProblems/Erdos980.lean) treats Elliott's restricted theorem. The Left to Solve formalization of that theorem is credited to LordMike with Uyar and mattdorman. Uyar treats the fixed-pattern density step (merged [PR 45676](https://github.com/lefttosolve2/open-math-agents/pull/45676), November 2026); the tail step is [PR 33126](https://github.com/lefttosolve2/open-math-agents/pull/33126). These prior formalizations concern Elliott's restricted prime sum, not the all-eligible theorem in this note. We do not import or claim to have replayed them.
