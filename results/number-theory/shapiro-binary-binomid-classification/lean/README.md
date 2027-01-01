# Lean formalization of Note 1798

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Base, Periodic, Recurrence, Repeated, Example, Roots, ZeroGap, Classification, Unity, Binet, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The explicit theorem premises are WardTheorem, the classical infinite-prime-divisor theorem for nondegenerate binary recurrences (Ward 1954; exact statement in Stewart 1982, pp.12,14), and LucasInput, Shapiro's Lemma 16 and Theorem 15 for never-zero normalized Lucas sequences. These are propositions passed as arguments, not added axioms. Root existence, Binet coefficients and their nondegeneracy, prime-support obstruction, repeated-root argument, finite product conditions and every candidate-specific application are proved. The input theorems themselves remain external in this development. The counterexamples, corrected Q=0 assertion and finite criteria need neither premise.

The existing [Google DeepMind DivisorProducts.lean](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.02243/Papers/arxiv_2302_02243/DivisorProducts.lean#L660-L665) proves the never-zero normalized Lucas implication in its model, and its [linear-recurrence module](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.02243/Papers/arxiv_2302_02243/LinearRecurrences.lean) repairs the divisible-subfamily proposition. These are not imported, replayed or counted as the exact binomid classification. He (2026) had earlier answered both divisibility implications negatively with a different example; our Lean verification of the different witness does not imply firstness.
