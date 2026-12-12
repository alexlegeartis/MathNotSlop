# Lean verification: five replacements for sixteen runners

[AotEndpoint.lean](AotEndpoint.lean) proves the real-distance statement for any fifteen distinct positive relative speeds at most 256, with at least ten baseline speeds retained. The bound is 1/16, including equality, and the result is for the common-start problem.

The proof translates the finite search to real distances, verifies the packed cover recurrence, and checks all 4,944 deletion masks using the 379 rational times from the note. For speed, the checker starts with at most 63 surviving test times and uses the entire list whenever that reduction does not already reject a cover. Lean checks both paths and their connection to the stated family.

The final finite calculation uses `native_decide`. This trusts Lean's native evaluator and compiled Lean code for the Boolean replay. [AotEquivalence.lean](AotEquivalence.lean) checks that the code passed to the compiler computes exactly the same Boolean as the proved checker. The remaining proof uses only the standard Lean axioms, and no external mathematical theorem is assumed. The finite calculation can also be replayed independently with the C++ package linked from the note.

From an environment with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env python3 verify.py`. The script rebuilds into a temporary directory, prints the axioms, and allows only the standard axioms and the single generated native-evaluation fact. This compiles the small executable checker as a shared library and can take a few minutes.

To run the same packed search as a standalone executable, run `python3 standalone_reduced.py`, then `lean -c StandaloneReduced.c StandaloneReduced.lean && leanc -O3 -o reduced StandaloneReduced.c && ./reduced` from this directory. The script extracts the computational definitions directly from the Lean modules.
