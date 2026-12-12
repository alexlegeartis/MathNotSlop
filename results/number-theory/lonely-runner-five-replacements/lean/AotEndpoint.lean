import AotEquivalence

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace OSP.LonelyRunner


theorem aot_closed_reduced_replay : OSP.LonelyRunnerAOT.verifyReduced = true := by native_decide

theorem verified_five_replacements (V : Finset Nat) (hV : V.card = 15)
    (hrange : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 256)
    (hbase : 10 ≤ (V ∩ original.toFinset).card) :
    ∃ t : ℝ, ∀ v ∈ V, separated ((v : ℝ) * t) := by
  apply exact_result_of_reduced_replay _ V hV hrange hbase
  rw [← identical_native_checker]
  exact aot_closed_reduced_replay

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.verified_five_replacements
