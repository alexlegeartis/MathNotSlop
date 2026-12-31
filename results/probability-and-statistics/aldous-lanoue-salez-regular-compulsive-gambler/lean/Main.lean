import AllSizes

open Filter Topology
namespace ALS

/-- Full alternative theorem. With precisely the standard-token and
independent-clock model input, the original all-admissible-orders extremum
has the displayed strict normalized lower bound. -/
theorem full_result (S : SourceCG) :
    ENNReal.ofReal ((88606906433:ℝ)/41489280000) ≤
      liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStarAll S r)) atTop ∧
    ¬ Tendsto (fun r:ℕ=>(r:ℝ)*aStarAll S r) atTop (𝓝 2) := by
  refine ⟨?_,conjecture_false_all_sizes S⟩
  rw [← constant_exact]
  exact all_sizes_liminf S

/-- In particular, the exact earlier note's stated quantitative bound
is recovered, not merely the qualitative counterexample. -/
theorem original_result (S : SourceCG) :
    ENNReal.ofReal ((4468600519800:ℝ)/(2*(2:ℝ)^20*1000000)) ≤
      liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStarAll S r)) atTop ∧
    ¬ Tendsto (fun r:ℕ=>(r:ℝ)*aStarAll S r) atTop (𝓝 2) := by
  exact ⟨(ENNReal.ofReal_le_ofReal improves_old.le).trans (all_sizes_liminf S),
    conjecture_false_all_sizes S⟩

/-- The same result under the cofinal graph-sequence reading. -/
theorem cofinal_result (S : SourceCG) :
    ENNReal.ofReal ((88606906433:ℝ)/41489280000) ≤
      liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStar S r)) atTop ∧
    ¬ Tendsto (fun r:ℕ=>(r:ℝ)*aStar S r) atTop (𝓝 2) := by
  refine ⟨?_,conjecture_false S⟩
  rw [← constant_exact]
  exact liminf_bound S

#print axioms full_result
#print axioms original_result
#print axioms cofinal_result
#print axioms local_mean_lower
#print axioms block_sum_lower
#print axioms avg_wordLower
#print axioms sampling_limit
#print axioms constant_exact
#print axioms Circulant.graph_order
#print axioms TokenBridge.initial_run
#print axioms TokenBridge.repeat_ignored
#print axioms autonomy
#print axioms completion_block

end ALS
