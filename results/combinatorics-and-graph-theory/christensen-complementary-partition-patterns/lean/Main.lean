import SourceCount
import Example

namespace Christensen

/-- In particular, the first counterexample at k=4 has the avoidance
    counts 35 and 34 in the literal set-of-blocks model. -/
theorem source_example_four :
    sourceAvoidCount 5 (pSource 3) (qSource 3 (by decide)) = 35 ∧
    sourceAvoidCount 5 (pSource 3) (rSource 3 (by decide)) = 34 := by
  simp only [pSource,qSource,rSource,source_count]
  exact example_four

end Christensen

#print axioms Christensen.part_ext
#print axioms Christensen.fromLabel_same
#print axioms Christensen.one_deletion
#print axioms Christensen.contains_delete
#print axioms Christensen.classify_delete
#print axioms Christensen.two_sorted_inj
#print axioms Christensen.one_contains_iff
#print axioms Christensen.two_contains_iff
#print axioms Christensen.host_inj
#print axioms Christensen.host_complete
#print axioms Christensen.hosts_count
#print axioms Christensen.top_joint_count
#print axioms Christensen.top_avoid_count
#print axioms Christensen.counts
#print axioms Christensen.counts_strict
#print axioms Christensen.contains_reverse_iff
#print axioms Christensen.simultaneous_wilf
#print axioms Christensen.conjecture_hypotheses
#print axioms Christensen.counterexample
#print axioms Christensen.partitionEquiv
#print axioms Christensen.source_contains_iff
#print axioms Christensen.sourceComplement_relation
#print axioms Christensen.word_partition
#print axioms Christensen.paper_word_indices
#print axioms Christensen.source_count
#print axioms Christensen.source_family
#print axioms Christensen.refute_conjecture_one
#print axioms Christensen.prove_conjecture_two
#print axioms Christensen.bell_five
#print axioms Christensen.source_example_four
