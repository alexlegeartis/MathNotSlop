import Transport
import HilbertPositive

/-! Full alternative constructions for Note 1866, Borwein--Giladi Question 3
(2015), revised Question 2.13. No local convex decomposition even without
continuity is possible in either uniformly convex/smooth counterexample.
The Hilbert-positive companion has continuous convex summands. The five
explicit typed classical inputs are independent established theorems; no
assumption contains a construction or distance obstruction of this note. -/

#print axioms BG.makeGaps
#print axioms BG.gap_obstruction
#print axioms BG.dc_of_sphere_projection
#print axioms BG.hilbert_dc_repr
#print axioms BG.compact_example_real
#print axioms BG.outer_norm
#print axioms BG.outer_smooth
#print axioms BG.raw_isNorm
#print axioms BG.raw_local
#print axioms BG.raw_uc
#print axioms BG.raw_smooth
#print axioms BG.hilbert_uniform_smooth
#print axioms BG.raw_uniform_smooth
#print axioms BG.hilbert_no_dc
#print axioms BG.renorm_isNorm
#print axioms BG.normBundle_eq
#print axioms BG.actual_complete
#print axioms BG.actual_uc
#print axioms BG.actual_uniform_smooth
#print axioms BG.actual_infDist
#print axioms BG.actual_no_dc
#print axioms BG.smooth_example
#print axioms BG.hilbert_positive

#check BG.compact_example_real
#check BG.smooth_example
#check BG.hilbert_positive
