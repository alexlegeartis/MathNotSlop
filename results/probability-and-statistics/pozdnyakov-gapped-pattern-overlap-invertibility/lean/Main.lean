import MatrixResult
import Motif
import ClassEquiv
import Explicit
import Case
import CaseModel
import Longest
import Waiting
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- Pozdnyakov (2008), Remark 4.1: original Assumption 1 and ordinary W.
Every finite alphabet with strictly positive letter masses summing to one,
nonempty boxes and all finite nonnegative gap intervals are covered. -/
theorem remark_4_1 (m:Model A) (π:A→ℝ) (hp:∀ a,0<π a) (hone:∑ a,π a=1)
    (hsub:∀ a,¬At m.S m.P a) :
    (reducedMatrix (m:=m) (r:=false) π 1).det≠0 ∧
      ∃! y:Scenario m false→ℝ, ∀ i, ∑ j,overlapMatrix π 1 i j*y j=1 :=
  ⟨reduced_det_ne_zero hp hone (Or.inr hsub) zero_lt_one le_rfl,
   reduced_unique_solution hp hone (Or.inr hsub) zero_lt_one le_rfl (fun _=>1)⟩

/-- The complete discounted statement for the two marking conventions.
In particular r=true removes Assumption 1 as proposed in source §7. -/
theorem discounted_refined (m:Model A) (r:Bool) (π:A→ℝ) (hp:∀ a,0<π a) (hone:∑ a,π a=1)
    (hr:m.allowed r) (α:ℝ) (ha:0<α) (ha1:α≤1) :
    IsUnit (reducedMatrix (m:=m) (r:=r) π α) ∧
    (reducedMatrix (m:=m) (r:=r) π α).det≠0 ∧
    ∀ b:Scenario m r→ℝ, ∃! y:Scenario m r→ℝ,∀ i, ∑ j,overlapMatrix π α i j*y j=b i :=
  ⟨reduced_isUnit hp hone hr ha ha1,reduced_det_ne_zero hp hone hr ha ha1,
    reduced_unique_solution hp hone hr ha ha1⟩

/-- A terminal first-hit history is nonempty, including the generating
function's trivial zero-discount endpoint (not a matrix endpoint). -/
theorem terminal_zero_discount {m:Model A} (w:History m) (h:¬m.live w.val) :
    0<w.val.length ∧ (0:ℝ)^w.val.length=0 := by
  obtain ⟨a,ha,hm,hg,hmin⟩:=longest_motif w.property h
  have hp:=motif_length_pos hm
  rw [List.length_drop] at hp
  have hpos:0<w.val.length:=by omega
  exact ⟨hpos,zero_pow (ne_of_gt hpos)⟩

#print axioms motif_iff_concat
#print axioms template_eq_iff_source
#print axioms refined_mark_longest
#print axioms suffixLengths_eq_iff_longest
#print axioms overlap_formula
#print axioms overlap_average
#print axioms terminal_mark
#print axioms terminal_row
#print axioms capital_zero
#print axioms kernel_first
#print axioms kernel_zero
#print axioms reduced_det_ne_zero
#print axioms reduced_unique_solution
#print axioms remark_4_1
#print axioms discounted_refined
#print axioms expectedWait_bellman
#print axioms expectedWait_eq_of_bellman
#print axioms expected_wait_formula
#print axioms terminal_zero_discount
#print axioms Ex43Actual.exact_scenarios
#print axioms Ex43Actual.exact_table
#print axioms Ex43Actual.exact_stakes
#check remark_4_1
#check discounted_refined
#check expected_wait_formula
#check Ex43Actual.exact_scenarios
#check Ex43Actual.exact_table
end
end Poz
