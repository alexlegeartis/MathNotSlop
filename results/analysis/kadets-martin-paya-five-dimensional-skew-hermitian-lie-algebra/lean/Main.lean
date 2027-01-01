import Priors
import NoFive
import Examples
namespace KMP
universe u

/-- The finite-dimensional normed spaces in the concrete carrier really are Banach spaces. -/
lemma five_complete (X:FiveSpace) : CompleteSpace X.E := FiniteDimensional.complete ℝ X.E
lemma z_finite (E:Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (Z E) := inferInstance

theorem possible_upper (auer:AuerbachInput.{u}) (gap:RosenthalInput.{u}) (rot:RotationInput)
    (E:Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn:Module.finrank ℝ E=5) : zdim E∈allowed := by
  have H := auer E
  rw [hn] at H
  obtain ⟨L,hL,⟨e⟩⟩ := H
  have hne : zdim E≠5 := fun hz => no_five_matrix rot L hL (e.finrank_eq.symm.trans hz)
  have hgap := gap E
  change (Module.finrank ℝ E-1)*(Module.finrank ℝ E-2)/2 < zdim E →
    zdim E = Module.finrank ℝ E*(Module.finrank ℝ E-1)/2 at hgap
  rw [hn] at hgap
  have hs : zdim E≤6 ∨ zdim E=10 := by
    by_cases h : 6<zdim E
    · right
      have H := hgap (by simpa using h)
      exact H
    · left; omega
  simp only [allowed,Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

/-- Exact answer to Problem 28 of Kadets–Martín–Payá, with all five
classical inputs exposed as hypotheses. -/
theorem classification (auer:AuerbachInput.{0}) (gap:RosenthalInput.{0})
    (rot:RotationInput) (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : possible=allowed := by
  apply Set.Subset.antisymm _ (realizes ha hh)
  rintro r ⟨X,rfl⟩
  exact possible_upper auer gap rot X.E X.dim5

#print axioms KMP.five_complete
#print axioms KMP.z_finite
#print axioms KMP.numerical_zero
#print axioms KMP.CompactBracket.maxTriple
#print axioms KMP.CompactBracket.commutingFrame
#print axioms KMP.no_five_matrix
#print axioms KMP.commuting_rank
#print axioms KMP.diag_mem
#print axioms KMP.zdim_sum1
#print axioms KMP.skewEquiv
#print axioms KMP.realizes
#print axioms KMP.possible_upper
#print axioms KMP.classification
#check KMP.classification
#check KMP.AuerbachInput
#check KMP.RosenthalInput
#check KMP.RotationInput
#check KMP.AbsoluteDiagonalInput
#check KMP.HilbertInput
end KMP
