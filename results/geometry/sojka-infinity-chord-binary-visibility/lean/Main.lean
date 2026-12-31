import Rational
import FiniteCheck
import WeakUnique
import BallExamples

open Set Metric
open scoped RealInnerProductSpace
namespace SOJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sójka's definition of a nonempty compact convex body is equality with the
closure of its interior; this is exactly our Body predicate. -/
theorem source_body_iff {K : Set E} :
    Body K ↔ IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ K = closure (interior K) := by
  constructor
  · intro h
    exact ⟨h.compact,h.convex,h.full.mono interior_subset,
      ((h.convex.closure_interior_eq_closure_of_nonempty_interior h.full).trans h.compact.isClosed.closure_eq).symm⟩
  · rintro ⟨hcomp,hcv,hne,he⟩
    refine ⟨hcomp,hcv,?_⟩
    by_contra hn
    have hh := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hh,closure_empty] at he
    exact hne.ne_empty he

theorem plus_unoriented (K : Set E) (p u : E) : rhoPlus K p (-u)=rhoPlus K p u := by
  simp [rhoPlus,max_comm]

theorem minus_unoriented (K : Set E) (p u : E) : rhoMinus K p (-u)=rhoMinus K p u := by
  simp [rhoMinus,min_comm]

/-- In every positive-dimensional Euclidean space there are actual strictly
convex counterexamples to both directions of the overlapping-site conjecture. -/
theorem two_counterexamples [Nontrivial E] :
    (∃ K : Set E, StrictConvex ℝ K ∧ (0:E)∈interior K ∧
        (∃! M, RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
        closure (strictNear K 0 ∪ strictFar K 0) ≠ frontier K) ∧
    (∃ K : Set E, StrictConvex ℝ K ∧ (0:E)∈interior K ∧
        (¬∃! M, RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
        closure (strictNear K 0 ∪ strictFar K 0) = frontier K) := by
  refine ⟨⟨closedBall 0 1,centered_counterexample (E:=E) zero_lt_one⟩,?_⟩
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let a := (1/(2*‖x‖) : ℝ) • x
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have ha : ‖a‖=1/2 := by
    dsimp [a]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  have ha0 : 0<‖a‖ := by rw [ha]; norm_num
  have ha1 : ‖a‖<1 := by rw [ha]; norm_num
  exact ⟨closedBall a 1,offcenter_counterexample ha0 ha1⟩

theorem two_counterexamples_weak [Nontrivial E] :
    (∃ K : Set E, StrictConvex ℝ K ∧ (0:E)∈interior K ∧
        (∃! M, WeakRadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
        closure (strictNear K 0 ∪ strictFar K 0) ≠ frontier K) ∧
    (∃ K : Set E, StrictConvex ℝ K ∧ (0:E)∈interior K ∧
        (¬∃! M, WeakRadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
        closure (strictNear K 0 ∪ strictFar K 0) = frontier K) := by
  have he (K M : Set E) :
      WeakRadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M ↔
      RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M :=
    same_sites_strict_weak _ _ (fun _=>⟨(),rfl⟩) K M
  simp only [he]
  exact two_counterexamples

variable {P Q : Type*} [Finite P] [Finite Q]

/-- Failure means a finite obstruction separately for every seed, not a
single obstruction to all countably many seeds. -/
theorem seedwise_failure {D : Data E P Q} (A : Samples D) (center : ℕ→E) (Z H : Set E) :
    ¬ Test A center Z H ↔
    ∀ i : SeedIndex P Q, ∃ F : Finset (Bad A (coreSample D center Z i) H),
      ¬ ∃ σ, ∀ k∈F, ClauseSat σ k := by
  classical
  simp only [Test,not_exists,not_forall]

theorem weak_seedwise_failure {D : Data E P Q} (A : Samples D) (center : ℕ→E) (Z H : Set E) :
    ¬ WeakTest A center Z H ↔
    ∀ i : SeedIndex P Q, ∃ F : Finset (Bad A (weakCoreSample D center Z i) H),
      ¬ ∃ σ, ∀ k∈F, ClauseSat σ k := by
  classical
  simp only [WeakTest,not_exists,not_forall]

end SOJ

#print axioms SOJ.visibility
#print axioms SOJ.polar_bipolar
#print axioms SOJ.closed_hull_extreme
#print axioms SOJ.compact_two_hull
#print axioms SOJ.extreme_sign
#print axioms SOJ.source_body_iff
#print axioms SOJ.rho_all
#print axioms SOJ.rho_nonunit_all
#print axioms SOJ.plus_data_iff
#print axioms SOJ.minus_data_iff
#print axioms SOJ.plus_unoriented
#print axioms SOJ.minus_unoriented
#print axioms SOJ.source_bridge
#print axioms SOJ.samples_exist
#print axioms SOJ.clause_exact
#print axioms SOJ.finite_test
#print axioms SOJ.finite_clause_restrict
#print axioms SOJ.finite_clause_check_space
#print axioms SOJ.reconstruct_necessary
#print axioms SOJ.reconstruct_sufficient
#print axioms SOJ.binary_realization
#print axioms SOJ.core_ok
#print axioms SOJ.some_core_inside
#print axioms SOJ.test_exact
#print axioms SOJ.unique_test
#print axioms SOJ.union_test
#print axioms SOJ.intersection_test
#print axioms SOJ.rationalVec_dense
#print axioms SOJ.rational_enumerations
#print axioms SOJ.variables_countable
#print axioms SOJ.rule_countable
#print axioms SOJ.clauses_countable
#print axioms SOJ.literal_unique_test
#print axioms SOJ.literal_union_test
#print axioms SOJ.literal_intersection_test
#print axioms SOJ.literal_rational_criterion
#print axioms SOJ.boundary_radius_one
#print axioms SOJ.strict_union
#print axioms SOJ.centered_counterexample
#print axioms SOJ.offcenter_counterexample
#print axioms SOJ.two_counterexamples

#print axioms SOJ.reconstruct_necessary_weak
#print axioms SOJ.reconstruct_sufficient_weak
#print axioms SOJ.binary_realization_weak
#print axioms SOJ.weakCore_ok
#print axioms SOJ.some_weakCore_inside
#print axioms SOJ.weak_test_exact
#print axioms SOJ.weak_source_bridge
#print axioms SOJ.weak_unique_test
#print axioms SOJ.weak_union_test
#print axioms SOJ.weak_intersection_test
#print axioms SOJ.literal_weak_unique_test
#print axioms SOJ.literal_weak_union_test
#print axioms SOJ.literal_weak_intersection_test
#print axioms SOJ.literal_both_rational_criteria
#print axioms SOJ.same_sites_strict_weak
#print axioms SOJ.two_counterexamples_weak

#print axioms SOJ.seedwise_failure
#print axioms SOJ.weak_seedwise_failure
