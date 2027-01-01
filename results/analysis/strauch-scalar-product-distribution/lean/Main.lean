import PosIndex

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

/-- The recurrence in the paper, with exactly its zero extension. -/
theorem recurrence_formula (n : ℕ) (x : ℝ) (hx : 0 < x)
    (hx' : x < ((n+1:ℕ):ℝ)) :
    H (n+1) x = (n+1:ℕ) * ∫ t in x..((n+1:ℕ):ℝ),
      (H n t-H n (t-1))/t := by
  rw [H_succ,R_eq_tail _ x _ hx hx' (diff_H_above n)]
  rfl

/-- All positive dimensions and the entire positive half-line. The actual
    CDF is the density integral from Strauch's source. -/
theorem cdf_recurrence (P : DirichletIntegral) (U : LaplaceUniqueness)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    g (n+1) x = (1/(n.factorial:ℝ)) * ∫ t in 0..x, (x-t)^n * H (n+1) t := by
  rw [g_smooth P U n,smooth_formula n x hx]

/-- Same statement for the literal 2s-dimensional cube volume. -/
theorem original_recurrence (R : SourceReduction) (P : DirichletIntegral)
    (U : LaplaceUniqueness) (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) (n+1:ℕ)) :
    rawG (n+1) x = (1/(n.factorial:ℝ)) * ∫ t in 0..x, (x-t)^n * H (n+1) t := by
  rw [raw_eq_g R (n+1) (Nat.succ_pos n) x hx]
  exact cdf_recurrence P U n x hx.1

/-- An elementary nonrecursive expression using exactly the positive
    multi-indices and signed finite spline in the note. -/
theorem original_series (R : SourceReduction) (P : DirichletIntegral)
    (s : ℕ) (hs : 0 < s) (x : ℝ) (hx : x ∈ Icc (0:ℝ) s) :
    HasSum (fun k : PosVector s => positiveTerm k x) (rawG s x) := by
  rw [raw_eq_g R s hs x hx]
  exact positive_series P s hs x

/-- A rectangular truncation sums exactly 1 ≤ k_i ≤ K in each coordinate,
    with both claimed uniform bounds. -/
theorem spline_truncation (P : DirichletIntegral) (s : ℕ) (hs : 0 < s)
    (K : ℕ) (x : ℝ) :
    let a := ∑ k ∈ rect s K, splTerm k x
    0 ≤ g s x-a ∧ g s x-a ≤ 1-((K:ℝ)/(K+1))^s ∧ g s x-a ≤ (s:ℝ)/(K+1) := by
  dsimp only
  rw [← approx_eq_rect P s hs K]
  exact approx_uniform s K x

/-- The literal original volume on each open unit cell has a finite
    polynomial-linear combination of standard hyperlogarithmic words. -/
theorem original_finite (R : SourceReduction) (P : DirichletIntegral)
    (U : LaplaceUniqueness) (n j : ℕ) (hj : j < n+1) :
    ∃ L : PolyTerms, PGood (n+1) L ∧
      EqOn (rawG (n+1)) (evalPolyTerms (mid j) L) (cell j) := by
  obtain ⟨L,hL,hE⟩ := finite_formula P U n j
  refine ⟨L,hL,?_⟩
  intro x hx
  have hj' : ((j:ℝ)+1) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hj
  rw [raw_eq_g R _ (Nat.succ_pos n) x ⟨(cell_pos j hx).le,hx.2.le.trans hj'⟩]
  exact hE hx

/-- The closed dilogarithmic formula in dimension two, for every point
    including both endpoints. -/
theorem original_dimension_two (R : SourceReduction) (P : DirichletIntegral)
    (U : LaplaceUniqueness) (D : DilogSpecialValue) :
    (∀ y : ℝ, 0 < y → y ≤ 1 → rawG 2 (1+y) = formula2 Dactual y) ∧
    rawG 2 1 = 7/4-π^2/12 ∧ rawG 2 2 = 1 := by
  refine ⟨?_,?_,?_⟩
  · intro y hy hy1
    rw [raw_eq_g R 2 (by norm_num) _ ⟨by linarith, by norm_num; linarith⟩]
    exact g2_formula_pos P U Dactual (Dactual_facts D) y hy hy1
  · rw [raw_eq_g R 2 (by norm_num) 1 (by norm_num : (1:ℝ) ∈ Icc 0 (2:ℝ))]
    exact g2_at_one P U Dactual (Dactual_facts D)
  · rw [raw_eq_g R 2 (by norm_num) 2 (by norm_num : (2:ℝ) ∈ Icc 0 (2:ℝ))]
    exact g_one 2 (by norm_num) 2 (by norm_num)

end
end Strauch

-- Core, main claims, boundary and auxiliary exact identities.
#print axioms Strauch.recurrence_formula
#print axioms Strauch.H_integrable
#print axioms Strauch.H_cont_pos
#print axioms Strauch.H_zero_nonpos
#print axioms Strauch.H_zero_above
#print axioms Strauch.H1_eq_pdf
#print axioms Strauch.transform_power
#print axioms Strauch.original_recurrence
#print axioms Strauch.cdf_recurrence
#print axioms Strauch.H_rep
#print axioms Strauch.H_primitive_constants
#print axioms Strauch.moment_constants
#print axioms Strauch.g_poly_rep
#print axioms Strauch.original_finite
#print axioms Strauch.spline_exact
#print axioms Strauch.spline_nonneg
#print axioms Strauch.positive_series
#print axioms Strauch.original_series
#print axioms Strauch.spline_truncation
#print axioms Strauch.series_uniform
#print axioms Strauch.g_cont
#print axioms Strauch.g_zero
#print axioms Strauch.g_one
#print axioms Strauch.Dactual_facts
#print axioms Strauch.H2_original
#print axioms Strauch.H2_at_one
#print axioms Strauch.g2_integral
#print axioms Strauch.original_dimension_two
