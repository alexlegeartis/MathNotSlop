import PS.Compact

/-! The normalization and contact equations really have simultaneous
solutions. We can fix the second cut at 3/4 in the doubled coordinate. -/
noncomputable section
namespace PS
open Set

theorem candidate_exists : ∃ a b J, 0 < a ∧ Candidate a b J := by
  let b : ℝ := 3/4
  let a := fun J => b-branch J b
  let U := fun J => family (a J,b,J)
  let F := fun J => (∫ x in (0:ℝ)..1, U J x)/2 - J
  have cuts (J : ℝ) (h : J ∈ Icc (0:ℝ) (1/4)) : 0 < a J ∧ a J < b := by
    obtain ⟨l,r⟩ := h
    have hs := Real.sq_sqrt (show 0 ≤ (b/2-1/2)^2+3/2+4*J by positivity)
    have ht := Real.sqrt_nonneg ((b/2-1/2)^2+3/2+4*J)
    unfold a branch
    unfold b at *
    constructor <;> nlinarith
  have contact (J) : branch J b = b-a J := by unfold a; ring
  have prof (J : ℝ) (h : J ∈ Icc (0:ℝ) (1/4)) : Profile (U J) := by
    obtain ⟨l,r⟩ := cuts J h
    unfold U
    rw [family_eq r.le (contact J)]
    exact piece_profile l.le r.le le_rfl (by norm_num [b]) (contact J)
      (branch_slopes h.1 (by norm_num [b]))
  have cont : Continuous (fun J => ∫ x in (0:ℝ)..1, U J x) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry U family a branch
    fun_prop
  have cf : Continuous F := (cont.div_const 2).sub continuous_id'
  have hl : 0 ≤ F 0 := by
    have p := prof 0 (by norm_num)
    unfold F
    rw [sub_zero]
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one
      (fun _ h => (p.range h.1 h.2).1)) (by norm_num)
  have hr : F (1/4) ≤ 0 := by
    have p := prof (1/4) (by norm_num)
    have h₁ : (∫ x in (0:ℝ)..1, U (1/4) x) ≤ ∫ x in (0:ℝ)..1, x :=
      intervalIntegral.integral_mono_on zero_le_one (p.int le_rfl zero_le_one le_rfl)
        (continuous_id'.intervalIntegrable _ _) (fun _ h => (p.range h.1 h.2).2)
    have h₂ : (∫ x in (0:ℝ)..1, x) = (1:ℝ)^2/2-0^2/2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x^2/2)
      · intros; poly_deriv
      · apply Continuous.intervalIntegrable; fun_prop
    unfold F
    linarith
  obtain ⟨J,hJ,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/4)
    cf.continuousOn (show 0 ∈ Icc _ _ from ⟨hr,hl⟩)
  obtain ⟨l,r⟩ := cuts J hJ
  refine ⟨a J,b,J,l,l.le,r,by norm_num [b],contact J,?_⟩
  unfold F U at he
  rw [family_eq r.le (contact J)] at he
  exact (sub_eq_zero.mp he).symm

end PS
