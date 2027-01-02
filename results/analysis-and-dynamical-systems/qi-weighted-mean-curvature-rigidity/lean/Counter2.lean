import Uniform
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {z : Ω→ℝ} {μ : Measure Ω}
lemma shift_K (c : ℝ) (hf : Full z μ) (hn : μ ≠ 0) :
    K (fun u=>c+z u) μ = fun t => c*t+K z μ t := by
  funext t
  have E : mom (fun u=>c+z u) μ 0 t = Real.exp (t*c) * mom z μ 0 t := by
    unfold mom
    simp only [pow_zero,one_mul,mul_add,Real.exp_add]
    exact integral_const_mul _ _
  rw [K,E,Real.log_mul (Real.exp_ne_zero _) (mom_pos hf hn t).ne',Real.log_exp,K]
  ring
lemma shift_skew (c : ℝ) (hf : Full z μ) (hfc : Full (fun u=>c+z u) μ) (hn : μ ≠ 0) :
    skew (fun u=>c+z u) μ = skew z μ := by
  have E := shift_K c hf hn
  have e1 : mean (fun u=>c+z u) μ = fun t=>c+mean z μ t := by
    funext t
    rw [← (KD hfc hn t).deriv,E]
    have H := ((hasDerivAt_id' t).const_mul c).add (KD hf hn t)
    change deriv (fun u=>c*u+K z μ u) t = _
    have H' : HasDerivAt (fun u => c*u+K z μ u) (c+mean z μ t) t := by
      change HasDerivAt (fun u => c*u+K z μ u) (c*1+mean z μ t) t at H
      simpa only [mul_one] using H
    exact H'.deriv
  have e2 : variance (fun u=>c+z u) μ = variance z μ := by
    funext t
    rw [← (meanD hfc hn t).deriv,e1]
    exact ((meanD hf hn t).const_add c).deriv
  rw [←var_deriv hfc hn,e2,var_deriv hf hn]
noncomputable abbrev cubeLaw := intervalLaw (-1) 1
def cube (u:ℝ) : ℝ := u^3
lemma cubeBound : ∀ᵐ u ∂cubeLaw, |cube u| ≤ 1 := by
  unfold cubeLaw intervalLaw
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun u hu => ?_
  have h : |u|≤1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
  rw [cube,abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg u) h 3
lemma cube_full : Full cube cubeLaw :=
  bounded_full (B:=1) (by unfold cube; fun_prop) cubeBound
lemma cube_shift_full (c:ℝ) : Full (fun u=>c+cube u) cubeLaw := by
  apply bounded_full (B:=|c|+1) (by unfold cube; fun_prop)
  filter_upwards [cubeBound] with u hu
  exact (abs_add_le _ _).trans (add_le_add_right hu _)
lemma cube_ne : cubeLaw ≠ 0 := interval_law_ne (by norm_num)
lemma cube_rat0 (k : ℕ) :
    rat cube cubeLaw k 0 =
      ((1:ℝ)^(3*k+1)-(-1:ℝ)^(3*k+1))/(3*k+1)/2 := by
  rw [rat_at0,interval_law_mass (show (-1:ℝ)<1 by norm_num)]
  unfold cubeLaw intervalLaw cube
  rw [← intervalIntegral.integral_of_le (show (-1:ℝ)≤1 by norm_num)]
  simp_rw [← pow_mul]
  rw [integral_pow]
  push_cast
  norm_num
lemma cube_skew_zero : skew cube cubeLaw 0 = 0 := by
  norm_num [skew,cube_rat0]
lemma cube_fourth_pos : 0 < fourth cube cubeLaw 0 := by
  norm_num [fourth,cube_rat0]
lemma cube_signs :
    (∃ t>0, 0<skew cube cubeLaw t) ∧ (∃ t<0, skew cube cubeLaw t<0) := by
  have H := skewD cube_full cube_ne 0
  constructor
  · have hh := H.tendsto_slope_zero_right.eventually (lt_mem_nhds cube_fourth_pos)
    obtain ⟨t,ht,ht0⟩ := (hh.and
      (show ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin)).exists
    simp only [zero_add,cube_skew_zero,sub_zero,smul_eq_mul] at ht
    exact ⟨t,ht0,pos_of_mul_pos_right ht (inv_nonneg.mpr ht0.le)⟩
  · have hh := H.tendsto_slope_zero_left.eventually (lt_mem_nhds cube_fourth_pos)
    obtain ⟨t,ht,ht0⟩ := (hh.and
      (show ∀ᶠ t:ℝ in 𝓝[<] 0, t<0 from self_mem_nhdsWithin)).exists
    simp only [zero_add,cube_skew_zero,sub_zero,smul_eq_mul] at ht
    refine ⟨t,ht0,?_⟩
    by_contra! h
    exact (not_le_of_gt ht) (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) h)
theorem cube_wrong (c : ℝ) :
    ¬ Pos (fun u=>c+cube u) cubeLaw ∧ ¬ Neg (fun u=>c+cube u) cubeLaw := by
  obtain ⟨⟨t,ht,ht'⟩,⟨s,hs,hs'⟩⟩ := cube_signs
  have E := shift_skew c cube_full (cube_shift_full c) cube_ne
  constructor
  · intro H
    have H' := pos_skew (cube_shift_full c) cube_ne H t ht
    rw [E] at H'; exact (not_le_of_gt ht') H'
  · intro H
    have H' := neg_skew (cube_shift_full c) cube_ne H s hs
    rw [E] at H'; exact (not_le_of_gt hs') H'
lemma cube_f_cont (c:ℝ) : Continuous (fun u=>Real.exp (c+cube u)) := by unfold cube; fun_prop
lemma cube_f_pos (c u : ℝ) : 0<Real.exp (c+cube u) := Real.exp_pos _
lemma cube_f_above {u : ℝ} (hu : u∈Icc (-1) 1) : 1≤Real.exp (2+cube u) := by
  have H : |u|≤1 := abs_le.mpr hu
  have H' : |cube u|≤1 := by rw [cube,abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) H 3
  rw [←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith [neg_abs_le (cube u)]
lemma cube_f_below {u : ℝ} (hu : u∈Icc (-1) 1) : Real.exp (-2+cube u)<1 := by
  have H : |u|≤1 := abs_le.mpr hu
  have H' : |cube u|≤1 := by rw [cube,abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) H 3
  rw [←Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  linarith [le_abs_self (cube u)]
end Qi
