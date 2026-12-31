import Optimal
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- The classical Stieltjes integrator associated to a finite measure on [a,b]
-- has initial value 0 and includes any mass at a as a right-hand jump.
noncomputable def cumulative (P : Data) (t : ℝ) :=
  if t≤P.a then 0 else P.ν.real (Iic t)

theorem cumulative_mono (P : Data) : Monotone (cumulative P) := by
  intro x y hxy
  unfold cumulative
  by_cases hx : x≤P.a
  · rw [if_pos hx]
    split <;> first | exact measureReal_nonneg | norm_num
  · have hy : ¬y≤P.a := fun h=>hx (hxy.trans h)
    rw [if_neg hx,if_neg hy]
    exact measureReal_mono (Iic_subset_Iic.mpr hxy)

theorem cumulative_a (P : Data) : cumulative P P.a=0 := by simp [cumulative]
theorem cumulative_b (P : Data) : cumulative P P.b=M P := by
  unfold cumulative M
  rw [if_neg (not_le_of_gt P.hab)]
  have he : P.ν (Iic P.b)=P.ν univ := by
    apply measure_congr
    filter_upwards [I_carried P] with t ht
    apply propext
    change t≤P.b ↔ t∈univ
    simp [ht.2]
  simp [Measure.real,he]

theorem D_source_integral (P : Data) (f : ℝ→ℝ) :
    D P f = (∫ t,f t ∂P.ν) -
      (cumulative P P.b-cumulative P P.a)/(P.b-P.a)*(∫ t in P.a..P.b,f t) := by
  unfold D lam I ell
  rw [cumulative_a,cumulative_b,sub_zero,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le P.hab.le]

noncomputable def cumKernel (g' : ℝ→ℝ) (x t : ℝ) :=
  if x≤t then g' t else 0

theorem cumKernel_integrable (P : Data) {g' : ℝ→ℝ} (hg' : Continuous g') :
    Integrable (fun p:ℝ×ℝ=>cumKernel g' p.1 p.2) (P.ν.prod (lam P)) := by
  obtain ⟨y,hy,hmax⟩ := (I_compact P).exists_isMaxOn (I_nonempty P) hg'.norm.continuousOn
  refine Integrable.of_bound ((hg'.measurable.comp measurable_snd).ite
    (measurableSet_le measurable_fst measurable_snd) measurable_const).aestronglyMeasurable ‖g' y‖ ?_
  filter_upwards [carries_prod P (I_carried P) (lam_carried P)] with p hp
  unfold cumKernel
  split
  · exact hmax hp.2
  · simpa using norm_nonneg (g' y)

theorem cumKernel_right_integral (P : Data) (g' : ℝ→ℝ) (x : ℝ) (hx : x∈I P) :
    (∫ t,cumKernel g' x t ∂lam P) = ∫ t in x..P.b,g' t := by
  have he : cumKernel g' x = (Ici x).indicator g' := by
    funext t
    simp [cumKernel,Set.indicator]
  rw [he,integral_indicator measurableSet_Ici]
  unfold lam I
  rw [Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici x ∩ Icc P.a P.b=Icc x P.b := by
    ext t
    change x≤t ∧ P.a≤t ∧ t≤P.b ↔ x≤t ∧ t≤P.b
    constructor
    · exact fun h=>⟨h.1,h.2.2⟩
    · exact fun h=>⟨h.1,hx.1.trans h.1,h.2⟩
  rw [hset,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hx.2]

theorem cumKernel_left_integral (P : Data) (g' : ℝ→ℝ) (t : ℝ) :
    (∫ x,cumKernel g' x t ∂P.ν)=P.ν.real (Iic t)*g' t := by
  have he : (fun x=>cumKernel g' x t) = (Iic t).indicator (fun _=>g' t) := by
    funext x; simp [cumKernel,Set.indicator]
  rw [he,integral_indicator_const _ measurableSet_Iic]
  rfl

theorem lam_a_null (P : Data) : lam P {P.a}=0 := by
  unfold lam
  simp

theorem cumulative_ae (P : Data) : cumulative P =ᵐ[lam P] fun t=>P.ν.real (Iic t) := by
  have hne : ∀ᵐ t∂lam P,t≠P.a := by rw [ae_iff]; simpa using lam_a_null P
  filter_upwards [hne,lam_carried P] with t htne ht
  unfold cumulative
  exact if_neg (not_le_of_gt (lt_of_le_of_ne ht.1 htne.symm))

theorem stieltjes_parts (P : Data) {g g' : ℝ→ℝ} (hg : ∀ t∈I P,HasDerivAt g (g' t) t)
    (hg' : Continuous g') :
    (∫ t,g t ∂P.ν)=M P*g P.b - (∫ t,cumulative P t*g' t ∂lam P) := by
  have hleft : (∫ x,∫ t,cumKernel g' x t ∂lam P ∂P.ν)=
      (∫ x,g P.b-g x ∂P.ν) := by
    apply carried_integral_congr (I_carried P)
    intro x hx
    rw [cumKernel_right_integral P g' x hx]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hx.2] at ht
      exact hg t ⟨hx.1.trans ht.1,ht.2⟩
    · exact hg'.intervalIntegrable _ _
  have hright : (∫ t,∫ x,cumKernel g' x t ∂P.ν ∂lam P)=
      (∫ t,cumulative P t*g' t ∂lam P) := by
    apply integral_congr_ae
    filter_upwards [cumulative_ae P] with t ht
    rw [cumKernel_left_integral,ht]
  have hswap := integral_integral_swap (f:=cumKernel g') (cumKernel_integrable P hg')
  rw [hleft,hright] at hswap
  have hi : Integrable g P.ν :=
    carried_continuous_integrable P.hab.le (I_carried P) (fun t ht=>(hg t ht).continuousAt.continuousWithinAt)
  rw [integral_sub (integrable_const _) hi,integral_const_mass] at hswap
  unfold M
  linarith

theorem lower_source_formula (P : Data) :
    lower P = -P.s*ell P*(cumulative P P.b-cumulative P P.a)/2+
      P.s/ell P*(∫ t in P.a..P.b,cumulative P t*(2*t-(P.a+P.b))) := by
  have hd (t : ℝ) : HasDerivAt (hfun P) ((2*t-(P.a+P.b))/ell P) t := by
    unfold hfun
    have hh := ((((hasDerivAt_id t).sub_const P.a).pow 2).add
      (((hasDerivAt_id t).const_sub P.b).pow 2)).div_const (2*ell P)
    have he : (2*(id t-P.a)^(2-1)*1 + 2*(P.b-id t)^(2-1)*(-1))/(2*ell P) =
        (2*t-(P.a+P.b))/ell P := by
      simp only [id_eq,Nat.reduceSub,pow_one,mul_one]
      field_simp [ne_of_gt (ell_pos P)]
      ring
    change HasDerivAt (fun t=>( (t-P.a)^2+(P.b-t)^2)/(2*ell P)) _ t at hh
    simpa only [Nat.cast_ofNat,he] using! hh
  have hh := stieltjes_parts P (fun t _=>hd t) (by fun_prop)
  have he : hfun P P.b=ell P/2 := by
    unfold hfun ell
    field_simp [ne_of_gt (sub_pos.mpr P.hab)]
    ring
  unfold lower
  rw [hh,he,cumulative_b,cumulative_a,sub_zero]
  have he' : (∫ t,cumulative P t*((2*t-(P.a+P.b))/ell P) ∂lam P) =
      (∫ t,cumulative P t*(2*t-(P.a+P.b)) ∂lam P)/ell P := by
    rw [← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by ring
  rw [he']
  unfold lam I
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.hab.le]
  ring

theorem upper_source_formula_smooth (P : Data) {f : ℝ→ℝ} (hf : Admissible P f)
    (hsm : ContDiff ℝ ⊤ f) :
    U P f = ell P/2*P.s*(cumulative P P.b-cumulative P P.a)
      -(∫ t in P.a..P.b,cumulative P t*(deriv f t+(t-mid P)*deriv (deriv f) t)) := by
  have hd : Differentiable ℝ f := hsm.differentiable (by simp)
  have hd' : ContDiff ℝ ⊤ (deriv f) := by
    apply hsm.deriv'
  have hdd : Differentiable ℝ (deriv f) := hd'.differentiable (by simp)
  have hg (t : ℝ) : HasDerivAt (fun t=>(t-mid P)*deriv f t)
      (deriv f t+(t-mid P)*deriv (deriv f) t) t := by
    simpa [id] using! (((hasDerivAt_id t).sub_const (mid P)).mul (hdd t).hasDerivAt)
  have hg' : Continuous (fun t=>deriv f t+(t-mid P)*deriv (deriv f) t) :=
    hd'.continuous.add ((continuous_id.sub continuous_const).mul (hd'.continuous_deriv (by simp)))
  have hh := stieltjes_parts P (fun t _=>hg t) hg'
  have hU : U P f=∫ t,(t-mid P)*deriv f t ∂P.ν := by
    unfold U
    apply carried_integral_congr (I_carried P)
    intro t ht
    rw [(hd t).hasDerivAt.hasDerivWithinAt.derivWithin (I_unique P t ht)]
  have he : deriv f P.b=P.s := by
    rw [← (hd P.b).hasDerivAt.hasDerivWithinAt.derivWithin (I_unique P _ (I_b P)),hf.2.2.2]
  rw [hU,hh,he,cumulative_b,cumulative_a,sub_zero]
  unfold lam I
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P.hab.le]
  unfold mid ell
  ring

theorem approx_globalSmooth (P : Data) (z : ℝ) {ε : ℝ} (hε : 0<ε) :
    ContDiff ℝ ⊤ (approx P z ε) :=
  (contDiff_const.mul (raw_smooth z hε)).add (contDiff_const.mul contDiff_id)

-- Exact form of Corollary 2's bound for every globally smooth admissible test.
theorem source_corollary2_bounds (P : Data) {f : ℝ→ℝ} (hf : Admissible P f)
    (hsm : ContDiff ℝ ⊤ f) :
    -P.s*ell P*(cumulative P P.b-cumulative P P.a)/2+
      P.s/ell P*(∫ t in P.a..P.b,cumulative P t*(2*t-(P.a+P.b))) ≤
      D P f ∧
    D P f ≤ ell P/2*P.s*(cumulative P P.b-cumulative P P.a)
      -(∫ t in P.a..P.b,cumulative P t*(deriv f t+(t-mid P)*deriv (deriv f) t)) := by
  rw [← lower_source_formula,← upper_source_formula_smooth P hf hsm]
  exact original_bounds P f hf

#print axioms stieltjes_parts
#print axioms lower_source_formula
#print axioms upper_source_formula_smooth
end KDC
