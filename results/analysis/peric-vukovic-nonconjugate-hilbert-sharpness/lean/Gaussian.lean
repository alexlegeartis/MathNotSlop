import Original
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

theorem integral_exp_quadratic (a b : ℝ) (ha : 0<a) :
    (∫⁻ t : ℝ, e (-a*t^2+b*t)) ≠ ∞ := by
  let c := b/(2*a)
  have he (t : ℝ) : -a*t^2+b*t = a*c^2 - a*(t-c)^2 := by
    have hc : 2*a*c=b := by dsimp [c];field_simp
    calc
      _ = -a*t^2+(2*a*c)*t := by rw [hc]
      _ = _ := by ring
  have hg := integrable_exp_neg_mul_sq ha
  have hshift := ((measurePreserving_add_left (volume : Measure ℝ) (-c)).integrable_comp
    hg.aestronglyMeasurable).mpr hg
  have hshift' : Integrable (fun t : ℝ => Real.exp (-a*(t-c)^2)) volume := by
    convert hshift using 1
    funext t
    change Real.exp (-a*(t-c)^2) = Real.exp (-a*(-c+t)^2)
    rw [show t-c = -c+t by ring]
  have hi : Integrable (fun t : ℝ => Real.exp (-a*t^2+b*t)) volume := by
    convert hshift'.const_mul (Real.exp (a*c^2)) using 1
    funext t
    rw [he,show a*c^2-a*(t-c)^2 = a*c^2 + -a*(t-c)^2 by ring,Real.exp_add]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun _t => Real.exp_nonneg _)).mpr hi

-- The note's explicit symmetric kernel in logarithmic coordinates.
noncomputable def gaussK (s l a : ℝ) : Kernel :=
  fun x y => e (-(s/2)*(Real.log x+Real.log y) - (a/l)*(Real.log y-Real.log x)^2)

theorem gaussK_formula (s l a : ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    gaussK s l a x y = powE (x*y) (-(s/2)) * e (-(a/l)*(Real.log (y/x))^2) := by
  unfold gaussK
  rw [powE_log _ _ (mul_pos hx hy),Real.log_mul hx.ne' hy.ne',Real.log_div hy.ne' hx.ne',← e_add]
  congr 1
  ring

theorem gaussK_homogeneous (s l a : ℝ) : Homogeneous s (gaussK s l a) := by
  intro c x y hc hx hy
  unfold gaussK
  rw [Real.log_mul hc.ne' hx.ne',Real.log_mul hc.ne' hy.ne',powE_log _ _ hc,← e_add]
  congr 1
  ring

theorem gaussK_symmetric (s l a x y : ℝ) :
    gaussK s l a x y = gaussK s l a y x := by unfold gaussK;congr 1;ring

theorem gaussK_meas (s l a : ℝ) : Measurable (gaussK s l a 1) := by
  unfold gaussK
  apply e_measurable.comp
  fun_prop

theorem posVol_nonzero_univ : posVol Set.univ ≠ 0 := by
  intro hh
  have he : posVol (Set.Icc (1:ℝ) 2) = 0 := measure_mono_null (Set.subset_univ _) hh
  have hset : Set.Icc (1:ℝ) 2 ∩ Set.Ioi 0 = Set.Icc (1:ℝ) 2 := by
    apply Set.inter_eq_left.mpr
    intro x hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  rw [posVol,Measure.restrict_apply measurableSet_Icc,hset,Real.volume_Icc] at he
  norm_num at he

theorem section_ne_zero_of_pointwise {K : Kernel} (hk : ∀ x : ℝ, K 1 x ≠ 0) :
    ¬ (K 1 =ᵐ[posVol] 0) := by
  intro he
  have hh : ∀ᵐ x ∂posVol, False := he.mono (fun x hx => hk x hx)
  have hzero : posVol Set.univ = 0 := by
    have hh' := ae_iff.mp hh
    simpa using hh'
  exact posVol_nonzero_univ hzero

theorem gaussK_section_nonzero (s l a : ℝ) : ¬ (gaussK s l a 1 =ᵐ[posVol] 0) :=
  section_ne_zero_of_pointwise (fun _x => e_ne_zero _)

theorem gaussK_moment (s l a d : ℝ) (hl : 0<l) (ha : 0<a) :
    moment (gaussK s l a) d ≠ ∞ := by
  unfold moment
  rw [exp_int]
  have hh (t : ℝ) : e t * (gaussK s l a 1 (Real.exp t) * powE (Real.exp t) (-d)) =
      e (-(a/l)*t^2+(1-d-s/2)*t) := by
    unfold gaussK
    rw [Real.log_one,Real.log_exp,powE_exp,← e_add,← e_add]
    congr 1
    ring
  simp_rw [hh]
  exact integral_exp_quadratic (a/l) (1-d-s/2) (div_pos ha hl)

theorem gaussK_OK (s l a : ℝ) (hl : 0<l) (ha : 0<a) :
    KernelOK s (gaussK s l a) :=
  ⟨gaussK_homogeneous s l a,(gaussK_meas s l a).aemeasurable,gaussK_section_nonzero s l a,
   fun d _ _ => gaussK_moment s l a d hl ha⟩

theorem gaussK_gaussian (s l a d : ℝ) (hl : 0<l) (ha : 0<a) :
    Gaussian (h (gaussK s l a) l d) := by
  let B := l*(1-d-s/2)
  let c := B/(2*a)
  refine ⟨Real.exp (a*c^2),a,c,Real.exp_pos _,ha,?_⟩
  apply ae_of_all
  intro t
  change h (gaussK s l a) l d t = ENNReal.ofReal (Real.exp (a*c^2)*Real.exp (-a*(t-c)^2))
  unfold h gaussK
  rw [Real.log_one, Real.log_exp,e_rpow,← e_add,← Real.exp_add]
  unfold e
  congr 2
  have hac : l*(a/l)=a := by field_simp
  have hc : 2*a*c=B := by dsimp [c]; field_simp
  unfold B at hc
  calc
    _ = -l*(a/l)*t^2 + l*(1-d-s/2)*t := by ring
    _ = _ := by rw [show -l*(a/l)=-(l*(a/l)) by ring,hac,← hc];ring

theorem universal_sharp_symmetric (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q s A1 A2 : ℝ} (hp : Params p q s A1 A2) :
    ∃ K : Kernel, KernelOK s K ∧ (∀ x y, K x y=K y x) ∧
      originalBest p q s A1 A2 K = ENNReal.ofReal (factor p q) * L p q A2 K := by
  have hl := (lam_range hp.1 hp.2.1 hp.2.2.1).1
  let K := gaussK s (lam p q) 1
  have hk : KernelOK s K := gaussK_OK s (lam p q) 1 hl (by norm_num)
  refine ⟨K,hk,gaussK_symmetric _ _ _,?_⟩
  exact (fixed_equality Y KS hk hp).mpr (gaussK_gaussian s (lam p q) 1 (alpha q A2) hl (by norm_num))

end PV
