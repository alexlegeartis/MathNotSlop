import Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open MeasureTheory Set Filter
open scoped Topology Interval
noncomputable section
namespace Maxima

def normConst (h : ℝ→ℝ) : ℝ := (H (fun t=>1+h t) 1)⁻¹

def unitDensity (h : ℝ→ℝ) : ℝ→ℝ :=
  (Icc (0:ℝ) 1).indicator (fun t=>normConst h*(1+h t))

theorem normConst_pos {h : ℝ→ℝ} (hh : Continuous h)
    (hn : ∀ t∈Icc (0:ℝ) 1,0≤h t) : 0<normConst h := by
  apply inv_pos.mpr
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_const.add hh).intervalIntegrable _ _)
  · intro x hx; change 0<1+h x; have := hn x ⟨hx.1.le,hx.2.le⟩; linarith
  · norm_num

theorem unit_pdf {h : ℝ→ℝ} (hh : Continuous h) (hn : ∀ t∈Icc (0:ℝ) 1,0≤h t) :
    Pdf (unitDensity h) := by
  have hp := normConst_pos hh hn
  have hc : Continuous (fun t => normConst h*(1+h t)) := continuous_const.mul (continuous_const.add hh)
  have hi : IntegrableOn (fun t=>normConst h*(1+h t)) (Icc (0:ℝ) 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hi' : Integrable (unitDensity h) volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
  constructor
  · exact hi'.integrableOn
  · apply Eventually.of_forall
    intro x; unfold unitDensity
    by_cases hx : x∈Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      exact mul_nonneg hp.le (by linarith [hn x hx])
    · rw [indicator_of_notMem hx]; exact le_rfl
  · unfold unitDensity
    rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    change normConst h * H (fun x=>1+h x) 1 = 1
    exact inv_mul_cancel₀ (inv_pos.mp hp).ne'

theorem unit_value {h : ℝ→ℝ} (h0 : h 0=0) :
    unitDensity h 0=normConst h := by
  simp [unitDensity,indicator_of_mem (show (0:ℝ)∈Icc 0 1 by norm_num),h0]

theorem unit_slope {h : ℝ→ℝ} (hder : HasDerivAt h 0 0) :
    slope (unitDensity h) 1=0 := by
  have hd : HasDerivAt (fun t=>normConst h*(1+h t)) 0 0 := by
    simpa using ((hder.const_add 1).const_mul (normConst h))
  have hz : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have hD : HasDerivWithinAt (unitDensity h) 0 (Icc 0 1) 0 :=
    hd.hasDerivWithinAt.congr (fun t ht=>indicator_of_mem ht _) (indicator_of_mem hz _)
  have hg := hD.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 hz)
  simp [slope,hg]

theorem unit_smooth {h : ℝ→ℝ} {K : ℕ} (hh : ContDiff ℝ K h) :
    ContDiffOn ℝ K (unitDensity h) (Icc 0 1) :=
  ((contDiff_const.mul (contDiff_const.add hh)).contDiffOn : ContDiffOn ℝ K (fun t=>normConst h*(1+h t)) (Icc 0 1)).congr
    (fun t ht=>indicator_of_mem ht _)

theorem unit_sign {h : ℝ→ℝ} (hh : Continuous h) (h0 : h 0=0)
    (hder : HasDerivAt h 0 0) (hn : ∀ t∈Icc (0:ℝ) 1,0≤h t) :
    OneSign (unitDensity h) (expo (unitDensity h 0) (slope (unitDensity h) 1)) 1 := by
  left
  intro t ht
  rw [unit_slope hder,unit_value h0,expo,zero_mul,Real.exp_zero,mul_one]
  rw [unitDensity,indicator_of_mem ht]
  exact le_mul_of_one_le_right (normConst_pos hh hn).le (by linarith [hn t ht])

/-- No function analytic at zero can agree with h on a whole right neighborhood. -/
def NoRightAnalytic (h : ℝ→ℝ) : Prop :=
  ∀ (u : ℝ→ℝ) (B : ℝ), 0<B → AnalyticAt ℝ u 0 → LocalEq h u B → False

theorem unit_nonanalytic {h : ℝ→ℝ} (hh : Continuous h)
    (hn : ∀ t∈Icc (0:ℝ) 1,0≤h t) (ha : NoRightAnalytic h) :
    NoRightAnalytic (unitDensity h) := by
  intro g B hB hg he
  let p := normConst h
  have hp : 0<p := normConst_pos hh hn
  let u := fun t => g t/p-1
  have hu : AnalyticAt ℝ u 0 := (hg.div analyticAt_const hp.ne').sub analyticAt_const
  let L := min B 1
  have hL : 0<L := by dsimp [L]; positivity
  apply ha u L hL hu
  intro t ht
  have hx : t∈Icc (0:ℝ) B := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hy : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  have he' := he t hx
  rw [unitDensity,indicator_of_mem hy] at he'
  change h t = g t/p-1
  rw [← he']
  change h t = p*(1+h t)/p-1
  field_simp
  ring

theorem cutoff_two : Cut 2=6 := by
  have hc : CScale 2=(3:ℝ)/2 := by norm_num [CScale]
  have hC : BoundC 2=16 := by norm_num [BoundC,hc]
  rw [Cut,hc,hC]
  have hp : 0<Real.log ((3:ℝ)/2) := Real.log_pos (by norm_num)
  have h6 : (6:ℝ)<Real.log 16/Real.log (3/2) := by
    apply (lt_div_iff₀ hp).mpr
    have hh : Real.log ((3/2:ℝ)^6)<Real.log 16 :=
      (Real.log_lt_log_iff (by positivity) (by norm_num)).2 (by norm_num)
    rw [Real.log_pow] at hh
    simpa using hh
  have h7 : Real.log 16/Real.log (3/2)≤(7:ℝ) := by
    apply (div_le_iff₀ hp).mpr
    have hh : Real.log 16≤Real.log ((3/2:ℝ)^7) :=
      (Real.log_le_log_iff (by norm_num) (by positivity)).2 (by norm_num)
    rw [Real.log_pow] at hh
    simpa using hh
  have hceil : ⌈Real.log 16/Real.log (3/2)⌉₊=7 :=
    (Nat.ceil_eq_iff (by norm_num : (7:ℕ)≠0)).mpr ⟨by simpa using h6,h7⟩
  rw [hceil]
  norm_num

end Maxima
