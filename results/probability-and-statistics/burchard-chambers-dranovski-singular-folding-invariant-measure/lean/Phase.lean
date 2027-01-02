import Density
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical
namespace BCD

theorem T_meas (b : C) : Measurable (T b) := by unfold T; fun_prop

theorem T_preserving (b : C) : MeasurePreserving (T b) σ σ :=
  measurePreserving_add_left σ (b+b)

theorem T_ergodic (b : C) (hb : addOrderOf (b+b)=0) : Ergodic (T b) σ :=
  AddCircle.ergodic_add_left.mpr hb

theorem T_double_order (b : C) (hb : addOrderOf (b+b)=0) :
    addOrderOf ((b+b)+(b+b))=0 := by
  rw [addOrderOf_eq_zero_iff'] at hb ⊢
  intro n hn
  rw [nsmul_add,← add_nsmul]
  exact hb (n+n) (by omega)

theorem anti_zero (b : C) (hb : addOrderOf (b+b)=0) (g : C → ℝ) (hg : Measurable g)
    (hanti : ∀ᵐ x ∂σ, g (T b x) = -g x) : g =ᵐ[σ] 0 := by
  have hpres := (T_preserving b).quasiMeasurePreserving
  have hdouble : g ∘ T (b+b) =ᵐ[σ] g := by
    filter_upwards [hanti,hpres.ae hanti] with x hx hx'
    change g (T (b+b) x)=g x
    have et : T (b+b) x = T b (T b x) := by unfold T; abel
    rw [et,hx',hx,neg_neg]
  obtain ⟨c,hc⟩ := (T_ergodic (b+b) (T_double_order b hb)).ae_eq_const_of_ae_eq_comp₀
    hg.nullMeasurable hdouble
  filter_upwards [hanti,hc,hpres.ae hc] with x hx hy hz
  change g x = c at hy
  change g (T b x) = c at hz
  change g x = 0
  linarith

def cop (c t : ℝ) : ℝ := if t=0 then 0 else Real.cos (Real.pi * Real.log t / Real.log c)
def sip (c t : ℝ) : ℝ := if t=0 then 0 else Real.sin (Real.pi * Real.log t / Real.log c)

theorem cop_meas (c : ℝ) : Measurable (cop c) := by
  unfold cop
  exact measurable_const.piecewise (measurableSet_singleton _) (by fun_prop)
theorem sip_meas (c : ℝ) : Measurable (sip c) := by
  unfold sip
  exact measurable_const.piecewise (measurableSet_singleton _) (by fun_prop)

theorem phase_arg_mul (c t : ℝ) (hc : 0<c) (hc1 : c≠1) (ht : t≠0) :
    Real.pi * Real.log (c*t) / Real.log c = Real.pi * Real.log t / Real.log c + Real.pi := by
  rw [Real.log_mul hc.ne' ht]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one hc hc1]
  ring

theorem phase_arg_div (c t : ℝ) (hc : 0<c) (hc1 : c≠1) (ht : t≠0) :
    Real.pi * Real.log (c⁻¹*t) / Real.log c = Real.pi * Real.log t / Real.log c - Real.pi := by
  rw [Real.log_mul (inv_ne_zero hc.ne') ht, Real.log_inv]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one hc hc1]
  ring

theorem phase_mul (c t : ℝ) (hc : 0<c) (hc1 : c≠1) :
    cop c (c*t) = -cop c t ∧ sip c (c*t) = -sip c t := by
  by_cases ht : t=0
  · simp [ht,cop,sip]
  have hct := mul_ne_zero hc.ne' ht
  simp [cop,sip,ht,hct,phase_arg_mul c t hc hc1 ht,Real.cos_add_pi,Real.sin_add_pi]

theorem phase_div (c t : ℝ) (hc : 0<c) (hc1 : c≠1) :
    cop c (c⁻¹*t) = -cop c t ∧ sip c (c⁻¹*t) = -sip c t := by
  by_cases ht : t=0
  · simp [ht,cop,sip]
  have hct := mul_ne_zero (inv_ne_zero hc.ne') ht
  simp [cop,sip,ht,hct,phase_arg_div c t hc hc1 ht,Real.cos_sub_pi,Real.sin_sub_pi]

theorem crease_ae : ∀ᵐ x ∂σ, s 0 x ≠ 0 := by
  letI : NullSingletonClass σ := ⟨fun x => by
    rw [← (Metric.closedBall_zero (x:=x)),AddCircle.volume_closedBall]
    simp [Real.pi_pos.le]⟩
  filter_upwards [σ.ae_ne (0:C),σ.ae_ne ((Real.pi:ℝ):C)] with x h₀ hπ
  intro h
  have he : Real.Angle.sin (x:Real.Angle)=0 := by simpa [s] using h
  rcases Real.Angle.sin_eq_zero_iff.mp he with hz|hz
  · exact h₀ hz
  · exact hπ hz

theorem density_rotation (b : C) (p q : ℝ≥0) (hpq : p+q=1) (hp : 0<p) (hq : 0<q)
    (μ : Measure C) [IsFiniteMeasure μ] (h1 : P 0 p q μ=μ) (h2 : P b (1/2) (1/2) μ=μ) :
    ∀ᵐ x ∂σ, f μ (T b x) = ((p:ℝ)/(q:ℝ)) * f μ x ∨
      f μ (T b x) = ((p:ℝ)/(q:ℝ))⁻¹ * f μ x := by
  have hc : (p:ℝ)+(q:ℝ)=1 := by exact_mod_cast hpq
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hcomp := (R_preserving 0).quasiMeasurePreserving.ae (density_balanced b μ h2)
  filter_upwards [density_pos 0 p q μ h1,density_neg 0 p q μ h1,hcomp,crease_ae] with x hpos hneg hv hcrease
  have e : T b x = R b (R 0 x) := congrFun (R_comp b).symm x
  rw [e,hv]
  have heq := congrArg (fun t : ℝ => t * f μ x) hc
  rcases lt_or_gt_of_ne hcrease with hn|hp0
  · left
    have hh := hneg hn
    rw [div_mul_eq_mul_div,eq_div_iff hq'.ne']
    nlinarith [heq]
  · right
    have hh := hpos hp0
    rw [inv_div,div_mul_eq_mul_div,eq_div_iff hp'.ne']
    nlinarith [heq]

theorem zero_density (b : C) (hb : addOrderOf (b+b)=0) (p q : ℝ≥0) (hpq : p+q=1)
    (hp : 0<p) (hq : 0<q) (hne : p≠q) (μ : Measure C) [IsFiniteMeasure μ]
    (h1 : P 0 p q μ=μ) (h2 : P b (1/2) (1/2) μ=μ) : f μ =ᵐ[σ] 0 := by
  let c : ℝ := (p:ℝ)/(q:ℝ)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hc : 0<c := div_pos hp' hq'
  have hc1 : c≠1 := by
    intro eq
    apply hne
    exact_mod_cast (div_eq_one_iff_eq hq'.ne').mp eq
  have hrot := density_rotation b p q hpq hp hq μ h1 h2
  have hcanti : ∀ᵐ x ∂σ, cop c (f μ (T b x)) = -cop c (f μ x) := by
    filter_upwards [hrot] with x hx
    rcases hx with hx|hx <;> rw [hx]
    · exact (phase_mul c (f μ x) hc hc1).1
    · exact (phase_div c (f μ x) hc hc1).1
  have hsanti : ∀ᵐ x ∂σ, sip c (f μ (T b x)) = -sip c (f μ x) := by
    filter_upwards [hrot] with x hx
    rcases hx with hx|hx <;> rw [hx]
    · exact (phase_mul c (f μ x) hc hc1).2
    · exact (phase_div c (f μ x) hc hc1).2
  have hco := anti_zero b hb (cop c ∘ f μ) ((cop_meas c).comp (f_meas μ)) hcanti
  have hsi := anti_zero b hb (sip c ∘ f μ) ((sip_meas c).comp (f_meas μ)) hsanti
  filter_upwards [hco,hsi] with x hx hy
  change cop c (f μ x)=0 at hx
  change sip c (f μ x)=0 at hy
  change f μ x=0
  by_contra hn
  simp only [cop,sip,if_neg hn] at hx hy
  have e := Real.sin_sq_add_cos_sq (Real.pi * Real.log (f μ x) / Real.log c)
  rw [hx,hy] at e
  norm_num at e

theorem pure_singular (b : C) (hb : addOrderOf (b+b)=0) (p q : ℝ≥0) (hpq : p+q=1)
    (hp : 0<p) (hq : 0<q) (hne : p≠q) (μ : Measure C) [IsFiniteMeasure μ]
    (h1 : P 0 p q μ=μ) (h2 : P b (1/2) (1/2) μ=μ) : μ ⟂ₘ σ := by
  have hz := zero_density b hb p q hpq hp hq hne μ h1 h2
  apply (Measure.rnDeriv_eq_zero μ σ).mp
  filter_upwards [hz,Measure.rnDeriv_ne_top μ σ] with x hx ht
  change (μ.rnDeriv σ x).toReal=0 at hx
  exact ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right ht
end BCD
