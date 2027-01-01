import Profile
import Radial
import Scalar
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma radial_power_primitive {a R:ℝ} (ha:0<a) (hR:0<R) :
    lineMass (fun x=>x^(a-1)) (Ioo 0 R)=ENNReal.ofReal (R^a/a) := by
  have hia: IntegrableOn (fun x:ℝ=>x^(a-1)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  unfold lineMass
  rw [←ofReal_integral_eq_lintegral_ofReal hia ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Filter.Eventually.of_forall fun x hx=>Real.rpow_nonneg hx.1.le _))]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith : -1<a-1)),show a-1+1=a by ring,Real.zero_rpow ha.ne',sub_zero]

lemma measurable_ray {D:Set Point} (hD:MeasurableSet D) (t:ℝ) : MeasurableSet (ray D t) := by
  change MeasurableSet (Ioi 0 ∩ (fun x:ℝ=>(x,t*x)) ⁻¹' D)
  exact measurableSet_Ioi.inter ((measurable_id.prodMk (measurable_const.mul measurable_id)) hD)

lemma ray_power_integral {D:Set Point} (hD:BoundedDomain D) {a t:ℝ} (ha:0<a) (ht:0<t) :
    lineMass (fun x=>x^(a-1)) (ray D t)=ENNReal.ofReal ((rho D t)^a/a) := by
  have hlo:=lineMass_mono_set (fun x:ℝ=>x^(a-1)) (ray_lower hD ht)
  have hhi:=lineMass_mono_set (fun x:ℝ=>x^(a-1)) (ray_upper hD t)
  have hr:=rho_pos hD ht
  rw [radial_power_primitive ha hr] at hlo
  have he:lineMass (fun x:ℝ=>x^(a-1)) (Ioc 0 (rho D t))=ENNReal.ofReal ((rho D t)^a/a) := by
    rw [←radial_power_primitive ha hr]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  exact le_antisymm (hhi.trans_eq he) hlo

lemma indicator_ray_integral {D:Set Point} (hD:BoundedDomain D) {w:Point→ℝ} {a t:ℝ}
    (ha:0<a) (ht:0<t) (hh:Homogeneous w (a-2)) (hw:∀ z∈Q,0≤w z) :
    (∫⁻ x in Ioi 0, D.indicator (fun z=>ENNReal.ofReal (w z)) (x,t*x) * ENNReal.ofReal x) =
      ENNReal.ofReal (w (1,t)*(rho D t)^a/a) := by
  classical
  have hQ:(1,t)∈Q:=⟨by norm_num,ht⟩
  have he: (∫⁻ x in Ioi (0:ℝ), D.indicator (fun z=>ENNReal.ofReal (w z)) (x,t*x) * ENNReal.ofReal x) =
      ∫⁻ x in Ioi (0:ℝ), (ray D t).indicator (fun x=>ENNReal.ofReal (w (1,t)*x^(a-1))) x := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx':0<x:=hx
    dsimp only
    by_cases h:(x,t*x)∈D
    · have hR:x∈ray D t:=⟨hx',h⟩
      rw [Set.indicator_of_mem h,Set.indicator_of_mem hR]
      have H:=hh x hx' (1,t) hQ
      simp only [mul_one] at H
      rw [mul_comm x t] at H
      rw [H,←ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx'.le _) (hw _ hQ))]
      congr 1
      calc
        x^(a-2)*w (1,t)*x = w (1,t)*(x^(a-2)*x^ (1:ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [←Real.rpow_add hx',show a-2+1=a-1 by ring]
    · have hn:x∉ray D t:=fun hm=>h hm.2
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem hn,zero_mul]
  rw [he,lintegral_indicator (measurable_ray hD.1 t),Measure.restrict_restrict (measurable_ray hD.1 t),
    inter_eq_left.mpr (fun x hx=>hx.1)]
  change lineMass (fun x=>w (1,t)*x^(a-1)) (ray D t)=_
  rw [lineMass_mul _ (hw _ hQ),ray_power_integral hD ha ht,←ENNReal.ofReal_mul (hw _ hQ)]
  congr 1; ring

lemma homogeneous_mass_radial {D:Set Point} (hD:BoundedDomain D) {w:Point→ℝ} {a:ℝ}
    (ha:0<a) (hh:Homogeneous w (a-2)) (hm:Measurable w) (hw:∀ z∈Q,0≤w z) :
    mass w D = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (w (1,t)*(rho D t)^a/a) := by
  classical
  have hF:Measurable (D.indicator (fun z=>ENNReal.ofReal (w z))) := hm.ennreal_ofReal.indicator hD.1
  have he:(∫⁻ z in Q,D.indicator (fun z=>ENNReal.ofReal (w z)) z)=mass w D := by
    rw [lintegral_indicator hD.1,Measure.restrict_restrict hD.1,inter_eq_left.mpr hD.2.1]
    rfl
  rw [←he,quadrant_radial _ hF]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact indicator_ray_integral hD ha ht hh hw

/-- The transformed weight and the powered radial boundary, as in the
original note's application of the quasi-concave criterion. -/
def transformed (w:Point→ℝ) (a b:ℝ) (z:ℝ) : ℝ :=
  w (1,z^(-1/b))/(a*b)*z^(-1/b-1)
def poweredProfile (D:Set Point) (b:ℝ) (z:ℝ) : ℝ := (rho D (z^(-1/b)))^b

def weightedLine (W h:ℝ→ℝ) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal ((h z)^r*W z)

/-- Both substitutions, with arbitrary positive a,b. -/
theorem mass_transformed {D:Set Point} (hD:BoundedDomain D) {w:Point→ℝ} {a b:ℝ}
    (ha:0<a) (hb:0<b) (hh:Homogeneous w (a-2)) (hm:Measurable w) (hw:∀ z∈Q,0≤w z) :
    mass w D = weightedLine (transformed w a b) (poweredProfile D b) (a/b) := by
  rw [homogeneous_mass_radial hD ha hh hm hw,ray_inverse _ hb]
  unfold weightedLine
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz':0<z:=hz
  have ht:0<z^(-1/b):=Real.rpow_pos_of_pos hz' _
  have hQ:(1,z^(-1/b))∈Q:=⟨by norm_num,ht⟩
  dsimp only
  rw [←ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hw _ hQ) (Real.rpow_nonneg (rho_pos hD ht).le _)) ha.le)]
  unfold transformed poweredProfile
  rw [←Real.rpow_mul (rho_pos hD ht).le,show b*(a/b)=a by field_simp [hb.ne']]
  congr 1
  field_simp [ha.ne',hb.ne']

end
end Barza
