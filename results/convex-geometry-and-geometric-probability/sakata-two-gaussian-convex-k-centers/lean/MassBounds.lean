import MassTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

lemma mass_pos {ρ:ℝ} (hρ:0<ρ) : 0<mass ρ := by rw [mass_scale ρ hρ]; exact mul_pos hρ unitMass_pos
lemma G_integrable {ρ:ℝ} (hρ:0<ρ) : Integrable (G ρ) := by
  have h : 0 < 1/(2*ρ^2) := by positivity
  convert integrable_exp_neg_mul_sq h using 1
  ext t; unfold G; congr 1; ring
lemma G_shift_integrable {ρ:ℝ} (hρ:0<ρ) (s:ℝ) : Integrable (fun t:ℝ=>G ρ (s-t)) := by
  exact (integrable_comp_sub_left (G ρ) s).mpr (G_integrable hρ)
lemma G_shift_full {ρ:ℝ} (s:ℝ) : (∫ t:ℝ,G ρ (s-t))=mass ρ := by
  unfold mass
  exact integral_sub_left_eq_self (G ρ) volume s
lemma mi_int (ρ A:ℝ) : IntegrableOn (G ρ) (Icc (-A) A) := (G_cont ρ).continuousOn.integrableOn_compact isCompact_Icc
lemma mi_nonneg (ρ A:ℝ) : 0≤massInterval ρ A := integral_nonneg fun t=>(G_pos _ _).le
lemma mi_mono (ρ:ℝ) {a b:ℝ} (hab:a≤b) : massInterval ρ a≤massInterval ρ b := by
  apply setIntegral_mono_set (mi_int ρ b) (ae_of_all _ fun t=>(G_pos _ _).le)
  exact Eventually.of_forall (Icc_subset_Icc (neg_le_neg hab) hab)
lemma mi_le_mass {ρ:ℝ} (hρ:0<ρ) (A:ℝ) : massInterval ρ A≤mass ρ :=
  setIntegral_le_integral (G_integrable hρ) (ae_of_all _ fun t=>(G_pos _ _).le)
lemma mi_const {A:ℝ} (hA:0≤A) (c:ℝ) : (∫ _t in Icc (-A) A,c)=2*A*c := by
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
  ring
lemma mi_upper (ρ:ℝ) {A:ℝ} (hA:0≤A) : massInterval ρ A≤2*A := by
  calc
    massInterval ρ A ≤ ∫ t in Icc (-A) A,(1:ℝ) :=
      setIntegral_mono_on (mi_int ρ A) (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc (fun t ht=>G_le ρ t)
    _=2*A := by rw [mi_const hA,mul_one]
lemma mi_lower (ρ:ℝ) {A:ℝ} (hA:0≤A) : 2*A*G ρ A≤massInterval ρ A := by
  rw [← mi_const hA]
  exact setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) (mi_int ρ A) measurableSet_Icc
    (fun t ht=>G_anti (by rw [abs_of_nonneg hA]; exact abs_le.mpr ht))
lemma mi_pos (ρ:ℝ) {A:ℝ} (hA:0<A) : 0<massInterval ρ A :=
  lt_of_lt_of_le (by exact mul_pos (by positivity) (G_pos ρ A)) (mi_lower ρ hA.le)

lemma mi_cont_on (ρ:ℝ) : ContinuousOn (massInterval ρ) (Ici 0) := by
  let H : ℝ→ℝ := fun x=>∫ t in (0:ℝ)..x,G ρ t
  have hH : Continuous H := intervalIntegral.continuous_primitive (μ:=volume) (fun a b=>(G_cont ρ).intervalIntegrable a b) 0
  apply ((hH.sub (hH.comp continuous_neg)).continuousOn).congr
  intro a ha
  unfold massInterval H
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self ha)]
  change (∫ t in (-a)..a,G ρ t)=(∫ t in (0:ℝ)..a,G ρ t)-(∫ t in (0:ℝ)..(-a),G ρ t)
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((G_cont ρ).intervalIntegrable (-a) 0) ((G_cont ρ).intervalIntegrable 0 a),intervalIntegral.integral_symm (μ:=volume) (f:=G ρ) (a:=0) (b:= -a)]

lemma gauss_tail_bound {ρ e:ℝ} (hρ:0<ρ) (he:0<e) : G ρ e / mass ρ ≤ 2*ρ/(e^2*mass 1) := by
  rw [mass_scale ρ hρ,G,neg_div,exp_neg]
  have h1:0<e^2/(2*ρ^2) := by positivity
  have h2 : e^2/(2*ρ^2) ≤ exp (e^2/(2*ρ^2)) := by linarith [Real.add_one_le_exp (e^2/(2*ρ^2))]
  have H := inv_anti₀ h1 h2
  calc
    (exp (e^2/(2*ρ^2)))⁻¹/(ρ*mass 1) ≤ (e^2/(2*ρ^2))⁻¹/(ρ*mass 1) := div_le_div_of_nonneg_right H (mul_nonneg hρ.le unitMass_pos.le)
    _=2*ρ/(e^2*mass 1) := by field_simp [hρ.ne',he.ne',unitMass_pos.ne'] <;> ring
end
end Sakata
