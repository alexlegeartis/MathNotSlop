import Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
def Q (x:ℝ) : ℝ := (gaussianReal 0 1).real (Ioi x)
def c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
lemma c_pos : 0<c := by unfold c; positivity
lemma Q_anti : Antitone Q := by intro x y h; exact measureReal_mono (Ioi_subset_Ioi h)
lemma lower_gauss (x:ℝ) (hx:0≤x) :
    c*Real.exp (-(x+1)^2/2)≤Q x := by
  let C := c*Real.exp (-(x+1)^2/2)
  have hc : 0≤C := mul_nonneg c_pos.le (Real.exp_pos _).le
  have int1 : IntegrableOn (fun _ : ℝ => C) (Ioc x (x+1)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have int2 : IntegrableOn (gaussianPDFReal 0 1) (Ioc x (x+1)) volume :=
    (integrable_gaussianPDFReal _ _).integrableOn
  have H := integral_mono_ae int1 int2 (show (fun _ : ℝ=>C) ≤ᵐ[volume.restrict (Ioc x (x+1))] gaussianPDFReal 0 1 from by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    have H1 : 0≤y := hx.trans hy.1.le
    have H2 : y^2≤(x+1)^2 := by nlinarith [hy.2]
    simp only [C,c,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have J : (∫ _ : ℝ in Ioc x (x+1),C)=C := by
    rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul]
    ring
  rw [J] at H
  have I : 0≤∫ y in Ioc x (x+1),gaussianPDFReal 0 1 y := hc.trans H
  have E : (gaussianReal 0 1).real (Ioc x (x+1))=∫ y in Ioc x (x+1),gaussianPDFReal 0 1 y := by
    rw [Measure.real_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0)≠0),
      ENNReal.toReal_ofReal I]
  rw [←E] at H
  exact H.trans (measureReal_mono Ioc_subset_Ioi_self)
lemma Q_pos (x:ℝ) : 0<Q x := by
  let y:=max x 0
  have H := lower_gauss y (le_max_right _ _)
  have J : 0<c*Real.exp (-(y+1)^2/2) := mul_pos c_pos (Real.exp_pos _)
  exact (J.trans_le H).trans_le (Q_anti (le_max_left _ _))
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma norm_law {Y:Ω→ℝ} (hm:Measurable Y) {v:ℕ} (hv:0<v)
    (hl:μ.map Y=gaussianReal 0 (v:ℝ≥0)) :
    μ.map (fun ω=>Y ω/Real.sqrt (v:ℝ))=gaussianReal 0 1 := by
  have E : (fun ω=>Y ω/Real.sqrt (v:ℝ))=(fun x:ℝ=>x/Real.sqrt (v:ℝ))∘Y := rfl
  rw [E,←Measure.map_map (by fun_prop) hm,hl,gaussianReal_map_div_const]
  have V : NNReal.mk ((Real.sqrt (v:ℝ))^2) (sq_nonneg _)=(v:ℝ≥0) := by
    apply NNReal.coe_injective
    change (Real.sqrt (v:ℝ))^2=(v:ℝ)
    exact Real.sq_sqrt (Nat.cast_nonneg v)
  rw [V,div_self (show (v:ℝ≥0)≠0 by exact_mod_cast hv.ne'),zero_div]
lemma tail_law {Y:Ω→ℝ} (hm:Measurable Y) {v:ℕ} (hv:0<v)
    (hl:μ.map Y=gaussianReal 0 (v:ℝ≥0)) (x:ℝ) :
    μ.real {ω | x<Y ω}=Q (x/Real.sqrt (v:ℝ)) := by
  have hp : 0<Real.sqrt (v:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  unfold Q Measure.real
  rw [←norm_law hm hv hl,Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have H : (fun ω=>Y ω/Real.sqrt (v:ℝ)) ⁻¹' Ioi (x/Real.sqrt (v:ℝ)) = {ω | x<Y ω} := by
    ext ω
    simp only [mem_preimage,mem_Ioi,mem_setOf_eq]
    exact div_lt_div_iff_of_pos_right hp
  rw [H]
lemma upper_gauss {Y:Ω→ℝ} (hm:Measurable Y) {v:ℕ} (hv:0<v)
    (hl:μ.map Y=gaussianReal 0 (v:ℝ≥0)) {x:ℝ} (hx:0≤x) :
    μ.real {ω | x<Y ω}≤Real.exp (-(x^2)/(2*(v:ℝ))) := by
  let t:=x/(v:ℝ)
  have hp : 0<(v:ℝ) := by exact_mod_cast hv
  have ht : 0≤t := div_nonneg hx hp.le
  have hi : Integrable (fun ω=>Real.exp (t*Y ω)) μ := by
    rw [←mgf_pos_iff,mgf_gaussianReal hl]; positivity
  have H:=measure_ge_le_exp_mul_mgf (X:=Y) (μ:=μ) x ht hi
  rw [mgf_gaussianReal hl,←Real.exp_add] at H
  push_cast at H
  have E : -t*x+((0:ℝ)*t+(v:ℝ)*t^2/2)=-(x^2)/(2*(v:ℝ)) := by
    simp only [zero_mul,zero_add]
    dsimp [t]
    field_simp [hp.ne'] <;> ring_nf
  rw [E] at H
  have sub : {ω:Ω|x<Y ω}⊆{ω|x≤Y ω} := fun ω h => (show x<Y ω from h).le
  exact (measureReal_mono sub).trans H
end CFR
