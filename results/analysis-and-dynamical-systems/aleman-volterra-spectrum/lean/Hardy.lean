import Boundary
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal Classical
namespace AV

def arcμ := volume.restrict arc
def C0 := Ctail+12
def expCore (B : ℝ) (j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (J j).indicator (fun _ => ENNReal.ofReal (Real.exp (B*n j))) t

theorem expCore_meas (B : ℝ) (j : ℕ) : Measurable (expCore B j) :=
  measurable_const.indicator measurableSet_Ioo

theorem exp_envelope {B r t : ℝ} (hB : 0≤B) (hr : 0≤r) (h1 : r≤1) (ht : t∈arc) :
    ENNReal.ofReal (Real.exp (B*‖symbol (sample r t)‖)) ≤
      ENNReal.ofReal (Real.exp (B*C0)) * (1+∑' j, expCore B j t) := by
  by_cases h : ∃ j, t∈J j
  · obtain ⟨j,hj⟩ := h
    have hh := norm_bound_core j hr h1 ht hj
    have h' : B*‖symbol (sample r t)‖ ≤ B*C0+B*n j := by
      have h'' : ‖symbol (sample r t)‖≤C0+n j := by unfold C0; linarith
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h'' hB
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h')).trans ?_
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply mul_le_mul_right
    have hsum : expCore B j t ≤ ∑' i, expCore B i t := ENNReal.le_tsum j
    rw [expCore,indicator_of_mem hj] at hsum
    exact hsum.trans (le_add_self)
  · have hh := norm_bound_noncore hr h1 ht (by simpa only [not_exists] using h)
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hB))).trans ?_
    exact le_mul_of_one_le_right' (by simp)

theorem volume_J (j : ℕ) : volume (J j) = ENNReal.ofReal (2*δ j) := by
  unfold J; rw [Real.volume_Ioo]; congr 1; ring

theorem exp_integral_bound (B : ℝ) (hB : 0≤B) :
    ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ r∈Icc (0:ℝ) 1,
      (∫⁻ t, ENNReal.ofReal (Real.exp (B*‖symbol (sample r t)‖)) ∂arcμ) ≤ C := by
  let v : ℝ := ∑' j, 2*(δ j * Real.exp (B*n j))
  have hs : Summable (fun j => 2*(δ j * Real.exp (B*n j))) :=
    (summable_exp_height B).mul_left 2
  have hv : 0≤v := tsum_nonneg fun j => mul_nonneg (by norm_num) (mul_nonneg (δ_pos j).le (Real.exp_pos _).le)
  refine ⟨ENNReal.ofReal (Real.exp (B*C0))*(volume arc + ENNReal.ofReal v),?_,?_⟩
  · have ha : volume arc ≠ ∞ := by unfold arc; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ha,ENNReal.ofReal_ne_top⟩)
  intro r hr
  have hm : Measurable (fun t => ∑' j, expCore B j t) := Measurable.tsum (expCore_meas B)
  have he : ∫⁻ t, ENNReal.ofReal (Real.exp (B*‖symbol (sample r t)‖)) ∂arcμ ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (B*C0))*(1+∑' j,expCore B j t) ∂arcμ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet arc from measurableSet_Icc)] with t ht
    exact exp_envelope hB hr.1 hr.2 ht
  refine he.trans ?_
  have hm1 : Measurable (fun t : ℝ => (1:ℝ≥0∞)+∑' j,expCore B j t) := measurable_const.add hm
  rw [lintegral_const_mul _ hm1,
    lintegral_add_left (f:=fun _ : ℝ => (1:ℝ≥0∞)) measurable_const,
    lintegral_one,show arcμ univ=volume arc by simp [arcμ],lintegral_tsum (fun j => (expCore_meas B j).aemeasurable)]
  apply mul_le_mul_right
  apply add_le_add_right
  dsimp [v]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by norm_num) (mul_nonneg (δ_pos j).le (Real.exp_pos _).le)) hs]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold expCore
  rw [lintegral_indicator_const (show MeasurableSet (J j) from measurableSet_Ioo)]
  have hμ : arcμ (J j)≤volume (J j) := (Measure.restrict_le_self (μ:=volume) (s:=arc)) (J j)
  rw [volume_J] at hμ
  calc ENNReal.ofReal (Real.exp (B*n j))*arcμ (J j) ≤
        ENNReal.ofReal (Real.exp (B*n j))*ENNReal.ofReal (2*δ j) := mul_le_mul_right hμ _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring

def Hardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∃ C : ℝ≥0∞, C≠∞ ∧
    ∀ r∈Ioo (0:ℝ) 1, (∫⁻ t, ENNReal.ofReal (‖f (sample r t)‖ ^ p) ∂arcμ)≤C

theorem exp_Hardy {p : ℝ} (hp : 0<p) (c : ℂ) :
    Hardy p (fun z => Complex.exp (c*symbol z)) := by
  refine ⟨((differentiableOn_const c).mul symbol_diff).cexp,?_⟩
  obtain ⟨C,hC,h⟩ := exp_integral_bound (p*‖c‖) (by positivity)
  refine ⟨C,hC,fun r hr => ?_⟩
  refine (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)).trans (h r ⟨hr.1.le,hr.2.le⟩)
  have hn := Complex.norm_exp_le_exp_norm (c*symbol (sample r t))
  rw [norm_mul] at hn
  refine (Real.rpow_le_rpow (norm_nonneg _) hn hp.le).trans ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  exact le_of_eq (by congr 1; ring)

theorem symbol_Hardy2 : Hardy 2 symbol := by
  refine ⟨symbol_diff,?_⟩
  obtain ⟨C,hC,h⟩ := exp_integral_bound 2 (by norm_num)
  refine ⟨C,hC,fun r hr => ?_⟩
  refine (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)).trans (h r ⟨hr.1.le,hr.2.le⟩)
  rw [Real.rpow_two]
  rw [show (2:ℝ)*‖symbol (sample r t)‖=‖symbol (sample r t)‖+‖symbol (sample r t)‖ by ring,Real.exp_add,pow_two]
  have hb : ‖symbol (sample r t)‖≤Real.exp ‖symbol (sample r t)‖ := by linarith [Real.add_one_le_exp ‖symbol (sample r t)‖]
  exact mul_le_mul hb hb (norm_nonneg _) (Real.exp_pos _).le

end AV
