import Growth
import GaussianTail
import Mathlib.Analysis.PSeries
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ)
def p (k:ℕ) : ℝ := μ.real {ω | Blocks.a k<S X k ω}
lemma p_tail (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) {k:ℕ} (hk:0 < k) :
    p (μ:=μ) X k=Q (Blocks.a k/Real.sqrt (k:ℝ)) :=
  tail_law (S_meas X hm k) hk (S_law X hm hi hl k) _
lemma p_pos (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) {k:ℕ} (hk:0 < k) :
    0<p (μ:=μ) X k := by rw [p_tail X hm hi hl hk]; exact Q_pos _
lemma p_lower (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᶠ k:ℕ in atTop, c*(k:ℝ)^(-(1/4):ℝ)≤p (μ:=μ) X k := by
  filter_upwards [Blocks.llog_small, eventually_gt_atTop 0] with k hs hk
  have hp : 0<Real.sqrt (k:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [p_tail X hm hi hl hk]
  have H : Blocks.a k/Real.sqrt (k:ℝ)≤3*Real.sqrt (Blocks.llog k) := by
    rw [←Blocks.g_norm hk]
    exact div_le_div_of_nonneg_right (Blocks.a_le_g k) hp.le
  have G := lower_gauss (3*Real.sqrt (Blocks.llog k)) (by positivity)
  have hsq := Real.sq_sqrt (show 0≤Blocks.llog k by linarith [Blocks.llog_ge k])
  have E : (3*Real.sqrt (Blocks.llog k)+1)^2/2≤9*Blocks.llog k+1 := by
    nlinarith [sq_nonneg (3*Real.sqrt (Blocks.llog k)-1)]
  have J : (k:ℝ)^(-(1/4):ℝ)≤Real.exp (-(3*Real.sqrt (Blocks.llog k)+1)^2/2) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hk)]
    exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left J c_pos.le).trans (G.trans (Q_anti H))
lemma inverse_bound (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᶠ k:ℕ in atTop, (p (μ:=μ) X k)⁻¹≤c⁻¹*(k:ℝ)^(1/4:ℝ) := by
  filter_upwards [p_lower X hm hi hl,eventually_gt_atTop 0] with k hk hk0
  have E := (inv_le_inv₀ (p_pos X hm hi hl hk0)
    (mul_pos c_pos (Real.rpow_pos_of_pos (by exact_mod_cast hk0) _))).mpr hk
  rwa [mul_inv_rev,←Real.rpow_neg (Nat.cast_nonneg k),neg_neg,mul_comm] at E
lemma prob_sums (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    Summable (fun k:ℕ=>1/((k:ℝ)^2*p (μ:=μ) X k)) ∧
    Summable (fun k:ℕ=>Real.log (k:ℝ)/((k:ℝ)^(3/2:ℝ)*p (μ:=μ) X k)) := by
  have H1 : Summable (fun k:ℕ=>c⁻¹*((k:ℝ)^(7/4:ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  have H2 : Summable (fun k:ℕ=>(8*c⁻¹)*((k:ℝ)^(9/8:ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  constructor
  · apply Summable.of_norm_bounded_eventually H1
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [inverse_bound X hm hi hl,eventually_gt_atTop 0] with k hk hk0
    have hp : 0<(k:ℝ) := by exact_mod_cast hk0
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [p_pos X hm hi hl hk0]),one_div,mul_inv_rev]
    calc (p (μ:=μ) X k)⁻¹*((k:ℝ)^2)⁻¹ ≤ (c⁻¹*(k:ℝ)^(1/4:ℝ))*((k:ℝ)^2)⁻¹ :=
      mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by
        rw [mul_assoc,←Real.rpow_natCast,←Real.rpow_neg hp.le,←Real.rpow_add hp]
        norm_num
        exact Or.inl (Real.rpow_neg hp.le _)
  · apply Summable.of_norm_bounded_eventually H2
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [inverse_bound X hm hi hl,eventually_gt_atTop 0] with k hk hk0
    have hp : 0<(k:ℝ) := by exact_mod_cast hk0
    have hp1 : 1≤(k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hlog := Real.log_nonneg hp1
    have HL := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/8)
    simp only [div_eq_mul_inv] at HL
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [p_pos X hm hi hl hk0]),div_eq_mul_inv,mul_inv_rev]
    calc Real.log (k:ℝ)*((p (μ:=μ) X k)⁻¹*((k:ℝ)^(3/2:ℝ))⁻¹)
        ≤ (((k:ℝ)^(1/8:ℝ))*8)*((c⁻¹*(k:ℝ)^(1/4:ℝ))*((k:ℝ)^(3/2:ℝ))⁻¹) := by
          apply mul_le_mul (by simpa using HL) (mul_le_mul_of_nonneg_right hk (by positivity))
            (by positivity [p_pos X hm hi hl hk0]) (by positivity)
      _ = _ := by
        rw [←Real.rpow_neg hp.le,←Real.rpow_neg hp.le]
        calc _ = (8*c⁻¹)*(((k:ℝ)^(1/8:ℝ))*((k:ℝ)^(1/4:ℝ))*((k:ℝ)^(-(3/2):ℝ))) := by ring
          _ = _ := by rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
end CFR
