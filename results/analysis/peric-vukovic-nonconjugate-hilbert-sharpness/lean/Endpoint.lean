import EndpointShift
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

noncomputable def len (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def lenE (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (len n)
noncomputable def window (p : ℝ) (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Set.Icc 0 (len n)).indicator (fun _ => (lenE n)^(-p⁻¹))
theorem len_pos (n : ℕ) : 0<len n := by unfold len; positivity
theorem lenE_ne_zero (n : ℕ) : lenE n ≠ 0 := by simp [lenE,(len_pos n).not_ge]
theorem lenE_ne_top (n : ℕ) : lenE n ≠ ∞ := by simp [lenE]
theorem window_unit (p : ℝ) (hp : 0<p) (n : ℕ) : Unit volume p (window p n) := by
  refine ⟨(measurable_const.indicator measurableSet_Icc).aemeasurable,?_⟩
  have hh (t : ℝ) : (window p n t)^p =
      (Set.Icc 0 (len n)).indicator (fun _ => (lenE n)⁻¹) t := by
    unfold window
    by_cases ht : t∈Set.Icc 0 (len n)
    · rw [indicator_of_mem ht,indicator_of_mem ht,← ENNReal.rpow_mul,
        show -p⁻¹*p= -1 by rw [neg_mul,inv_mul_cancel₀ hp.ne'],ENNReal.rpow_neg,ENNReal.rpow_one]
    · simp [ht,ENNReal.zero_rpow_of_pos hp]
  unfold lp
  simp_rw [hh]
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,sub_zero,
    show ENNReal.ofReal (len n) = lenE n by rfl,ENNReal.inv_mul_cancel (lenE_ne_zero n) (lenE_ne_top n),
    ENNReal.one_rpow]

theorem overlap_window {p q : ℝ} (hpq : p.HolderConjugate q) (n : ℕ) (t : ℝ) :
    (∫⁻ v, window p n (v-t)*window q n v) = ENNReal.ofReal (1-|t|/len n) := by
  have hrel := (Real.holderConjugate_iff.mp hpq).2
  have hc : (lenE n)^(-p⁻¹)*(lenE n)^(-q⁻¹) = (lenE n)⁻¹ := by
    rw [← ENNReal.rpow_add _ _ (lenE_ne_zero n) (lenE_ne_top n),
      show -p⁻¹ + -q⁻¹ = -1 by linarith, ENNReal.rpow_neg, ENNReal.rpow_one]
  let S := Set.Icc (max 0 t) (min (len n) (t+len n))
  have hs (v : ℝ) : v∈S ↔ v-t∈Set.Icc 0 (len n) ∧ v∈Set.Icc 0 (len n) := by
    change max 0 t≤v ∧ v≤min (len n) (t+len n) ↔ _
    simp only [max_le_iff,le_min_iff,Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact ⟨⟨by linarith,by linarith⟩,⟨h1,h3⟩⟩
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact ⟨⟨h3,by linarith⟩,⟨h4,by linarith⟩⟩
  have hpoint (v : ℝ) : window p n (v-t)*window q n v =
      S.indicator (fun _ => (lenE n)⁻¹) v := by
    by_cases h1 : v-t∈Set.Icc 0 (len n)
    · by_cases h2 : v∈Set.Icc 0 (len n)
      · rw [indicator_of_mem ((hs v).2 ⟨h1,h2⟩),window,indicator_of_mem h1,window,indicator_of_mem h2,hc]
      · rw [indicator_of_notMem (fun h => h2 ((hs v).1 h).2),window,indicator_of_mem h1,window,indicator_of_notMem h2,mul_zero]
    · rw [indicator_of_notMem (fun h => h1 ((hs v).1 h).1),window,indicator_of_notMem h1,zero_mul]
  simp_rw [hpoint]
  have hme : MeasurableSet S := measurableSet_Icc
  rw [lintegral_indicator_const hme]
  change (lenE n)⁻¹ * volume (Set.Icc (max 0 t) (min (len n) (t+len n))) = _
  rw [Real.volume_Icc]
  have hl := len_pos n
  have hlen : min (len n) (t+len n)-max 0 t = len n-|t| := by
    rcases le_total 0 t with ht | ht
    · rw [min_eq_left (by linarith),max_eq_right ht,abs_of_nonneg ht]
    · rw [min_eq_right (by linarith),max_eq_left ht,abs_of_nonpos ht]
      ring
  rw [hlen,lenE,← ENNReal.ofReal_inv_of_pos hl,← ENNReal.ofReal_mul (inv_nonneg.mpr hl.le)]
  congr 1
  field_simp

theorem tri_window {p q : ℝ} (hpq : p.HolderConjugate q)
    {k : ℝ → ℝ≥0∞} (hk : AEMeasurable k volume) (n : ℕ) :
    tri k (window p n) (window q n) = ∫⁻ t, k t*ENNReal.ofReal (1-|t|/len n) := by
  rw [tri_shift hk (window_unit p hpq.pos n).1 (window_unit q hpq.symm.pos n).1]
  simp_rw [overlap_window hpq]

theorem window_factor_limit (t : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (1-|t|/len n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 / len n) atTop (𝓝 (0:ℝ)) := by
    simpa [len] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hdiv : Tendsto (fun n : ℕ => |t|/len n) atTop (𝓝 (0:ℝ)) := by
    have hh := (tendsto_const_nhds (x:=|t|)).mul h0
    simpa [div_eq_mul_inv] using hh
  have hsub := (tendsto_const_nhds (x:=(1:ℝ))).sub hdiv
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  simpa [Function.comp_def] using hh

theorem endpoint_windows_limit {p q : ℝ} (hpq : p.HolderConjugate q)
    {k : ℝ → ℝ≥0∞} (hk : Good volume 1 k) :
    Tendsto (fun n : ℕ => tri k (window p n) (window q n)) atTop (𝓝 (lp volume 1 k)) := by
  simp_rw [tri_window hpq hk.1]
  unfold lp
  simp only [inv_one,ENNReal.rpow_one]
  apply tendsto_lintegral_of_dominated_convergence' k
  · intro n
    exact hk.1.mul ((ENNReal.continuous_ofReal.comp
      ((continuous_const.sub (continuous_abs.div_const (len n))))).measurable.aemeasurable)
  · intro n
    apply ae_of_all
    intro t
    have hle : ENNReal.ofReal (1-|t|/len n) ≤ 1 := by
      have hh := ENNReal.ofReal_le_ofReal (show 1-|t|/len n ≤ 1 from sub_le_self _ (div_nonneg (abs_nonneg _) (len_pos n).le))
      simpa using hh
    change k t * ENNReal.ofReal (1-|t|/len n) ≤ k t
    calc
      _ ≤ k t*1 := by gcongr
      _ = _ := mul_one _
  · simpa only [ENNReal.rpow_one] using (lp_int_finite (by norm_num : (0:ℝ)<1) hk)
  · filter_upwards [finite_ae (by norm_num : (0:ℝ)<1) hk] with t ht
    have hh := ENNReal.Tendsto.const_mul (window_factor_limit t) (Or.inr ht)
    simpa using hh

theorem conjugate_endpoint {p q : ℝ} (hpq : p.HolderConjugate q)
    {k : ℝ → ℝ≥0∞} (hk : Good volume 1 k) :
    best p q k = lp volume 1 k ∧
      Tendsto (fun n : ℕ => tri k (window p n) (window q n)) atTop (𝓝 (lp volume 1 k)) := by
  have ht := endpoint_windows_limit hpq hk
  refine ⟨le_antisymm ?_ ?_,ht⟩
  · apply sSup_le
    rintro z ⟨f,g,hf,hg,rfl⟩
    exact endpoint_bound hpq hk.1 hf hg
  · exact le_of_tendsto ht (Eventually.of_forall fun n =>
      tri_le_best (window_unit p hpq.pos n) (window_unit q hpq.symm.pos n))

end PV
