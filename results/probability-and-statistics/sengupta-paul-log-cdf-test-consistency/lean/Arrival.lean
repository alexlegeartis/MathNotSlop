import ExpMoments
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal
namespace SP
noncomputable section
abbrev Ω := ℕ → ℝ
def ν : Measure ℝ := expMeasure 1
instance : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure one_pos
def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

lemma eval_meas (i : ℕ) : Measurable (fun ω : Ω => ω i) := measurable_pi_apply i
lemma eval_law (i : ℕ) : μ.map (fun ω : Ω => ω i) = ν := by
  unfold μ
  exact Measure.infinitePi_map_eval _ _
lemma eval_ind : iIndepFun (fun i (ω : Ω) => ω i) μ := by
  unfold μ
  exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
def gamma (ω : Ω) (n : ℕ) : ℝ := ∑ i ∈ range n, ω i
lemma gamma_succ (ω : Ω) (n : ℕ) : gamma ω (n+1) = gamma ω n + ω n := sum_range_succ ..
lemma gamma_meas (n : ℕ) : Measurable (fun ω : Ω => gamma ω n) := by
  unfold gamma
  exact Finset.measurable_sum _ fun i _ => eval_meas i
lemma gamma_mono {ω : Ω} (h : ∀ i, 0 < ω i) : StrictMono (gamma ω) :=
  strictMono_nat_of_lt_succ fun i => by rw [gamma_succ]; linarith [h i]
lemma gamma_pos {ω : Ω} (h : ∀ i, 0 < ω i) {n : ℕ} (hn : 0 < n) :
    0 < gamma ω n := by
  have H := gamma_mono h hn
  simpa [gamma] using H

lemma ν_Iic {a : ℝ} (ha : 0 ≤ a) : ν (Iic a) = ENNReal.ofReal (1-Real.exp (-a)) := by
  rw [← ofReal_cdf, show ν = expMeasure 1 from rfl, cdf_expMeasure_eq one_pos, if_pos ha, one_mul]

lemma ν_Ioc_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < ν (Ioc a b) := by
  have h : Iic b = Ioc a b ∪ Iic a := by
    ext x; simp only [Set.mem_Iic,Set.mem_union,Set.mem_Ioc]; constructor
    · intro H; rcases le_or_gt x a with h|h
      · exact Or.inr h
      · exact Or.inl ⟨h,H⟩
    · rintro (h|h); exact h.2; exact h.trans hab.le
  have dis : Disjoint (Ioc a b) (Iic a) := Set.disjoint_left.2 fun x hx hy => not_lt_of_ge hy hx.1
  have H : ν (Iic b) = ν (Ioc a b) + ν (Iic a) := by rw [h, measure_union dis measurableSet_Iic]
  by_contra! h0
  rw [le_zero_iff.mp h0, zero_add,ν_Iic (ha.trans hab.le),ν_Iic ha] at H
  have h1 : 0 ≤ 1 - Real.exp (-a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : 0 ≤ 1 - Real.exp (-b) := by
    apply sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have HH := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_ofReal h2,ENNReal.toReal_ofReal h1] at HH
  have Hlt := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  linarith

lemma eval_Ioc (i : ℕ) (a b : ℝ) : μ ((fun ω : Ω => ω i) ⁻¹' Ioc a b) = ν (Ioc a b) := by
  rw [← eval_law i, Measure.map_apply (eval_meas i) measurableSet_Ioc]
lemma eval_pos : ∀ᵐ ω ∂μ, ∀ i, 0 < ω i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  change μ {ω : Ω | ¬ 0 < ω i} = 0
  have h : {ω : Ω | ¬ 0 < ω i} = (fun ω : Ω => ω i) ⁻¹' Iic 0 := by ext x; simp
  rw [h, ← Measure.map_apply (eval_meas i) measurableSet_Iic, eval_law i,ν_Iic le_rfl]
  simp

lemma law_slln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => gamma ω n / n) atTop (𝓝 1) := by
  have H : Integrable (fun ω : Ω => ω 0) μ := by
    have H := exp_integrable
    change Integrable (fun x : ℝ => x) ν at H
    rw [← eval_law 0] at H
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (eval_meas 0).aemeasurable).1 H
  have hmean : ∫ ω : Ω, ω 0 ∂μ = 1 := by
    have H := exp_expectation
    change ∫ x : ℝ, x ∂ν = 1 at H
    rw [← eval_law 0] at H
    rw [integral_map (f := fun x : ℝ => x) (eval_meas 0).aemeasurable measurable_id.aestronglyMeasurable] at H
    exact H
  have D : ∀ i, IdentDistrib (fun ω : Ω => ω i) (fun ω : Ω => ω 0) μ μ :=
    fun i => ⟨(eval_meas i).aemeasurable,(eval_meas 0).aemeasurable, by rw [eval_law i,eval_law 0]⟩
  have HS := strong_law_ae_real (fun i (ω : Ω) => ω i) H (fun i j hij => eval_ind.indepFun hij) D
  rw [hmean] at HS
  exact HS

def uni (ω : Ω) (n j : ℕ) := gamma ω j / gamma ω (n+1)
lemma uni_meas (n j : ℕ) : Measurable (fun ω : Ω => uni ω n j) :=
  (gamma_meas j).div (gamma_meas (n+1))
lemma uni_pos {ω : Ω} (h : ∀ i, 0 < ω i) {j n : ℕ} (hj : 0 < j) : 0 < uni ω n j :=
  div_pos (gamma_pos h hj) (gamma_pos h (by omega))
lemma uni_lt_one {ω : Ω} (h : ∀ i, 0 < ω i) {j n : ℕ} (hj : j ≤ n) : uni ω n j < 1 :=
  (div_lt_one (gamma_pos h (by omega))).2 (gamma_mono h (by omega))
lemma uni_mono {ω : Ω} (h : ∀ i, 0 < ω i) (n : ℕ) : StrictMono (uni ω n) := fun i j hij =>
  (div_lt_div_iff_of_pos_right (gamma_pos h (by omega))).2 (gamma_mono h hij)

lemma shift_meas (N : ℕ) : Measurable (fun (ω : Ω) i => ω (N+i)) :=
  measurable_pi_iff.mpr fun i => eval_meas _
lemma shift_law (N : ℕ) : μ.map (fun (ω : Ω) i => ω (N+i)) = μ := by
  have H := (eval_ind.precomp (g := fun n : ℕ => N+n) (fun a b h => Nat.add_left_cancel h)).map_fun_eq_infinitePi_map
  have H' := H (fun i => eval_meas (N+i))
  simp_rw [eval_law] at H'
  exact H'
end
end SP
