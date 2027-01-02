import Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace AV

def base (d e x : ℝ) : ℝ := max 1 (d/(e+|x|))
def hj (j : ℕ) (t : ℝ) : ℝ := Real.log (base (δ j) (ε j) (t-θ j))
def H (t : ℝ) : ℝ := ∑' j, hj j t

theorem base_ge_one (d e x : ℝ) : 1≤base d e x := le_max_left _ _
theorem base_pos (d e x : ℝ) : 0<base d e x := lt_of_lt_of_le zero_lt_one (base_ge_one _ _ _)

theorem hj_nonneg (j : ℕ) (t : ℝ) : 0≤hj j t := Real.log_nonneg (base_ge_one _ _ _)

theorem hj_le (j : ℕ) (t : ℝ) : hj j t ≤ n j := by
  rw [← log_ratio]
  apply Real.log_le_log (base_pos _ _ _)
  unfold base
  apply max_le
  · exact (le_div_iff₀ (ε_pos j)).mpr (by linarith [ε_lt_δ j])
  · apply div_le_div_of_nonneg_left (δ_pos j).le (ε_pos j)
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem abs_ge_δ_of_notMem {j : ℕ} {t : ℝ} (h : t∉J j) : δ j ≤ |t-θ j| := by
  by_contra! h'
  apply h
  have hh := abs_lt.mp h'
  change θ j-δ j<t ∧ t<θ j+δ j
  constructor <;> linarith

theorem hj_zero_off {j : ℕ} {t : ℝ} (h : t∉J j) : hj j t=0 := by
  have he := abs_ge_δ_of_notMem h
  have hd : 0<ε j+|t-θ j| := add_pos_of_pos_of_nonneg (ε_pos j) (abs_nonneg _)
  have he' : δ j/(ε j+|t-θ j|)≤1 := (div_le_iff₀ hd).mpr (by linarith [ε_pos j])
  simp [hj,base,max_eq_left he']

theorem hj_cont (j : ℕ) : Continuous (hj j) := by
  unfold hj base
  apply Continuous.log
  · apply continuous_const.max
    apply continuous_const.div (by fun_prop)
    intro t; exact (add_pos_of_pos_of_nonneg (ε_pos j) (abs_nonneg _)).ne'
  · intro t; exact (base_pos _ _ _).ne'

theorem H_at {j : ℕ} {t : ℝ} (h : t∈E j) : H t = hj j t := by
  unfold H
  apply tsum_eq_single j
  intro i hi
  apply hj_zero_off
  intro hj'
  exact (Set.disjoint_left.mp (disjoint_E hi) (J_subset_E i hj') h)

theorem H_off {t : ℝ} (h : ∀ j, t∉E j) : H t=0 := by
  unfold H
  simp [show ∀ j, hj j t=0 from fun j => hj_zero_off (fun ht => h j (J_subset_E j ht))]

theorem H_nonneg (t : ℝ) : 0≤H t := tsum_nonneg fun j => hj_nonneg j t

theorem H_meas : Measurable H := by unfold H; exact Measurable.tsum fun j => (hj_cont j).measurable

theorem unique_E {t : ℝ} {i j : ℕ} (hi : t∈E i) (hj : t∈E j) : i=j := by
  by_contra! h; exact Set.disjoint_left.mp (disjoint_E h) hi hj

theorem H_summable (t : ℝ) : Summable (fun j => hj j t) := by
  by_cases h : ∃ j, t∈E j
  · obtain ⟨j,hj'⟩ := h
    apply summable_of_ne_finset_zero (s := {j})
    intro i hi
    apply hj_zero_off
    intro hJ
    exact hi (by simp [unique_E (J_subset_E i hJ) hj'])
  · exact summable_zero.congr fun j => (hj_zero_off (fun hJ => h ⟨j,J_subset_E j hJ⟩)).symm

theorem base_ratio_bound {d e x y : ℝ} (hd : 0<d) (he : 0<e) (hxy : |x|≤|y|) :
    1 ≤ base d e x / base d e y ∧ base d e x / base d e y ≤ (e+|y|)/(e+|x|) := by
  have hx : 0<e+|x| := add_pos_of_pos_of_nonneg he (abs_nonneg _)
  have hy : 0<e+|y| := add_pos_of_pos_of_nonneg he (abs_nonneg _)
  have hxy' : e+|x|≤e+|y| := by linarith
  constructor
  · rw [le_div_iff₀ (base_pos _ _ _)]; simp only [one_mul,base]
    exact max_le_max le_rfl (div_le_div_of_nonneg_left hd.le hx hxy')
  · rw [div_le_div_iff₀ (base_pos _ _ _) hx]
    unfold base
    rw [max_mul_of_nonneg _ _ hx.le,mul_max_of_nonneg _ _ hy.le]
    rw [one_mul,mul_one,div_mul_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne']
    exact max_le_max hxy' le_rfl

theorem log_ratio_bound {d e x y : ℝ} (hd : 0<d) (he : 0<e) (hxy : |x|≤|y|) :
    0 ≤ Real.log (base d e x)-Real.log (base d e y) ∧
      Real.log (base d e x)-Real.log (base d e y) ≤ Real.log ((e+|y|)/(e+|x|)) := by
  have h := base_ratio_bound hd he hxy
  rw [← Real.log_div (base_pos _ _ _).ne' (base_pos _ _ _).ne']
  exact ⟨Real.log_nonneg h.1,Real.log_le_log (div_pos (base_pos _ _ _) (base_pos _ _ _)) h.2⟩
end AV
