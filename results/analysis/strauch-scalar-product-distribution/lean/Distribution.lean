import Recurrence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def pdf (t : ℝ) := if t ∈ Ioc 0 1 then -Real.log t else 0

theorem H1_eq_pdf : H 1 = pdf := by
  ext x
  by_cases hx : 0 < x
  · by_cases hlt : x < 1
    · have hrec := H_eq_rec 0 x hx (by simpa using hlt)
      rw [hrec]
      have hEq : (fun t => diff (H 0) t / t) =ᶠ[ae (volume.restrict (Ioc x 1))]
          (fun t => t⁻¹) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [diff_H0,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨hx.trans ht.1,ht.2⟩),one_div]
      have hh : (∫ t in x..1, diff (H 0) t/t) = ∫ t in x..1, t⁻¹ := by
        rw [intervalIntegral.integral_of_le hlt.le,intervalIntegral.integral_of_le hlt.le]
        exact integral_congr_ae hEq
      norm_num at ⊢
      rw [hh,integral_inv_of_pos hx (by norm_num)]
      simp [pdf,hx,hlt.le,Real.log_inv]
    · have hle : 1 ≤ x := not_lt.mp hlt
      rw [H_zero_above 0 x (by simpa using hle)]
      rcases eq_or_lt_of_le hle with he|hl
      · simp [← he,pdf]
      · simp [pdf,show x ∉ Ioc 0 1 by intro h; linarith [h.2]]
  · rw [H_zero_nonpos 1 x (not_lt.mp hx)]
    simp [pdf,show x ∉ Ioc 0 1 by intro h; exact hx h.1]

theorem pdf_meas : Measurable pdf := H1_eq_pdf ▸ H_meas 1
theorem pdf_integrable : Integrable pdf volume := H1_eq_pdf ▸ H_integrable 0
theorem pdf_nonneg (t : ℝ) : 0 ≤ pdf t := by
  unfold pdf; split_ifs with h
  · exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)
  · rfl

theorem pdf_zero_outside (t : ℝ) (ht : t ∉ Ioc 0 1) : pdf t = 0 := by simp [pdf,ht]
theorem pdf_support (t : ℝ) (ht : pdf t ≠ 0) : 0 < t ∧ t < 1 := by
  have hm : t ∈ Ioc 0 1 := by by_contra hn; exact ht (pdf_zero_outside t hn)
  refine ⟨hm.1,lt_of_le_of_ne hm.2 ?_⟩
  rintro rfl; simp [pdf] at ht

theorem pdf_mass : (∫ t, pdf t) = 1 := by
  have heq : pdf = (Ioc (0:ℝ) 1).indicator (fun t => -Real.log t) := by
    funext t; simp [pdf,indicator_apply]
  rw [heq]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_neg,integral_log]
  simp

def prodPdf (n : ℕ) (z : Fin n → ℝ) : ℝ := ∏ i, pdf (z i)
def total (n : ℕ) (z : Fin n → ℝ) : ℝ := ∑ i, z i
def g (n : ℕ) (x : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ, if total n z < x then prodPdf n z else 0

theorem prodPdf_nonneg (n : ℕ) (z : Fin n → ℝ) : 0 ≤ prodPdf n z :=
  Finset.prod_nonneg (fun _ _ => pdf_nonneg _)
theorem prodPdf_meas (n : ℕ) : Measurable (prodPdf n) :=
  Finset.measurable_prod _ fun i _ => pdf_meas.comp (measurable_pi_apply i)
theorem prodPdf_integrable (n : ℕ) : Integrable (prodPdf n) volume :=
  Integrable.fintype_prod (f := fun _ : Fin n => pdf) (μ := fun _ => volume) (fun _ => pdf_integrable)
theorem prodPdf_mass (n : ℕ) : ∫ z, prodPdf n z = 1 := by
  unfold prodPdf
  rw [integral_fintype_prod_volume_eq_pow,pdf_mass,one_pow]

theorem total_cont (n : ℕ) : Continuous (total n) := by unfold total; fun_prop

theorem g_integrable_kernel (n : ℕ) (x : ℝ) :
    Integrable (fun z => if total n z < x then prodPdf n z else 0) volume := by
  apply (prodPdf_integrable n).mono
  · apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_lt (total_cont n).measurable measurable_const)
      (prodPdf_meas n) measurable_const
  · filter_upwards with z
    split_ifs <;> simp

theorem prodPdf_poscoords (n : ℕ) (z : Fin n → ℝ) (h : prodPdf n z ≠ 0) :
    ∀ i, 0 < z i ∧ z i < 1 := by
  intro i
  apply pdf_support
  intro hz
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem g_nonneg (n : ℕ) (x : ℝ) : 0 ≤ g n x := by
  apply integral_nonneg
  intro z; change 0 ≤ (if total n z < x then prodPdf n z else 0); split_ifs <;> simp [prodPdf_nonneg]

theorem g_le_one (n : ℕ) (x : ℝ) : g n x ≤ 1 := by
  rw [← prodPdf_mass n]
  exact integral_mono (g_integrable_kernel n x) (prodPdf_integrable n)
    (fun z => by split_ifs <;> simp [prodPdf_nonneg])

theorem g_zero (n : ℕ) (x : ℝ) (hx : x ≤ 0) : g n x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hn : prodPdf n z = 0
  · simp [hn]
  · have hs : 0 ≤ total n z := Finset.sum_nonneg fun i _ => (prodPdf_poscoords n z hn i).1.le
    simp [show ¬ total n z < x by linarith]

theorem g_one (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : (n:ℝ) ≤ x) : g n x = 1 := by
  rw [← prodPdf_mass n]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : prodPdf n z = 0
  · simp [hz]
  · letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hh : total n z < (∑ i : Fin n, (1:ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (prodPdf_poscoords n z hz i).2
    simpa [show total n z < x by simpa using hh.trans_le (by simpa using hx)] 

end
end Strauch
