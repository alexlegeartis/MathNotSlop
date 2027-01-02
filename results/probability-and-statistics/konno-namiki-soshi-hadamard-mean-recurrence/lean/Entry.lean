import Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
open Filter Finset Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS
theorem entry_eval (k : ℝ) (f : Laurent) (i l : Fin 2) : eval k f i l =
    ∑ j∈f.coeff.support,wave k j * coeff f j i l := by
  rw [eval_sum,Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  rfl

theorem avC_entry (f : Laurent) (i l : Fin 2) : avC (fun k=>eval k f i l)=coeff f 0 i l := by
  unfold avC
  simp_rw [entry_eval]
  have hI (j : ℤ) (hj : j∈f.coeff.support) : IntervalIntegrable (fun k : ℝ=>wave k j*coeff f j i l) volume 0 (2*Real.pi) :=
    ((wave_cont j).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hI]
  simp_rw [intervalIntegral.integral_mul_const,integral_wave]
  by_cases h : 0∈f.coeff.support
  · rw [sum_eq_single_of_mem 0 h (fun j hj hne=>by simp [hne]),if_pos rfl]
    push_cast; field_simp [pi_ne]
  · have hs : ∑ j∈f.coeff.support,((↑(if j=0 then 2*Real.pi else 0)):ℂ)*coeff f j i l=0 :=
      sum_eq_zero (fun j hj=>by have hn : j≠0 := fun he=>h (he ▸ hj); simp [hn])
    rw [hs,zero_div,show coeff f 0=0 from Finsupp.notMem_support_iff.mp h]; simp

theorem avC_shift (f : ℝ→ℂ) (hp : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    avC (fun k=>f (k+θ))=avC f := by
  unfold avC
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi) θ,hp.intervalIntegral_add_eq θ 0,zero_add]
theorem avC_const_mul (c : ℂ) (f : ℝ → ℂ) : avC (fun k => c*f k) = c*avC f := by
  unfold avC
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]
end KNS
