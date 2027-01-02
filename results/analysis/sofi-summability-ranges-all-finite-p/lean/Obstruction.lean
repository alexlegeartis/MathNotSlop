import Base
import Cotype
import Signs
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

def unitX (n : ℕ) (j : Fin (dim n)) : X :=
  lp.single 2 n (PiLp.single (bp n) j (1:ℝ))

theorem unitX_norm (n j) : ‖unitX n j‖ = 1 := by
  rw [unitX,lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)),PiLp.norm_single]
  norm_num

def coordF (n : ℕ) (j : Fin (dim n)) : X →L[ℝ] ℝ :=
  (PiLp.proj (bp n) (fun _ : Fin (dim n) => ℝ) j).comp (lp.evalCLM ℝ Block 2 n)

@[simp] theorem coordF_apply (n) (j) (x : X) : coordF n j x = x n j := rfl

theorem coordF_unit (n j) : coordF n j (unitX n j) = 1 := by
  rw [coordF_apply,unitX,lp.single_apply_self]
  rw [PiLp.single_eq_same]

theorem coordF_norm (n j) : ‖coordF n j‖ = 1 := by
  refine le_antisymm ?_ ?_
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,coordF_apply]
    exact (PiLp.norm_apply_le (x n) j).trans (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) x n)
  · have H := (coordF n j).le_opNorm (unitX n j)
    rw [coordF_unit,unitX_norm,norm_one,mul_one] at H
    exact H

theorem sign_dual_bound (n : ℕ) (σ : Fin (dim n) → ℝ) (hσ : ∀ j, |σ j|=1) :
    ‖∑ j, σ j • coordF n j‖ ≤ (dim n : ℝ) ^ (r n)⁻¹ := by
  have hr : 0 < r n := by linarith [r_gt n]
  have hb : 0 < b n := by linarith [b_gt n]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _)
  intro x
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,coordF_apply,smul_eq_mul]
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg
    (Finset.univ : Finset (Fin (dim n))) (b_conj n)
    (f := fun j => |x n j|) (g := fun _ => (1:ℝ)) (fun j _ => abs_nonneg _) (fun _ _ => zero_le_one)
  simp only [mul_one,Real.one_rpow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_div] at H
  rw [←block_pow,Real.rpow_rpow_inv (norm_nonneg _) hb.ne'] at H
  calc
    ‖∑ j, σ j * x n j‖ ≤ ∑ j, ‖σ j * x n j‖ := norm_sum_le _ _
    _ = ∑ j, |x n j| := by simp [Real.norm_eq_abs,abs_mul,hσ]
    _ ≤ ‖x n‖ * (dim n:ℝ) ^ (r n)⁻¹ := H
    _ ≤ (dim n:ℝ) ^ (r n)⁻¹ * ‖x‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) x n)
        (Real.rpow_nonneg (by positivity) _)

theorem power_gap (n : ℕ) : (2:ℝ)^n ≤ ((2:ℝ)^sN n)^2 := by
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold sN
  omega

theorem dim_r_identity (n : ℕ) :
    ((dim n:ℝ) ^ (r n)⁻¹)^2 * ((2:ℝ)^sN n)^2 = dim n := by
  rw [←dim_scale,←mul_pow,←Real.rpow_add (by exact_mod_cast dim_pos n)]
  have he : (r n)⁻¹ + (s n)⁻¹ = (2:ℝ)⁻¹ := by rw [r_inv]; ring
  rw [he,←Real.rpow_two,←Real.rpow_mul (by positivity)]
  norm_num

theorem dual_growth (n : ℕ) (σ : Fin (dim n) → ℝ) (hσ : ∀ j, |σ j|=1) :
    (2:ℝ)^n * ‖∑ j, σ j • coordF n j‖^2 ≤ dim n := by
  calc
    _ ≤ ((2:ℝ)^sN n)^2 * ((dim n:ℝ) ^ (r n)⁻¹)^2 := by
      apply mul_le_mul (power_gap n) (pow_le_pow_left₀ (norm_nonneg _) (sign_dual_bound n σ hσ) 2)
        (sq_nonneg _) (sq_nonneg _)
    _ = dim n := by rw [mul_comm,dim_r_identity]

theorem dual_not_signTwo : ¬ SignTwo (X →L[ℝ] ℝ) :=
  no_sign_two dim dim_pos coordF coordF_norm dual_growth

theorem sign_block_sum (n : ℕ) (σ : Fin (dim n) → ℝ) :
    ∑ j, σ j • PiLp.single (bp n) j (1:ℝ) = (WithLp.toLp (bp n) σ : Block n) := by
  classical
  apply PiLp.ext
  intro i
  change (PiLp.proj (𝕜 := ℝ) (bp n) (fun _ : Fin (dim n) => ℝ) i) (∑ j, σ j • PiLp.single (bp n) j (1:ℝ)) = σ i
  simp [map_sum,map_smul,PiLp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

theorem sign_unit_sum (n : ℕ) (σ : Fin (dim n) → ℝ) :
    ∑ j, σ j • unitX n j = lp.single 2 n (WithLp.toLp (bp n) σ : Block n) := by
  let L : Block n →ₗ[ℝ] X := lp.lsingle 2 n
  have H := congrArg L (sign_block_sum n σ)
  simpa [L,unitX,map_sum,map_smul] using H

theorem sign_unit_rpow (n : ℕ) (σ : Fin (dim n) → ℝ) (hσ : ∀ j, |σ j| = 1) :
    ‖∑ j, σ j • unitX n j‖ ^ b n = dim n := by
  rw [sign_unit_sum,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),block_pow]
  simp [hσ]

theorem primal_eq (n : ℕ) (σ : Fin (dim n) → ℝ) (hσ : ∀ j, |σ j|=1) :
    ‖∑ j, σ j • unitX n j‖^2 = (dim n:ℝ) * ((2:ℝ)^sN n)^2 := by
  have h := congrArg (fun z : ℝ => z ^ (b n)⁻¹) (sign_unit_rpow n σ hσ)
  rw [Real.rpow_rpow_inv (norm_nonneg _) (by linarith [b_gt n] : b n ≠ 0)] at h
  rw [h,b_inv,Real.rpow_add (by exact_mod_cast dim_pos n),mul_pow,dim_scale]
  congr 1
  rw [←Real.rpow_two,←Real.rpow_mul (by positivity)]
  norm_num

theorem primal_growth (n : ℕ) (σ : Fin (dim n) → ℝ) (hσ : ∀ j, |σ j|=1) :
    (2:ℝ)^n * (dim n:ℝ) ≤ ‖∑ j, σ j • unitX n j‖^2 := by
  rw [primal_eq n σ hσ,mul_comm (dim n:ℝ)]
  exact mul_le_mul_of_nonneg_right (power_gap n) (by positivity)

theorem X_not_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : X →L[ℝ] E) (K : ℝ) (h : ∀ x, ‖x‖ ≤ K * ‖T x‖) : False :=
  no_hilbert dim dim_pos unitX unitX_norm primal_growth T K h

end Sofi
