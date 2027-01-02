import Base
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

def phase (a : 𝕜) : 𝕜 := if a = 0 then 0 else (‖a‖ : 𝕜) / a

theorem phase_norm (a : 𝕜) : ‖phase a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [phase,h]
  · simp [phase,h,norm_div,norm_ne_zero_iff.mpr h]

theorem phase_mul (a : 𝕜) : phase a * a = (‖a‖ : 𝕜) := by
  by_cases h : a=0
  · simp [phase,h]
  · simp [phase,h,div_mul_cancel₀ _ h]

theorem coeff_sum (L : C0 𝕜 →L[𝕜] 𝕜) (N : ℕ) :
    ∑ j ∈ range N, ‖L (e 𝕜 j)‖ ≤ ‖L‖ := by
  classical
  let f : C0 𝕜 := ∑ j ∈ range N, phase (L (e 𝕜 j)) • e 𝕜 j
  have hf : ∀ i, f i = if i<N then phase (L (e 𝕜 i)) else 0 := by
    intro i
    change ev i f = _
    simp [f,map_sum,map_smul,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  have hnorm : ‖f‖ ≤ 1 := (norm_le_iff _ _).mpr fun i => by
    rw [hf]
    split_ifs with h
    · exact phase_norm _
    · simp
  have hs : L f = ((∑ j ∈ range N, ‖L (e 𝕜 j)‖ : ℝ) : 𝕜) := by
    simp [f,map_sum,map_smul,smul_eq_mul,phase_mul]
  have H := L.unit_le_opNorm f hnorm
  rwa [hs,RCLike.norm_ofReal,abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at H

theorem coeff_summable (L : C0 𝕜 →L[𝕜] 𝕜) :
    Summable (fun j => ‖L (e 𝕜 j)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (coeff_sum L)

theorem coeff_total (L : C0 𝕜 →L[𝕜] 𝕜) :
    (∑' j, ‖L (e 𝕜 j)‖) ≤ ‖L‖ :=
  (coeff_summable L).tsum_le_of_sum_range_le (coeff_sum L)

theorem dual_summable (L : C0 𝕜 →L[𝕜] 𝕜) (x : C0 𝕜) :
    Summable (fun j => ‖x j * L (e 𝕜 j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((coeff_summable L).mul_left ‖x‖)
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (coord_le x j) (norm_nonneg _)

theorem dual_hasSum (L : C0 𝕜 →L[𝕜] 𝕜) (x : C0 𝕜) :
    HasSum (fun j => x j * L (e 𝕜 j)) (L x) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm (dual_summable L x)).mpr
  have H := L.continuous.continuousAt.tendsto.comp (trunc_limit x)
  simpa [Function.comp_def,trunc,map_sum,map_smul,smul_eq_mul] using H

theorem dual_repr (L : C0 𝕜 →L[𝕜] 𝕜) (x : C0 𝕜) :
    L x = ∑' j, x j * L (e 𝕜 j) := (dual_hasSum L x).tsum_eq.symm

end GG
