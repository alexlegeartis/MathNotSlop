import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace Sofi

theorem weight_combine {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hsa : Summable (fun i => a i ^ s))
    (hta : ∑' i, a i ^ s ≤ 1) (v : ℕ → ι → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (htv : ∀ i, ∑ j, v i j ^ s ≤ 1) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ^ s ≤ 1) ∧
      ∀ i j, a i * v i j ≤ w j := by
  let f (i : ℕ) (j : ι) := (a i * v i j) ^ s
  have hn (i j) : 0 ≤ f i j := Real.rpow_nonneg (mul_nonneg (ha i) (hv i j)) _
  have hb (i j) : f i j ≤ a i ^ s := by
    have H : v i j ^ s ≤ 1 := (single_le_sum (fun k _ => Real.rpow_nonneg (hv i k) s) (mem_univ j)).trans (htv i)
    unfold f
    rw [Real.mul_rpow (ha i) (hv i j)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (ha i) s) H
  have hm (j : ι) : Summable (fun i => f i j) :=
    Summable.of_nonneg_of_le (fun i => hn i j) (fun i => hb i j) hsa
  let w (j : ι) : ℝ := (∑' i, f i j) ^ s⁻¹
  have hw (j : ι) : 0 ≤ w j := Real.rpow_nonneg (tsum_nonneg (fun i => hn i j)) _
  have he (j : ι) : w j ^ s = ∑' i, f i j := Real.rpow_inv_rpow (tsum_nonneg (fun i => hn i j)) hs.ne'
  refine ⟨w,hw,?_,fun i j => ?_⟩
  · simp_rw [he]
    rw [← Summable.tsum_finsetSum (fun j (_ : j∈univ) => hm j)]
    refine (Summable.tsum_le_tsum ?_ (summable_sum (fun j (_ : j∈univ) => hm j)) hsa).trans hta
    intro i
    unfold f
    simp_rw [Real.mul_rpow (ha i) (hv i _)]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (ha i) s) (htv i)
  · apply (Real.rpow_le_rpow_iff (mul_nonneg (ha i) (hv i j)) (hw j) hs).mp
    rw [he]
    exact le_hasSum (hm j).hasSum i (fun k _ => hn k j)

end Sofi
