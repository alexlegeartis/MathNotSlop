import FeatureCenters
import Interpolation
open Filter Topology Finset
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem comb_at_constant (w : (I → V) → I → ℝ) (hs : ∀ v, ∑ i, w v i = 1)
    (B : ℝ) (hb : ∀ v i, |w v i| ≤ B) (p : V) :
    ContinuousAt (fun v => comb (w v) v) (fun _ => p) := by
  let u : I → V := fun _ => p
  have ht (i : I) : Tendsto (fun v : I → V => w v i • (v i - p)) (𝓝 u) (𝓝 0) := by
    have h : Tendsto (fun v : I → V => B * ‖v i - p‖) (𝓝 u) (𝓝 0) := by
      simpa [u] using (((continuous_apply i : Continuous (fun v : I → V => v i)).continuousAt
        (x:=u)).sub_const p).norm.const_mul B
    exact squeeze_zero_norm (fun v => by
      rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_right (hb v i) (norm_nonneg _)) h
  have H := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  have E (v : I → V) : (∑ i, w v i • (v i - p)) + p = comb (w v) v := by
    simp_rw [smul_sub];rw [sum_sub_distrib,←sum_smul,hs,one_smul,sub_add_cancel] <;> rfl
  have hu : comb (w u) u = p := by rw [←E];simp [u]
  change Tendsto (fun v => comb (w v) v) (𝓝 u) (𝓝 (comb (w u) u))
  rw [hu]
  simpa only [E,sum_const_zero,zero_add] using H.add_const p

theorem comb_global (w : (I → V) → I → ℝ) (hs : ∀ v, ∑ i, w v i = 1)
    (B : ℝ) (hb : ∀ v i, |w v i| ≤ B)
    (hc : ∀ v : I → V, (∃ i j, v i ≠ v j) → ∀ i, ContinuousAt (fun x => w x i) v)
    [Nonempty I] : Continuous (fun v => comb (w v) v) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases h : ∃ i j, v i ≠ v j
  · unfold comb
    exact tendsto_finsetSum _ fun i _ => (hc v h i).smul (continuous_apply i).continuousAt
  let i := Classical.arbitrary I
  have hEq : ∀ j k,v j=v k := fun j k=>not_not.mp (fun hneq=>h ⟨j,k,hneq⟩)
  have he : v = fun _ => v i := funext fun j => hEq j i
  rw [he]; exact comb_at_constant w hs B hb (v i)
end
end Edmonds
