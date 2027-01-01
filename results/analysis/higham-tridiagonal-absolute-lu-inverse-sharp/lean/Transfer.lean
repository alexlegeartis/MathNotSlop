import Factors
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
open Filter Topology Matrix Finset
namespace Tridiag
noncomputable def scale (t : ℝ) (a : ℕ → ℝ) := fun i => t*a i
variable {N : ℕ} {a b : ℕ → ℝ}
lemma scale_limit (a : ℕ → ℝ) (i : ℕ) :
    Tendsto (fun t => scale t a i) (𝓝[<] (1:ℝ)) (𝓝 (a i)) := by
  have H : Tendsto (fun t : ℝ => t) (𝓝[<] (1:ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [scale] using H.mul_const (a i)

lemma pivot_limit (hp : ∀ i<N, pivot a b i ≠ 0) (i : ℕ) (hi : i<N) :
    Tendsto (fun t => pivot (scale t a) (scale t b) i) (𝓝[<] (1:ℝ)) (𝓝 (pivot a b i)) := by
  induction i with
  | zero => simp only [pivot_zero]; exact tendsto_const_nhds
  | succ i ih =>
    simp only [pivot_succ]
    exact tendsto_const_nhds.sub (((scale_limit a i).mul (scale_limit b (i+1))).div
      (ih (by omega)) (hp i (by omega)))

lemma u_limit (hp : ∀ i<N, pivot a b i ≠ 0) (i j : Fin N) :
    Tendsto (fun t => uInv N (scale t a) (scale t b) i j) (𝓝[<] (1:ℝ)) (𝓝 (uInv N a b i j)) := by
  by_cases h : i.val ≤ j.val
  · simp only [uInv, if_pos h, uChain]
    refine Tendsto.div ?_ (pivot_limit hp j.val j.isLt) (hp j.val j.isLt)
    refine tendsto_finsetProd _ fun k hk => ?_
    have hk' := lt_trans (mem_Ico.mp hk).2 j.isLt
    exact (scale_limit a k).div (pivot_limit hp k hk') (hp k hk')
  · simp only [uInv, if_neg h]; exact tendsto_const_nhds

lemma l_limit (hp : ∀ i<N, pivot a b i ≠ 0) (i j : Fin N) :
    Tendsto (fun t => lInv N (scale t a) (scale t b) i j) (𝓝[<] (1:ℝ)) (𝓝 (lInv N a b i j)) := by
  by_cases h : j.val ≤ i.val
  · simp only [lInv, if_pos h, lChain]
    refine tendsto_finsetProd _ fun k hk => ?_
    have hk' := lt_trans (mem_Ico.mp hk).2 i.isLt
    exact (scale_limit b (k+1)).div (pivot_limit hp k hk') (hp k hk')
  · simp only [lInv, if_neg h]; exact tendsto_const_nhds

theorem weak_transfer (hp : ∀ i<N, pivot a b i ≠ 0) (i j : Fin N)
    (strict : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (absM (uInv N (scale t a) (scale t b)) * absM (lInv N (scale t a) (scale t b))) i j ≤
      3 * |(uInv N (scale t a) (scale t b) * lInv N (scale t a) (scale t b)) i j|) :
    (absM (uInv N a b) * absM (lInv N a b)) i j ≤ 3 * |(uInv N a b * lInv N a b) i j| := by
  simp only [Matrix.mul_apply, absM] at strict ⊢
  have H := tendsto_finsetSum (univ : Finset (Fin N)) fun k _ =>
    (u_limit hp i k).abs.mul (l_limit hp k j).abs
  have G := tendsto_finsetSum (univ : Finset (Fin N)) fun k _ =>
    (u_limit hp i k).mul (l_limit hp k j)
  apply le_of_tendsto_of_tendsto H (G.abs.const_mul 3)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht0
  exact strict t (le_of_lt (show 0<t from ht0)) ht
end Tridiag
