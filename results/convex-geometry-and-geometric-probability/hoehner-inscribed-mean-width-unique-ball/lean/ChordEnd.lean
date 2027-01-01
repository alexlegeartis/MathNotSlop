import Patch
namespace Hoehner
open Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma patch_end (d b m : E) (hn : d ≠ 0)
    (h : ∀ z, 0 < ⟪d,z⟫_ℝ → ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ⟪b,m+t • z⟫_ℝ)
    (g : ∀ z, 0 < ⟪-d,z⟫_ℝ → ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ⟪-b,m+t • z⟫_ℝ) :
    ∃ r : ℝ, b = r • d := by
  have hd : 0 < ⟪d,d⟫_ℝ := real_inner_self_pos.mpr hn
  have lim (u z : E) (hu : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ⟪u,m+t • z⟫_ℝ) :
      0 ≤ ⟪u,m⟫_ℝ := by
    have hc : Continuous (fun t : ℝ => ⟪u,m+t • z⟫_ℝ) :=
      continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
    simpa using ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto hu
  have h0 : ⟪b,m⟫_ℝ = 0 := by
    have hh := lim (-b) (-d) (g (-d) (by simpa using hd))
    rw [inner_neg_left] at hh
    linarith [lim b d (h d hd)]
  have hs (z : E) (hz : 0 < ⟪d,z⟫_ℝ) : 0 ≤ ⟪b,z⟫_ℝ := by
    obtain ⟨t,ht,hp⟩ := ((h z hz).and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
    rw [inner_add_right,h0,zero_add,real_inner_smul_right] at ht
    exact nonneg_of_mul_nonneg_right ht hp
  let r := ⟪b,d⟫_ℝ / ⟪d,d⟫_ℝ
  let w := b-r • d
  have hw : ⟪d,w⟫_ℝ = 0 := by
    unfold w r
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hd.ne',real_inner_comm]
    exact sub_self _
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ⟪b,-w+t • d⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply hs
    rw [inner_add_right,inner_neg_right,hw,neg_zero,zero_add,real_inner_smul_right]
    exact mul_pos ht hd
  have hc : Continuous (fun t : ℝ => ⟪b,-w+t • d⟫_ℝ) :=
    continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
  have hle : 0 ≤ -⟪b,w⟫_ℝ := by
    simpa [inner_neg_right] using ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto hl
  refine ⟨r,sub_eq_zero.mp ?_⟩
  change w = 0
  by_contra hw0
  have he : ⟪w,w⟫_ℝ = ⟪b,w⟫_ℝ := by
    change ⟪b-r • d,w⟫_ℝ = _
    rw [inner_sub_left,real_inner_smul_left,hw,mul_zero,sub_zero]
  linarith [real_inner_self_pos.mpr hw0]
end Hoehner
