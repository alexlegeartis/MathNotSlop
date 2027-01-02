import Join
open Set Filter Topology
namespace QHyp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem k_cont {δ : E → ℝ} (hc : Continuous δ)
    (path : ∀ x y, 0 < δ x → 0 < δ y → Path δ x y)
    (ub : ∀ x y, 0 < δ x → 0 < δ y → k δ x y ≤ ‖x-y‖ / min (δ x) (δ y))
    {I : Type*} [TopologicalSpace I] {S : Set I} {X Y : I → E}
    (cX : ContinuousOn X S) (cY : ContinuousOn Y S)
    (px : ∀ t ∈ S, 0 < δ (X t)) (py : ∀ t ∈ S, 0 < δ (Y t)) :
    ContinuousOn (fun t => k δ (X t) (Y t)) S := by
  intro t ht
  let B := fun x y => ‖x-y‖ / min (δ x) (δ y)
  have lim : ∀ Z : I → E, ContinuousOn Z S → 0 < δ (Z t) →
      Tendsto (fun u => B (Z u) (Z t)) (𝓝[S] t) (𝓝 0) := by
    intro Z c h
    have z : Tendsto Z (𝓝[S] t) (𝓝 (Z t)) := c t ht
    have a := (z.sub (tendsto_const_nhds (x := Z t))).norm
    have d := (hc.continuousAt.tendsto.comp z).min (tendsto_const_nhds (x := δ (Z t)))
    simpa [B, Function.comp_def,Pi.div_def] using a.div d (by simpa using h.ne')
  have L := (lim X cX (px t ht)).add (lim Y cY (py t ht))
  rw [add_zero] at L
  have tri : ∀ i ∈ S, ∀ j ∈ S, k δ (X i) (Y i) ≤
      k δ (X j) (Y j) + (B (X i) (X j) + B (Y i) (Y j)) := by
    intro i hi j hj
    have a := k_triangle (path _ _ (px i hi) (px j hj)) (path _ _ (px j hj) (py i hi)) hc
    have b := k_triangle (path _ _ (px j hj) (py j hj)) (path _ _ (py j hj) (py i hi)) hc
    have e := ub _ _ (py j hj) (py i hi)
    rw [norm_sub_rev,min_comm] at e
    unfold B
    linarith [ub _ _ (px i hi) (px j hj)]
  have sym : ∀ a b, B a b = B b a := by intro a b; unfold B; rw [norm_sub_rev,min_comm]
  change Tendsto (fun i => k δ (X i) (Y i)) (𝓝[S] t) (𝓝 (k δ (X t) (Y t)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with i hi
  have H := tri t ht i hi
  rw [sym (X t),sym (Y t)] at H
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [tri i hi t ht]
end QHyp
