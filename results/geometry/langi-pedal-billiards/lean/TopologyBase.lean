import Base
namespace Langi
open Set Filter Topology
namespace Data
variable (D : Data)
lemma coord_repr (x : V) : x = x.1 • e₁ + x.2 • e₂ := by
  apply Prod.ext <;> simp [e₁,e₂]
lemma norm_bound (x : V) : D.F x ≤ (D.F e₁ + D.F e₂)*‖x‖ := by
  have H := D.add (x.1 • e₁) (x.2 • e₂)
  rw [← coord_repr x,D.smul,D.smul] at H
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := norm_snd_le x
  calc
    D.F x ≤ |x.1| * D.F e₁ + |x.2| * D.F e₂ := H
    _ ≤ ‖x‖ * D.F e₁ + ‖x‖ * D.F e₂ := add_le_add (mul_le_mul_of_nonneg_right h1 (D.nonneg _)) (mul_le_mul_of_nonneg_right h2 (D.nonneg _))
    _ = _ := by ring
lemma difference_bound (x y : V) : |D.F x - D.F y| ≤ (D.F e₁+D.F e₂)*‖x-y‖ := by
  have h1 := D.add (x-y) y
  have h2 := D.add (y-x) x
  rw [sub_add_cancel] at h1 h2
  rw [← neg_sub x y,D.neg] at h2
  exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |D.F x-D.F y|≤D.F (x-y)) |>.trans (D.norm_bound _)
lemma cont : Continuous D.F := by
  let C : NNReal := ⟨D.F e₁+D.F e₂,add_nonneg (D.nonneg _) (D.nonneg _)⟩
  have H : LipschitzWith C D.F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    change |D.F x-D.F y| ≤ (D.F e₁+D.F e₂)*‖x-y‖
    exact D.difference_bound x y
  exact H.continuous
lemma ball_lower : ∃ c : ℝ, 0<c ∧ ∀ x, c*‖x‖≤D.F x := by
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn
    (show (Metric.sphere (0:V) 1).Nonempty from ⟨e₁,by norm_num [Metric.mem_sphere,dist_zero_right,e₁,Prod.norm_def]⟩) D.cont.continuousOn
  have hu' : ‖u‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hu
  have hp : 0<D.F u := D.pos u (by intro h; simp [h] at hu')
  refine ⟨D.F u,hp,?_⟩
  intro x
  by_cases hx : x=0
  · simp [hx,D.zero]
  have hnx : 0<‖x‖ := norm_pos_iff.mpr hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0:V) 1 := by
    simp [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx),inv_mul_cancel₀ hnx.ne']
  have hb : D.F u ≤ D.F (‖x‖⁻¹ • x) := hm hmem
  rw [D.smul,abs_of_pos (inv_pos.mpr hnx),←div_eq_inv_mul] at hb
  exact (le_div_iff₀ hnx).mp hb
lemma compact : IsCompact {x | D.F x ≤ 1} := by
  obtain ⟨c,hc,h⟩ := D.ball_lower
  refine (isCompact_closedBall (0:V) (1/c)).of_isClosed_subset (isClosed_le D.cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_div_iff₀ hc).mpr (by have H:= (h x).trans hx; linarith)
lemma ball_convex : Convex ℝ {x | D.F x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  change D.F (a • x+b • y)≤1
  have H := D.add (a • x) (b • y)
  rw [D.smul,D.smul,abs_of_nonneg ha,abs_of_nonneg hb] at H
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb])
lemma ball_interior : (0:V) ∈ interior {x | D.F x ≤ 1} := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [D.cont.continuousAt.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by simp [D.zero])] with x hx using hx.le
lemma g_cont_at {x : V} (hx : x≠0) : ContinuousAt D.g x := by
  let s : Set V := Icc (-D.F e₁) (D.F e₁) ×ˢ Icc (-D.F e₂) (D.F e₂)
  have hc : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hm (y : V) : D.g y ∈ s := by
    constructor
    · simpa only [s,mem_Icc,dot_e1] using abs_le.mp (D.support_abs y e₁)
    · simpa only [s,mem_Icc,dot_e2] using abs_le.mp (D.support_abs y e₂)
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hm)
  intro z hz hcl
  obtain ⟨f,hf,hx'⟩ := hcl.exists_seq_tendsto
  apply D.g_unique hx
  · have H1 : Tendsto (fun n => dot (D.g (f n)) (f n)) atTop (𝓝 (dot z x)) := by
      unfold dot; exact (hf.fst_nhds.mul hx'.fst_nhds).add (hf.snd_nhds.mul hx'.snd_nhds)
    have H2 : Tendsto (fun n => dot (D.g (f n)) (f n)) atTop (𝓝 (D.F x)) := by
      simpa only [D.self,Function.comp_def] using D.cont.continuousAt.tendsto.comp hx'
    exact tendsto_nhds_unique H1 H2
  · intro y
    have H : Tendsto (fun n => dot (D.g (f n)) y) atTop (𝓝 (dot z y)) := by
      unfold dot; exact (hf.fst_nhds.mul tendsto_const_nhds).add (hf.snd_nhds.mul tendsto_const_nhds)
    exact le_of_tendsto H (Eventually.of_forall fun n => D.le (f n) y)
lemma g_cont : ContinuousOn D.g ({0}ᶜ : Set V) := fun x hx => (D.g_cont_at (by simpa using hx)).continuousWithinAt
end Data
end Langi
