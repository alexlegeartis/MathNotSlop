import Density
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
open Set NormedSpace
noncomputable section

def normalizedVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) := ‖x‖⁻¹ • x
theorem avoid_on_sphere {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Countable ι] (P : ι → Submodule ℝ V)
    (hp : ∀ i, P i ≠ ⊤) (x : V) (hx : ‖x‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ y : V, ‖y‖ = 1 ∧ dist x y < ε ∧ ∀ i, y ∉ P i := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hd : Dense (⋂ i, (P i : Set V)ᶜ) := by
    refine dense_iInter_of_isOpen (fun i => (P i).closed_of_finiteDimensional.isOpen_compl) ?_
    intro i
    rw [← interior_eq_empty_iff_dense_compl]
    exact Set.not_nonempty_iff_eq_empty.mp fun h => hp i ((P i).eq_top_of_nonempty_interior' h)
  have hc : ContinuousAt (normalizedVector : V → V) x := by
    unfold normalizedVector
    exact (continuousAt_id.norm.inv₀ (by change ‖x‖ ≠ 0; rw [hx]; exact one_ne_zero)).smul continuousAt_id
  obtain ⟨δ,hδ,hw⟩ := Metric.continuousAt_iff.mp hc ε he
  obtain ⟨z,hz,hxz⟩ := hd.exists_dist_lt x (lt_min hδ zero_lt_one)
  have hn : z ≠ 0 := by
    intro h
    have hh := (lt_min_iff.mp hxz).2
    rw [h,dist_zero_right,hx] at hh
    exact lt_irrefl _ hh
  refine ⟨normalizedVector z,by simp [normalizedVector,norm_smul,hn],?_,?_⟩
  · have hh := hw (show dist z x < δ from (dist_comm z x).trans_lt (lt_min_iff.mp hxz).1)
    have hhx : normalizedVector x=x := by simp [normalizedVector,hx]
    rw [hhx,dist_comm] at hh
    exact hh
  · intro i hy
    apply mem_iInter.mp hz i
    simpa [normalizedVector,smul_smul,hn] using (P i).smul_mem ‖z‖ hy
