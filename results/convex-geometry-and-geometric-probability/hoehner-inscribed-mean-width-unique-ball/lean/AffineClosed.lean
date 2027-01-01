import Base
import Mathlib.Topology.Algebra.Module.FiniteDimension
namespace Hoehner
open Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma affine_closed (h : U E → ℝ) (_hd : 3 ≤ Module.finrank ℝ E)
    (H : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∃ t : E, ∀ u : U E, |h u-(r+⟪t,(u:E)⟫_ℝ)| ≤ ε) :
    ∃ r : ℝ, ∃ t : E, ∀ u : U E, h u = r+⟪t,(u:E)⟫_ℝ := by
  let L : (ℝ × E) →ₗ[ℝ] (U E → ℝ) :=
    { toFun := fun p u => p.1 + ⟪p.2,(u:E)⟫_ℝ
      map_add' := by intros; funext; simp [inner_add_left]; ring
      map_smul' := by intros; funext; simp [real_inner_smul_left,mul_add] }
  have hx (n : ℕ) := H (1 / ((n:ℝ)+1)) (by positivity)
  choose a b hb using hx
  let f := fun x => L (a x,b x)
  have ht : Tendsto f atTop (𝓝 h) := by
    apply tendsto_pi_nhds.mpr
    intro u
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hh : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hh.eventually (gt_mem_nhds he)] with x hxe
    rw [dist_comm,Real.dist_eq]
    exact (hb x u).trans_lt hxe
  have hm : h ∈ L.range := L.range.closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun x => ⟨(a x,b x),rfl⟩)
  obtain ⟨⟨r,t⟩,e⟩ := hm
  exact ⟨r,t,fun u => congrFun e.symm u⟩
end Hoehner
