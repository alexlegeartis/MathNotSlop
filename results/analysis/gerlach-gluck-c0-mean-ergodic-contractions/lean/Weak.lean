import Dual
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.LocallyConvex.WeakSpace
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

theorem weak_of_coords {α : Type*} {l : Filter α} (f : α → C0 𝕜) (y : C0 𝕜)
    {B : ℝ} (hb : ∀ᶠ a in l, ‖f a‖ ≤ B)
    (h : ∀ i, Tendsto (fun a => f a i) l (𝓝 (y i))) :
    Tendsto (fun a => toWeakSpace 𝕜 (C0 𝕜) (f a)) l (𝓝 (toWeakSpace 𝕜 (C0 𝕜) y)) := by
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing 𝕜 (C0 𝕜)).flip ?_).mpr
  · intro L
    change Tendsto (fun a => L (f a)) l (𝓝 (L y))
    have H := tendsto_tsum_of_dominated_convergence
      (f := fun a j => f a j * L (e 𝕜 j)) (g := fun j => y j * L (e 𝕜 j))
      ((coeff_summable L).mul_left B)
      (fun j => (h j).mul_const (L (e 𝕜 j)))
      (hb.mono fun a ha j => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((coord_le (f a) j).trans ha) (norm_nonneg _))
    rw [(dual_hasSum L y).tsum_eq] at H
    exact H.congr' (Eventually.of_forall fun a => (dual_repr L (f a)).symm)
  · intro x z h
    apply ZeroAtInftyContinuousMap.ext
    intro i
    exact DFunLike.congr_fun h (ev i)

end GG
