import Base
import Mathlib.Topology.Separation.Hausdorff
open scoped Topology
namespace Greenspan
lemma curve_cont {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : Continuous (curve b) := by
  have hc : Continuous (fun z : U => (z.val : ℂ)) := continuous_subtype_val
  have hp : Continuous (fun z : U => (z.val^2).re) :=
    Complex.continuous_re.comp (hc.pow 2)
  have hi : Continuous (fun z : U => (z.val^2).im) :=
    Complex.continuous_im.comp (hc.pow 2)
  have hd : Continuous (fun z : U => den b z.val) := by
    unfold den
    exact continuous_const.sub (continuous_const.mul hp)
  have hn : ∀ z : U, den b z.val ≠ 0 := fun z => (denpos hb hb1 z.property).ne'
  unfold curve G
  exact ((continuous_const.div hd hn).smul hc).prodMk ((continuous_const.mul hi).div hd hn)
lemma curve_embedding {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Topology.IsEmbedding (curve b) := by
  have he : {z : ℂ | ‖z‖=1}=Metric.sphere (0:ℂ) 1 := by ext z; simp [Metric.mem_sphere,dist_zero_right]
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (by change IsCompact ({z : ℂ | ‖z‖=1} : Set ℂ); rw [he]; exact isCompact_sphere _ _)
  exact ((curve_cont hb hb1).isClosedEmbedding (G_inj hb hb1)).isEmbedding
end Greenspan
