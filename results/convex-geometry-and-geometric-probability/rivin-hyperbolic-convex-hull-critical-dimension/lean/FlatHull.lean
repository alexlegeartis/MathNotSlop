import Euclid
import CompactHull
namespace RH
open Set
theorem flat_hull {m : ℕ} {S : Set (H m)} (hs : IsCompact S) :
    flat '' kleinHull S = Metric.ball (0 : Euc m) 1 ∩ convexHull ℝ (flat '' S) := by
  have L : IsLinearMap ℝ (flat (m:=m)) := by
    constructor
    · intro x y
      ext i
      rcases i with (i|i)|i <;> rfl
    · intro c x
      ext i
      rcases i with (i|i)|i <;> rfl
  have inj := Function.LeftInverse.injective (show Function.LeftInverse
      (unflat (m:=m)) flat from unflat_flat)
  have ball : flat '' openBallK m = Metric.ball (0 : Euc m) 1 := by
    ext z
    rw [Set.mem_image_iff_of_inverse unflat_flat flat_unflat, Metric.mem_ball,dist_zero_right]
    change sphereSq (unflat z) < 1 ↔ _
    rw [← flat_norm_sq,flat_unflat]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  rw [klein_convexHull hs, Set.image_inter inj,ball,L.image_convexHull]
end RH
