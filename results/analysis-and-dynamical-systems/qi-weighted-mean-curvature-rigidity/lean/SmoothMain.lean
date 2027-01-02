import WeightedMain
import SmoothBase
import Smooth2
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
def SmoothPos (z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → Pos z (intervalLaw x y)
def SmoothNeg (z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → Neg z (intervalLaw x y)
lemma pos_skew_zero {z : ℝ→ℝ} {x y : ℝ} (hc : Continuous z) (hxy : x<y)
    (h : Pos z (intervalLaw x y)) : skew z (intervalLaw x y) 0≤0 := by
  have H : Tendsto (skew z (intervalLaw x y)) (𝓝[>] (0:ℝ)) (𝓝 (skew z (intervalLaw x y) 0)) :=
    (skew_cont (interval_full hc hxy) (interval_law_ne hxy)).continuousAt.continuousWithinAt
  apply le_of_tendsto H
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact pos_skew (interval_full hc hxy) (interval_law_ne hxy) h t ht
theorem smooth_pos_iff (kh : KhintchineInput) {z : ℝ→ℝ} {a b : ℝ}
    (hc : Continuous z) (hd : ContDiffOn ℝ 2 z (Ioo a b)) :
    SmoothPos z a b ↔ ConcaveOn ℝ (Icc a b) z := by
  constructor
  · intro H
    by_contra h
    obtain ⟨x,hx,y,hy,hxy,hs,hm⟩ := QiScalar.local_strict hc hd h
    have H' := H x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩ hxy
    exact (not_le_of_gt (strict_convex_skew kh hc hxy hs hm)) (pos_skew_zero hc hxy H')
  · intro H x hx y hy hxy
    exact pos_of_joint (concave_pos kh hc hxy (H.subset (Icc_subset_Icc hx.1 hy.2) (convex_Icc _ _)))
theorem smooth_neg_iff (kh : KhintchineInput) {z : ℝ→ℝ} {a b : ℝ}
    (hc : Continuous z) (hd : ContDiffOn ℝ 2 z (Ioo a b)) :
    SmoothNeg z a b ↔ ConvexOn ℝ (Icc a b) z := by
  constructor
  · intro H
    have H' : SmoothPos (fun u=>-z u) a b := by
      intro x hx y hy hxy
      apply pos_of_joint
      apply joint_pos (interval_full hc.neg hxy) (interval_law_ne hxy)
      intro t ht
      change skew (fun u=>-z u) (intervalLaw x y) t ≤ 0
      rw [skew_neg]
      have h := neg_skew (interval_full hc hxy) (interval_law_ne hxy)
        (H x hx y hy hxy) (-t) (neg_neg_of_pos ht)
      linarith
    have hh := (smooth_pos_iff kh hc.neg hd.neg).mp H'
    simpa using hh.neg
  · intro H x hx y hy hxy
    exact neg_of_joint (convex_neg kh hc hxy (H.subset (Icc_subset_Icc hx.1 hy.2) (convex_Icc _ _)))
end Qi
