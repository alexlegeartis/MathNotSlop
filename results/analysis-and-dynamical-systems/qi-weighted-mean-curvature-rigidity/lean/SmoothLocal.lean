import SmoothMain
import LocalWeight
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
lemma clamp_extension {a b : ℝ} {z : ℝ→ℝ} (hab : a≤b) (hc : ContinuousOn z (Icc a b))
    (hd : ContDiffOn ℝ 2 z (Ioo a b)) :
    ∃ w : ℝ→ℝ, Continuous w ∧ ContDiffOn ℝ 2 w (Ioo a b) ∧ EqOn w z (Icc a b) := by
  let c := fun u:ℝ=>max a (min b u)
  let w := z ∘ c
  have E : EqOn w z (Icc a b) := by
    intro u hu
    change z (max a (min b u))=z u
    rw [min_eq_right hu.2,max_eq_right hu.1]
  refine ⟨w,?_,hd.congr (fun u hu=>E (Ioo_subset_Icc_self hu)),E⟩
  apply hc.comp_continuous (f:=c) (by unfold c; fun_prop)
  intro u
  exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
lemma same_smooth {a b : ℝ} {w z:ℝ→ℝ} (eq : EqOn w z (Icc a b)) :
    (SmoothPos w a b ↔ SmoothPos z a b) ∧ (SmoothNeg w a b ↔ SmoothNeg z a b) := by
  have E {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
      logMean w (intervalLaw x y)=logMean z (intervalLaw x y) := by
    apply logMean_ae
    unfold intervalLaw
    change ∀ᵐ u ∂volume.restrict (Ioc x y), w u=z u
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun u hu=>eq ⟨hx.1.trans hu.1.le,hu.2.trans hy.2⟩
  constructor
  · unfold SmoothPos
    constructor <;> intro H x hx y hy hxy
    · have h := H x hx y hy hxy
      unfold Pos at h ⊢
      rwa [E hx hy] at h
    · have h := H x hx y hy hxy
      unfold Pos at h ⊢
      rwa [E hx hy]
  · unfold SmoothNeg
    constructor <;> intro H x hx y hy hxy
    · have h := H x hx y hy hxy
      unfold Neg at h ⊢
      rwa [E hx hy] at h
    · have h := H x hx y hy hxy
      unfold Neg at h ⊢
      rwa [E hx hy]
theorem smooth_local (kh : KhintchineInput) {z : ℝ→ℝ} {a b : ℝ} (hab:a≤b)
    (hc : ContinuousOn z (Icc a b)) (hd : ContDiffOn ℝ 2 z (Ioo a b)) :
    (SmoothPos z a b ↔ ConcaveOn ℝ (Icc a b) z) ∧
    (SmoothNeg z a b ↔ ConvexOn ℝ (Icc a b) z) := by
  obtain ⟨w,hw,hdw,E⟩ := clamp_extension hab hc hd
  obtain ⟨P,N⟩ := same_smooth E
  constructor
  · rw [←P,smooth_pos_iff kh hw hdw]
    exact ⟨fun h=>h.congr E,fun h=>h.congr E.symm⟩
  · rw [←N,smooth_neg_iff kh hw hdw]
    exact ⟨fun h=>h.congr E,fun h=>h.congr E.symm⟩
end Qi
