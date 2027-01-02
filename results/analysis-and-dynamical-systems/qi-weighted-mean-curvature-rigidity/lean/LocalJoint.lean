import LocalWeight
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {p z : ℝ→ℝ} {a b B : ℝ}
    (hp : IntegrableOn p (Icc a b)) (hn : ∀u∈Icc a b,0≤p u)
    (hz : Measurable z) (hB:0≤B) (hb:∀u∈Icc a b,|z u|≤B)
include hp hn hz hb
lemma local_joint_of_separate (hs : LocalPos p z a b ∧ LocalNeg p z a b) :
    LocalJoint p z a b := by
  intro x hx y hy hxy hm
  let p' := (Icc a b).indicator p
  have hp' : Integrable p' := (integrable_indicator_iff measurableSet_Icc).mpr hp
  have hn' (u : ℝ) : 0≤p' u := by
    by_cases h : u∈Icc a b
    · simpa [p',indicator_of_mem h] using hn u h
    · simp [p',indicator_of_notMem h]
  have E : weight p' x y = weight p x y := cut_weight p hx.1 hy.2
  haveI : IsFiniteMeasure (weight p x y) := by
    rw [←E]; exact weight_finite hp' hn' x y
  have hne : weight p x y ≠ 0 := by
    rw [←E]
    apply weight_ne (z:=z) hp' hn' hxy.le
    rw [mass_eq hp',cut_int p hx.1 hy.2 hxy.le]; exact hm
  have hf : Full z (weight p x y) := by
    apply bounded_full (B:=B) hz
    filter_upwards [weight_ae_mem p x y] with u hu
    exact hb u ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩
  exact ⟨joint_pos hf hne (fun t ht=>pos_skew hf hne (hs.1 x hx y hy hxy hm) t ht),
    joint_neg hf hne (fun t ht=>neg_skew hf hne (hs.2 x hx y hy hxy hm) t ht)⟩
include hB
theorem local_affine_joint (qi : QiUniformSign)
    (ha : ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫v in a..u,p v)) :
    LocalJoint p z a b :=
  local_joint_of_separate hp hn hz hb ((local_rigidity hp hn hz hB hb qi).mpr ha)
end Qi
