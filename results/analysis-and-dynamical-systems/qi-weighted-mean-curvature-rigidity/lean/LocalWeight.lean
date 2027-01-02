import WeightedMain
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
def LocalPos (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0 < (∫ u in x..y,p u) → Pos z (weight p x y)
def LocalNeg (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0 < (∫ u in x..y,p u) → Neg z (weight p x y)
def LocalJoint (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0 < (∫ u in x..y,p u) →
    JointPos z (weight p x y) ∧ JointNeg z (weight p x y)
lemma logMean_ae {z z' : ℝ→ℝ} {ν : Measure ℝ} (h : z =ᵐ[ν] z') :
    logMean z ν = logMean z' ν := by
  have E (k : ℕ) (t : ℝ) : mom z ν k t = mom z' ν k t := by
    unfold mom
    apply integral_congr_ae
    filter_upwards [h] with u hu; simp only [hu]
  funext r s
  unfold logMean
  apply intervalIntegral.integral_congr
  intro u hu
  simp only [mean,rat,E]
lemma weight_ae_mem (p : ℝ→ℝ) (x y : ℝ) :
    ∀ᵐ u ∂weight p x y, u∈Icc x y := by
  unfold weight
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun u hu=>⟨hu.1.le,hu.2⟩)
lemma cut_weight (p : ℝ→ℝ) {a b x y : ℝ} (hx : a≤x) (hy : y≤b) :
    weight ((Icc a b).indicator p) x y = weight p x y := by
  unfold weight
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc x y))] with u hu
  rw [Set.indicator_of_mem (show u∈Icc a b from ⟨hx.trans hu.1.le,hu.2.trans hy⟩)]
lemma cut_z_ae (p z : ℝ→ℝ) {a b x y : ℝ} (hx : a≤x) (hy : y≤b) :
    (Icc a b).indicator z =ᵐ[weight p x y] z := by
  filter_upwards [weight_ae_mem p x y] with u hu
  exact Set.indicator_of_mem (show u∈Icc a b from ⟨hx.trans hu.1,hu.2.trans hy⟩) _
lemma cut_int (p : ℝ→ℝ) {a b x y : ℝ} (hx : a≤x) (hy : y≤b) (hxy : x≤y) :
    (∫ u in x..y,(Icc a b).indicator p u) = ∫u in x..y,p u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hxy] at hu
  exact Set.indicator_of_mem (show u∈Icc a b from ⟨hx.trans hu.1,hu.2.trans hy⟩) _
variable {p z : ℝ→ℝ} {a b B : ℝ}
    (hp : IntegrableOn p (Icc a b)) (hn : ∀u∈Icc a b,0≤p u)
    (hz : Measurable z) (hB:0≤B) (hb:∀u∈Icc a b,|z u|≤B)
include hp hn hz hB hb
theorem local_rigidity (qi : QiUniformSign) :
    (LocalPos p z a b ∧ LocalNeg p z a b) ↔
      ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫v in a..u,p v) := by
  let p' := (Icc a b).indicator p
  let z' := (Icc a b).indicator z
  have hp' : Integrable p' := (integrable_indicator_iff measurableSet_Icc).mpr hp
  have hn' (u : ℝ) : 0≤p' u := by
    by_cases h : u∈Icc a b
    · simpa [p',indicator_of_mem h] using hn u h
    · simp [p',indicator_of_notMem h]
  have hz' : Measurable z' := hz.indicator measurableSet_Icc
  have hb' (u : ℝ) : |z' u|≤B := by
    by_cases h : u∈Icc a b
    · simpa [z',indicator_of_mem h] using hb u h
    · simpa [z',indicator_of_notMem h] using hB
  have mass {x y : ℝ} (hx:a≤x) (hy:y≤b) (hxy:x≤y) :
      dm p' z' 0 x y = ∫u in x..y,p u := by
    rw [mass_eq hp']; exact cut_int p hx hy hxy
  have law {x y : ℝ} (hx : a≤x) (hy : y≤b) : weight p' x y = weight p x y := cut_weight p hx hy
  have logEq {x y : ℝ} (hx:a≤x) (hy:y≤b) :
      logMean z' (weight p' x y) = logMean z (weight p x y) := by
    rw [law hx hy]
    exact logMean_ae (cut_z_ae p z hx hy)
  have PE : AllPos p' z' a b ↔ LocalPos p z a b := by
    unfold AllPos LocalPos
    constructor <;> intro H x hx y hy hxy hm
    · rw [← mass hx.1 hy.2 hxy.le] at hm
      have q := H x hx y hy hxy hm
      unfold Pos at q ⊢
      rwa [logEq hx.1 hy.2] at q
    · rw [mass hx.1 hy.2 hxy.le] at hm
      have q := H x hx y hy hxy hm
      unfold Pos at q ⊢
      rwa [logEq hx.1 hy.2]
  have NE : AllNeg p' z' a b ↔ LocalNeg p z a b := by
    unfold AllNeg LocalNeg
    constructor <;> intro H x hx y hy hxy hm
    · rw [←mass hx.1 hy.2 hxy.le] at hm
      have q := H x hx y hy hxy hm
      unfold Neg at q ⊢
      rwa [logEq hx.1 hy.2] at q
    · rw [mass hx.1 hy.2 hxy.le] at hm
      have q := H x hx y hy hxy hm
      unfold Neg at q ⊢
      rwa [logEq hx.1 hy.2]
  rw [←PE,←NE,rigidity hp' hn' hz' hB hb' qi, law le_rfl le_rfl]
  constructor <;> rintro ⟨c,m,h⟩ <;> refine ⟨c,m,?_⟩
  · filter_upwards [h,weight_ae_mem p a b] with u hu hmem
    rwa [show z' u=z u from indicator_of_mem hmem _,cut_int p le_rfl hmem.2 hmem.1] at hu
  · filter_upwards [h,weight_ae_mem p a b] with u hu hmem
    rwa [show z' u=z u from indicator_of_mem hmem _,cut_int p le_rfl hmem.2 hmem.1]
end Qi
