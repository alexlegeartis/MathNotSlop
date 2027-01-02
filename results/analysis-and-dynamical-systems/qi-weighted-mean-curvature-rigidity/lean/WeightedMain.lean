import Rigidity
import Uniform
import WeightMap
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {z : Ω→ℝ} {μ : Measure Ω}
lemma pos_of_joint (h : JointPos z μ) : Pos z μ := by
  constructor
  · intro r hr
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy d e hd he hde
    have H := h.2 (show (r,x)∈Ioi 0 ×ˢ Ioi 0 from ⟨hr,hx⟩)
      (show (r,y)∈Ioi 0 ×ˢ Ioi 0 from ⟨hr,hy⟩) hd he hde
    change d*logMean z μ r x + e*logMean z μ r y ≤ logMean z μ (d*r+e*r) (d*x+e*y) at H
    rw [←add_mul,hde,one_mul] at H
    exact H
  · intro s hs
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy d e hd he hde
    have H := h.2 (show (x,s)∈Ioi 0 ×ˢ Ioi 0 from ⟨hx,hs⟩)
      (show (y,s)∈Ioi 0 ×ˢ Ioi 0 from ⟨hy,hs⟩) hd he hde
    change d*logMean z μ x s + e*logMean z μ y s ≤ logMean z μ (d*x+e*y) (d*s+e*s) at H
    rw [←add_mul d e s,hde,one_mul] at H
    exact H
lemma neg_of_joint (h : JointNeg z μ) : Neg z μ := by
  constructor
  · intro r hr
    refine ⟨convex_Iio _,?_⟩
    intro x hx y hy d e hd he hde
    have H := h.2 (show (r,x)∈Iio 0 ×ˢ Iio 0 from ⟨hr,hx⟩)
      (show (r,y)∈Iio 0 ×ˢ Iio 0 from ⟨hr,hy⟩) hd he hde
    change logMean z μ (d*r+e*r) (d*x+e*y) ≤ d*logMean z μ r x + e*logMean z μ r y at H
    rw [←add_mul,hde,one_mul] at H
    exact H
  · intro s hs
    refine ⟨convex_Iio _,?_⟩
    intro x hx y hy d e hd he hde
    have H := h.2 (show (x,s)∈Iio 0 ×ˢ Iio 0 from ⟨hx,hs⟩)
      (show (y,s)∈Iio 0 ×ˢ Iio 0 from ⟨hy,hs⟩) hd he hde
    change logMean z μ (d*x+e*y) (d*s+e*s) ≤ d*logMean z μ x s + e*logMean z μ y s at H
    rw [←add_mul d e s,hde,one_mul] at H
    exact H
def AllPos (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0<dm p z 0 x y → Pos z (weight p x y)
def AllNeg (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0<dm p z 0 x y → Neg z (weight p x y)
def AllJoint (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Icc a b, ∀ y∈Icc a b, x<y → 0<dm p z 0 x y →
    JointPos z (weight p x y) ∧ JointNeg z (weight p x y)
variable {p z : ℝ→ℝ} {a b B : ℝ} (hp : Integrable p) (hn : ∀u,0≤p u)
    (hz : Measurable z) (hB:0≤B) (hb:∀u,|z u|≤B)
include hp hn hz hB hb
lemma zeroC_of (hpos : AllPos p z a b) (hneg : AllNeg p z a b) : ZeroC p z a b := by
  intro x hx y hy hxy hm
  letI := weight_finite hp hn x y
  have hf : Full z (weight p x y) := bounded_full (B:=B) hz (Eventually.of_forall hb)
  have he := zero_skew hf (weight_ne hp hn hxy.le hm)
    (hpos x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩ hxy hm)
    (hneg x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩ hxy hm)
  unfold skew at he
  simp_rw [rat0_weight hp hn hz hB hb hxy.le] at he
  unfold polyC QiPoly.C
  field_simp [hm.ne'] at he
  linear_combination he
lemma all_affine (hpos : AllPos p z a b) (hneg : AllNeg p z a b) :
    ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫ v in a..u, p v) :=
  affine_weight hp hz hB hb hn (zeroC_of hp hn hz hB hb hpos hneg)
lemma affine_joint (qi : QiUniformSign)
    (ha : ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫ v in a..u, p v)) :
    AllJoint p z a b := by
  obtain ⟨c,m,h⟩ := ha
  intro x hx y hy hxy hm
  let P := prim p z 0
  let A := c-m*P a
  letI := weight_finite hp hn x y
  have hw : weight p x y ≤ weight p a b := by
    unfold weight
    apply Measure.le_iff.mpr
    intro S hS
    rw [withDensity_apply _ hS,withDensity_apply _ hS]
    apply lintegral_mono_fn' _ (fun _=>le_rfl)
    apply Measure.restrict_mono le_rfl
    exact Measure.restrict_mono (Ioc_subset_Ioc hx.1 hy.2) le_rfl
  have hh : ∀ᵐ u∂weight p x y, z u=A+m*P u := by
    filter_upwards [ae_mono hw h] with u hu
    rw [hu,←mass_eq (z:=z) hp a u]
    unfold A P dm; ring
  have E (k : ℕ) (t : ℝ) : mom z (weight p x y) k t =
      mom (fun u:ℝ=>A+m*u) (intervalLaw (P x) (P y)) k t := by
    unfold mom intervalLaw P
    rw [←weight_map (z:=z) hp hn hxy.le]
    have hc : Continuous P := by unfold P; rw [P_eq]; exact hp.continuous_primitive 0
    rw [integral_map hc.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hh] with u hu
    rw [hu]
  have esf (t : ℝ) : skew z (weight p x y) t =
      skew (fun u:ℝ=>A+m*u) (intervalLaw (P x) (P y)) t := by
    simp only [skew,rat,E]
  have hxy' : P x<P y := sub_pos.mp hm
  obtain ⟨s1,s2⟩ := affine_signs qi hxy' A m
  have hf : Full z (weight p x y) := bounded_full (B:=B) hz (Eventually.of_forall hb)
  have hn' := weight_ne hp hn hxy.le hm
  exact ⟨joint_pos hf hn' (fun t ht=>by rw [esf]; exact s1 t ht),
    joint_neg hf hn' (fun t ht=>by rw [esf]; exact s2 t ht)⟩
theorem rigidity (qi : QiUniformSign) :
    (AllPos p z a b ∧ AllNeg p z a b) ↔
      ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫ v in a..u, p v) := by
  constructor
  · rintro ⟨hpos,hneg⟩; exact all_affine hp hn hz hB hb hpos hneg
  · intro ha
    have H := affine_joint hp hn hz hB hb qi ha
    exact ⟨fun x hx y hy hxy hm=>pos_of_joint (H x hx y hy hxy hm).1,
      fun x hx y hy hxy hm=>neg_of_joint (H x hx y hy hxy hm).2⟩
end Qi
