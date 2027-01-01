import Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def hvol (m:ℕ) : Measure (H m) :=
  volume.withDensity (fun p:H m=>ENNReal.ofReal ((p.2^(2*m+1))⁻¹))

def cube {m:ℕ} (a:V m) (r:ℝ) : Set (V m) :=
  Set.Icc (fun i=>a i-r) (fun i=>a i+r)

def box {m:ℕ} (a b:V m) (r s l u:ℝ) : Set (H m) :=
  (cube a r ×ˢ cube b s) ×ˢ Set.Icc l u

lemma mem_cube {m:ℕ} {a x:V m} {r:ℝ} : x∈cube a r ↔ ∀ i, |x i-a i|≤r := by
  constructor
  · intro h i
    have H₁:=h.1 i
    have H₂:=h.2 i
    dsimp at H₁ H₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    exact ⟨fun i=>(show a i-r≤x i by linarith [(abs_le.mp (h i)).1]),
      fun i=>(show x i≤a i+r by linarith [(abs_le.mp (h i)).2])⟩
lemma mem_box {m:ℕ} {p:H m} {a b:V m} {r s l u:ℝ} :
    p∈box a b r s l u ↔ (∀ i,|p.1.1 i-a i|≤r) ∧ (∀ i,|p.1.2 i-b i|≤s) ∧ l≤p.2 ∧ p.2≤u := by
  simp [box,mem_cube,and_assoc]

lemma measurable_cube {m:ℕ} (a:V m) (r:ℝ) : MeasurableSet (cube a r) := isClosed_Icc.measurableSet
lemma measurable_box {m:ℕ} (a b:V m) (r s l u:ℝ) : MeasurableSet (box a b r s l u) :=
  ((measurable_cube a r).prod (measurable_cube b s)).prod measurableSet_Icc

lemma volume_cube {m:ℕ} (a:V m) {r:ℝ} (hr:0≤r) :
    volume (cube a r)=ENNReal.ofReal ((2*r)^m) := by
  unfold cube
  rw [Real.volume_Icc_pi]
  have E:∀i:Fin m,a i+r-(a i-r)=2*r:=by intro i; ring
  simp_rw [E]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0≤2*r)]

theorem volume_box {m:ℕ} (a b:V m) {r s l u:ℝ} (hr:0≤r) (hs:0≤s) (_hlu:l≤u) :
    volume (box a b r s l u)=ENNReal.ofReal ((2*r)^m*(2*s)^m*(u-l)) := by
  unfold box
  change ((volume:Measure (X m)).prod (volume:Measure ℝ)) _=_
  rw [Measure.prod_prod]
  change ((volume:Measure (V m)).prod (volume:Measure (V m))) _ * volume (Icc l u)=_
  rw [Measure.prod_prod,volume_cube a hr,volume_cube b hs,Real.volume_Icc]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤(2*r)^m),←ENNReal.ofReal_mul (by positivity : 0≤(2*r)^m*(2*s)^m)]

/-- Bound the actual hyperbolic density over an ordinary rectangular box.
    This is derived from the exact density and Lebesgue product measures. -/
theorem hvol_box_le {m:ℕ} (a b:V m) {r s l u:ℝ} (hr:0≤r) (hs:0≤s) (hl:0<l) (hlu:l≤u) :
    hvol m (box a b r s l u) ≤
      ENNReal.ofReal ((2*r)^m*(2*s)^m*(u-l)/l^(2*m+1)) := by
  unfold hvol
  rw [withDensity_apply _ (measurable_box a b r s l u)]
  calc
    _ ≤ ∫⁻ p in box a b r s l u, ENNReal.ofReal ((l^(2*m+1))⁻¹) ∂(volume:Measure (H m)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurable_box a b r s l u)] with p hp
      have hh: l≤p.2:= (mem_box.mp hp).2.2.1
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (pow_pos hl _) (pow_le_pow_left₀ hl.le hh _)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,volume_box a b hr hs hlu,
        ←ENNReal.ofReal_mul (by positivity : 0≤(l^(2*m+1))⁻¹)]
      congr 1
      rw [div_eq_mul_inv,mul_comm]

theorem hvol_box_ge {m:ℕ} (a b:V m) {r s l u:ℝ} (hr:0≤r) (hs:0≤s) (hl:0<l) (hlu:l≤u) :
    ENNReal.ofReal ((2*r)^m*(2*s)^m*(u-l)/u^(2*m+1)) ≤
      hvol m (box a b r s l u) := by
  have hu:=hl.trans_le hlu
  unfold hvol
  rw [withDensity_apply _ (measurable_box a b r s l u)]
  calc
    _ = ∫⁻ p in box a b r s l u, ENNReal.ofReal ((u^(2*m+1))⁻¹) ∂(volume:Measure (H m)) := by
      rw [lintegral_const,Measure.restrict_apply_univ,volume_box a b hr hs hlu,
        ←ENNReal.ofReal_mul (by positivity : 0≤(u^(2*m+1))⁻¹)]
      congr 1
      rw [div_eq_mul_inv,mul_comm]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurable_box a b r s l u)] with p hp
      have hh:p.2≤u:= (mem_box.mp hp).2.2.2
      have hp0:0<p.2:=hl.trans_le (mem_box.mp hp).2.2.1
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (pow_pos hp0 _) (pow_le_pow_left₀ hp0.le hh _)

lemma finite_union_bound {m N:ℕ} {C:ℝ≥0∞} (A:Fin N→Set (H m))
    (h:∀ i,hvol m (A i)≤C) :
    hvol m (⋃ i,A i)≤(N:ℝ≥0∞)*C := by
  calc
    _ ≤ ∑' i,hvol m (A i):=measure_iUnion_le _
    _ ≤ ∑' i:Fin N,C:=ENNReal.tsum_le_tsum h
    _ = _ := by rw [tsum_fintype]; simp

lemma geo_half_finite (C:ℝ≥0∞) (hC:C<⊤) :
    (∑' n:ℕ,C*(1/2:ℝ≥0∞)^n)<⊤ := by
  rw [ENNReal.tsum_mul_left]
  have H := tsum_geometric_lt_top.mpr (by norm_num : (1/2:ℝ≥0∞)<1)
  exact ENNReal.mul_lt_top hC H

end RH
