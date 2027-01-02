import Slope
namespace WaterSlope
open Set Filter MeasureTheory
open scoped Topology
theorem abs_bounds {U : Set ℝ} (hu : MeasurableSet U) (x y : ℝ) :
    |x-y|≤|h U x-h U y| ∧ |h U x-h U y|≤2*|x-y| := by
  rcases le_total x y with hxy|hyx
  · obtain ⟨hl,hh⟩:=bounds hu hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (by linarith),neg_sub,neg_sub]
    exact ⟨hl,hh⟩
  · obtain ⟨hl,hh⟩:=bounds hu hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg (by linarith)]
    exact ⟨hl,hh⟩
theorem h_cont {U : Set ℝ} (hu : MeasurableSet U) : Continuous (h U) := by
  apply LipschitzWith.continuous (K:=2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using (abs_bounds hu x y).2
theorem h_mono {U : Set ℝ} (hu : MeasurableSet U) : StrictMono (h U) := by
  intro x y hxy
  linarith [(bounds hu hxy.le).1]
theorem h_surj {U : Set ℝ} (hu : MeasurableSet U) : Function.Surjective (h U) := by
  intro y
  let R:=1+|y|
  have hR : 0<R := by dsimp [R]; positivity
  have h0 : h U 0=0 := by simp [h]
  have hL : h U (-R)≤y := by
    have H := (bounds hu (show -R≤0 by linarith)).1
    rw [h0] at H
    dsimp [R] at *; linarith [neg_abs_le y]
  have hH : y≤h U R := by
    have H := (bounds hu hR.le).1
    rw [h0] at H
    dsimp [R] at *; linarith [le_abs_self y]
  obtain ⟨x,hx,he⟩:=intermediate_value_Icc (show -R≤R by linarith) (h_cont hu).continuousOn
    (show y∈Icc (h U (-R)) (h U R) from ⟨hL,hH⟩)
  exact ⟨x,he⟩
noncomputable def generator {U : Set ℝ} (hu : MeasurableSet U) : ℝ ≃ₜ ℝ where
  toEquiv := Equiv.ofBijective (h U) ⟨(h_mono hu).injective,h_surj hu⟩
  continuous_toFun := h_cont hu
  continuous_invFun := by
    let e := Equiv.ofBijective (h U) ⟨(h_mono hu).injective,h_surj hu⟩
    change Continuous e.symm
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := (abs_bounds hu (e.symm x) (e.symm y)).1
    change |e.symm x-e.symm y|≤|e (e.symm x)-e (e.symm y)| at H
    simpa [Real.dist_eq] using H
theorem generator_apply {U : Set ℝ} (hu : MeasurableSet U) (x : ℝ) :
    generator hu x=h U x := rfl
end WaterSlope
