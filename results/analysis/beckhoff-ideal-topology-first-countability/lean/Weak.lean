import Quotient
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Standard weak sequential compactness of the Hilbert unit ball (e.g.
Brezis, Functional Analysis, Thm 3.18: a bounded sequence in a reflexive
Banach space has a weakly convergent subsequence). The precise interface
uses Riesz representation of functionals in a complex Hilbert space. -/
def WeakSubseq (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Prop :=
  ∀ u : ℕ→Sphere H, ∃ v : H, ‖v‖≤1 ∧ ∃ f : ℕ→ℕ, StrictMono f ∧
    ∀ y : H, Tendsto (fun n => ⟪y,(u (f n)).val⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ)
theorem weak_unit_strong (u : ℕ→Sphere H) (v : Sphere H)
    (h : Tendsto (fun n => ⟪v.val,(u n).val⟫_ℂ) atTop (𝓝 ⟪v.val,v.val⟫_ℂ)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun n => (⟪v.val,(u n).val⟫_ℂ).re) atTop (𝓝 1) := by
    rw [own_inner] at h
    simpa only [Function.comp_def,Complex.one_re] using (Complex.continuous_re.tendsto 1).comp h
  have hsq : Tendsto (fun n => ‖(u n).val-v.val‖^2) atTop (𝓝 0) := by
    have hh2 : Tendsto (fun n => (1:ℝ)-2*(⟪v.val,(u n).val⟫_ℂ).re+1) atTop (𝓝 (1-2*1+1)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hh)).add tendsto_const_nhds
    convert hh2 using 1
    · funext n
      rw [norm_sub_sq (𝕜 := ℂ),inner_re_symm (𝕜 := ℂ) (u n).val v.val,(u n).2,v.2]
      change (1:ℝ)^2-2*(⟪v.val,(u n).val⟫_ℂ).re+1^2 = _
      ring
    · norm_num
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs
theorem inner_diff_tendsto (u : ℕ→Sphere H) (v : H)
    (h : ∀ y : H, Tendsto (fun n => ⟪y,(u n).val⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ))
    (y : H) :
    Tendsto (fun n => ⟪(u n).val-v,y⟫_ℂ) atTop (𝓝 0) := by
  have hh := (Complex.continuous_conj.tendsto ⟪y,v⟫_ℂ).comp (h y)
  have he : Tendsto (fun n => ⟪(u n).val,y⟫_ℂ) atTop (𝓝 ⟪v,y⟫_ℂ) := by
    simpa only [Function.comp_def,inner_conj_symm] using hh
  simpa only [inner_sub_left,sub_self] using he.sub (tendsto_const_nhds (x:=⟪v,y⟫_ℂ))
theorem denom_tendsto (u : ℕ→Sphere H) (v : H)
    (h : Tendsto (fun n => ⟪v,(u n).val⟫_ℂ) atTop (𝓝 ⟪v,v⟫_ℂ)) :
    Tendsto (fun n => ⟪(u n).val-v,(u n).val⟫_ℂ) atTop (𝓝 (1-⟪v,v⟫_ℂ)) := by
  have hh := (tendsto_const_nhds (x:=(1:ℂ))).sub h
  convert hh using 1
  funext n
  rw [inner_sub_left,own_inner]
end
end Beckhoff
