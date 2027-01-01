import Normalize

open Set
namespace Steinwart
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Steinwart, Lemma 8.3 (2015), pp.21–22, proved directly in the kernel. -/
theorem unit_distance : UnitKernelDistance E := by
  intro z hz x
  let S : Set E := {y | z y = 0}
  have hnonempty : S.Nonempty := ⟨0,map_zero z⟩
  apply le_antisymm
  · by_cases hx : z x = 0
    · have hmem : x ∈ S := hx
      change Metric.infDist x S ≤ |z x|
      simp [Metric.infDist_zero_of_mem hmem, hx]
    · by_contra! h
      let d := Metric.infDist x S
      have hzx : 0 < |z x| := abs_pos.mpr hx
      have hd : 0 < d := hzx.trans h
      let a := |z x| / d
      have ha0 : 0 ≤ a := div_nonneg hzx.le hd.le
      have ha1 : a < 1 := (div_lt_one hd).2 h
      have hsome : ∃ y : E, a * ‖y‖ < ‖z y‖ := by
        by_contra! H
        have hn := z.opNorm_le_bound ha0 H
        rw [hz] at hn
        linarith
      obtain ⟨y,hy⟩ := hsome
      have hzy : 0 < |z y| := lt_of_le_of_lt (mul_nonneg ha0 (norm_nonneg _)) hy
      let v := x - (z x / z y) • y
      have hv : v ∈ S := by
        change z (x - (z x / z y) • y) = 0
        rw [map_sub,map_smul,smul_eq_mul]
        have hne : z y ≠ 0 := abs_pos.mp hzy
        field_simp <;> ring
      have hdle : d ≤ dist x v := Metric.infDist_le_dist_of_mem hv
      have hdist : dist x v = (|z x| / |z y|) * ‖y‖ := by
        rw [dist_eq_norm]
        change ‖x - (x - (z x / z y) • y)‖ = _
        rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_div]
      rw [hdist] at hdle
      change |z x| / d * ‖y‖ < |z y| at hy
      have h1 := (div_mul_eq_mul_div (|z x|) d ‖y‖) ▸ hy
      have h2 := (div_lt_iff₀ hd).1 h1
      have h3 := (le_div_iff₀ hzy).1 (show d ≤ |z x| * ‖y‖ / |z y| from by
        rwa [← div_mul_eq_mul_div])
      nlinarith
  · apply (Metric.le_infDist hnonempty).2
    intro y hy
    change z y = 0 at hy
    have H := z.le_opNorm (x-y)
    rw [map_sub,hy,sub_zero,hz,one_mul,Real.norm_eq_abs] at H
    simpa [dist_eq_norm] using H

end
end Steinwart
