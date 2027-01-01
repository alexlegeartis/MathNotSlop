import Assemble
namespace Honey
noncomputable section
theorem d_bound (v : Cell) : ‖baseD v‖≤1 := by
  unfold baseD; split <;> norm_num [Prod.norm_def,Real.norm_eq_abs]
theorem base_bound {t : ℝ} (ht : 0≤t) (v : Cell) : ‖base t v-cast v‖≤t := by
  simp only [base,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  nlinarith [d_bound v]
theorem shift_bound {ρ : ℝ} (hρ : 0<ρ) (W : Anchor → Move)
    (hw : ∀ a, ‖W a‖<ρ) (v : Cell) : ‖globalDelta W v‖<ρ := by
  unfold globalDelta
  split
  · exact lt_of_le_of_lt (norm_le_pi_norm _ _) (hw _)
  · simpa using hρ
theorem raw_bound {ρ : ℝ} (hρ : 0<ρ) {t : ℝ} (ht : 0≤t) (ht' : t<ρ) (W : Anchor → Move)
    (hw : ∀ a, ‖W a‖<ρ) (v : Cell) : ‖globalRaw t W v-cast v‖<2*ρ := by
  have E : globalRaw t W v-cast v = (base t v-cast v)+globalDelta W v := by
    unfold globalRaw; abel
  rw [E]
  exact (norm_add_le _ _).trans_lt (by linarith [base_bound ht v,shift_bound hρ W hw v])
theorem len_phys_norm (v : Raw) : len (physical v) ≤ ‖v‖ := by
  rw [len_phys,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  unfold Hlen
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hx : |v.1|≤‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hy : |v.2|≤‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    have sx : v.1^2≤‖v‖^2 := by nlinarith [sq_abs v.1,abs_nonneg v.1,norm_nonneg v]
    have sy : v.2^2≤‖v‖^2 := by nlinarith [sq_abs v.2,abs_nonneg v.2,norm_nonneg v]
    nlinarith
theorem physical_bound {ρ : ℝ} (hρ : 0<ρ) {t : ℝ} (ht : 0≤t) (ht' : t<ρ) (W : Anchor → Move)
    (hw : ∀ a, ‖W a‖<ρ) (v : Cell) :
    len (physical (globalRaw t W v)-physical (cast v))<2*ρ := by
  rw [← physical_sub]
  exact (len_phys_norm _).trans_lt (raw_bound hρ ht ht' W hw v)
end
end Honey
