import Geometry
import Rank
import Scalar
import Square
namespace Katona
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
open Classical
variable (K : ℕ → Set Ω)
theorem mix_inverse (hk : ∀ j, IsCompact (K j)) (hq : ∀ j, pi (K j) ≠ 0)
    {A : Set (X K)} (hA : MeasurableSet A) (j : ℕ) :
    pi (K j ∩ lift K j ⁻¹' A) ≤ mix K pi weight A / weight j := by
  have H := mix_le K pi weight (fun j => (hk j).isClosed.measurableSet) hA j
  have P : weight j ≤ weight j / pi (K j) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (hq j)) (Or.inl (measure_ne_top _ _))).mpr
    calc
      _ ≤ weight j * 1 := by gcongr; exact prob_le_one
      _ = _ := mul_one _
  apply (ENNReal.le_div_iff_mul_le (Or.inl (weight_pos j).ne') (Or.inl (weight_top j))).mpr
  rw [mul_comm]
  exact (show weight j * pi (K j ∩ lift K j ⁻¹' A) ≤ _ by gcongr).trans H
theorem lower_j (H : MixInput) (hk : ∀ j, IsCompact (K j))
    (hq : ∀ j, (3/4:ℝ≥0∞) < pi (K j))
    (α : ℝ) (ha : α ≤ 1) (j : ℕ) :
    weight j * (size j : ℝ≥0∞)/6 ≤ lam (mix K pi weight) (edges rank K) α := by
  let s : ℝ≥0∞ := size j
  let p := weight j
  let ρ := p/s
  let ν := witness (rank j) (K j) (lift K j)
  have hp0 : p ≠ 0 := (weight_pos j).ne'
  have hp1 : p ≠ ∞ := weight_top j
  have hs0 : s ≠ 0 := (size_pos j).ne'
  have hs1 : s ≠ ∞ := ENNReal.natCast_ne_top _
  have hq0 (i : ℕ) : pi (K i) ≠ 0 := ((show (0:ℝ≥0∞)<3/4 from ENNReal.div_pos (by norm_num) (by simp)).trans (hq i)).ne'
  have hρ : 0 < ρ := ENNReal.div_pos hp0 hs1
  have hρ1 : ρ ≤ 1 := by
    apply (ENNReal.div_le_iff hs0 hs1).mpr
    simpa using (weight_le j).trans (size_ge j)
  have hk0 : 3*s/p ≠ 0 := (ENNReal.div_pos (ENNReal.mul_pos (by norm_num) hs0).ne' hp1).ne'
  have hk1 : 3*s/p ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hs1) hp0
  have hm : s^2/2 ≤ ν (edges rank K) := by
    dsimp only [ν]
    rw [witness_support (lift_meas K j (hk j).isClosed.measurableSet)
        (edge_compact _ _ hk).isClosed.measurableSet (fun x y h => edge_lift _ _ j x y h)]
    rw [show s^2 = (Fintype.card (Gen (rank j)) : ℝ≥0∞) from (d_eq j).symm]
    exact witness_mass (hk j).isClosed.measurableSet (lift_meas K j (hk j).isClosed.measurableSet) (hq j).le
  have Hsq (A B : Set (X K)) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (he : mix K pi weight A = mix K pi weight B) (hsmall : mix K pi weight A ≤ ρ) :
      ν (A ×ˢ B) ≤ (3*s/p) * mix K pi weight A := by
    have h₀ := witness_square H (r:=rank j) (hk j).isClosed.measurableSet
      (lift_meas K j (hk j).isClosed.measurableSet) hA hB
    rw [d_eq] at h₀
    apply h₀.trans
    have hA' := mix_inverse K hk hq0 hA j
    have hB' := mix_inverse K hk hq0 hB j
    rw [← he] at hB'
    have hT : s * mix K pi weight A ≤ p := by
      have hm := (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hs1)).mp hsmall
      simpa [mul_comm] using hm
    exact scalar_sq hp0 hp1 hA' hB' (u_le j) hT
  exact (scalar_ratio hp0 hp1 hk0 hk1).trans
    (lam_lower ν hρ hk1 hk0 hm Hsq α ha hρ1)
theorem lower (H : MixInput) (hk : ∀ j, IsCompact (K j))
    (hq : ∀ j, (3/4:ℝ≥0∞) < pi (K j))
    (α : ℝ) (ha : α ≤ 1) :
    lam (mix K pi weight) (edges rank K) α = ∞ := by
  apply top_unique
  exact le_of_tendsto_of_tendsto' weight_growth tendsto_const_nhds (lower_j K H hk hq α ha)
end
end Katona
