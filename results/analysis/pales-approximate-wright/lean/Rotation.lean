import Model
import Penalty
import Sup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Pales
open Set
theorem rotation_step {H : ℝ → ℝ} {e δ u v : ℝ}
    (hW : Wright (Icc 0 1) e δ H) (h0 : H 0 = 0) (h1 : H 1 = 0)
    (he : 0 ≤ e) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    ∃ w ∈ Icc (0:ℝ) 1, H u+H v ≤ H w+4*δ+4*e*(u*(1-u)) := by
  by_cases h : u+v ≤ 1
  · let w := u+v
    have hw : 0 < w := by dsimp [w]; linarith [hu.1,hv.1]
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.le,h⟩
    let t := u/w
    have ht : t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hu.1.le hw.le,(div_le_iff₀ hw).mpr (by dsimp [w]; linarith [hv.1])⟩
    have hu' : t*w+(1-t)*0 = u := by
      dsimp [t]; field_simp; ring
    have hv' : (1-t)*w+t*0 = v := by
      dsimp [t,w]; field_simp [show u+v ≠ 0 from hw.ne']; ring
    have hp : t*(1-t)*|w-0| = u*v/(u+v) := by
      rw [sub_zero,abs_of_pos hw]
      dsimp [t,w]; field_simp [show u+v ≠ 0 from hw.ne']; ring
    have hp' : 4*e*t*(1-t)*|w-0| ≤ 4*e*(u*(1-u)) := by
      calc
        _ = 4*e*(t*(1-t)*|w-0|) := by ring
        _ = 4*e*(u*v/(u+v)) := by rw [hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left (penalty_left hu.1.le hv.1 h) (by positivity)
    have H := hW w hw' 0 ⟨le_rfl,zero_le_one⟩ t ht
    rw [hu',hv',h0] at H
    exact ⟨w,hw',by linarith⟩
  · have hs : 1 < u+v := lt_of_not_ge h
    let w := u+v-1
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨by dsimp [w]; linarith,by dsimp [w]; linarith [hu.2,hv.2]⟩
    have hden : 0 < 2-u-v := by linarith [hu.2,hv.2]
    let t := (1-v)/(2-u-v)
    have ht : t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [hv.2]) hden.le,(div_le_iff₀ hden).mpr (by linarith [hu.2])⟩
    have hu' : t*1+(1-t)*w = u := by
      dsimp [t,w]; field_simp [hden.ne']; ring
    have hv' : (1-t)*1+t*w = v := by
      dsimp [t,w]; field_simp [hden.ne']; ring
    have hp : t*(1-t)*|1-w| = (1-u)*(1-v)/(2-u-v) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hw'.2)]
      dsimp [t,w]; field_simp [hden.ne']; ring
    have hp' : 4*e*t*(1-t)*|1-w| ≤ 4*e*(u*(1-u)) := by
      calc
        _ = 4*e*(t*(1-t)*|1-w|) := by ring
        _ = 4*e*((1-u)*(1-v)/(2-u-v)) := by rw [hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left (penalty_right hu.2.le hv.2 hs.le) (by positivity)
    have H := hW 1 ⟨zero_le_one,le_rfl⟩ w hw' t ht
    rw [hu',hv',h1] at H
    exact ⟨w,hw',by linarith⟩
theorem segment_bound {H : ℝ → ℝ} {e δ : ℝ}
    (hW : Wright (Icc 0 1) e δ H) (h0 : H 0 = 0) (h1 : H 1 = 0)
    (hb : BoundedOn (Icc 0 1) H) (he : 0 ≤ e) (hd : 0 ≤ δ)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    H u ≤ 4*δ+4*e*(u*(1-u)) := by
  rcases hu.1.eq_or_lt with hz|hz
  · rw [← hz,h0]; simp; linarith
  rcases hu.2.eq_or_lt with h1u|h1u
  · rw [h1u,h1]; simp; linarith
  apply rotationSup hb u (4*δ+4*e*(u*(1-u)))
  intro v hv
  obtain ⟨w,hw,H⟩ := rotation_step hW h0 h1 he ⟨hz,h1u⟩ hv
  exact ⟨w,hw,by linarith⟩
end Pales
