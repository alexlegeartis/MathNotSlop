import Rearrange
import Regularity
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

def cornerStep (j : ℕ) : ℝ := eps j/2

theorem cornerStep_pos (j : ℕ) : 0 < cornerStep j := by unfold cornerStep; linarith [eps_pos j]
theorem cornerStep_le (j : ℕ) : cornerStep j ≤ r j/4 := by unfold cornerStep; linarith [eps_le_r j]
theorem cornerStep_small (j : ℕ) : cornerStep j ≤ 1/3 := by
  have hr : r j ≤ 1/64 := by unfold r; linarith [dy_le_one j]
  linarith [cornerStep_le j]

theorem corner_values {j : ℕ} {x : ℝ}
    (hl : c j-3*cornerStep j/4 ≤ x) (hu : x ≤ c j-cornerStep j/2) :
    rearr f x = middle j+slope j*(c j-x) ∧
    rearr f (x+cornerStep j)=middle j ∧
    rearr f (x+2*cornerStep j)=middle j ∧
    rearr f (x+3*cornerStep j)=middle j := by
  have hh := cornerStep_pos j
  have he : cornerStep j < eps j := by unfold cornerStep; linarith [eps_pos j]
  have hsmall := cornerStep_le j
  have hδ0 : 0 ≤ c j-x := by linarith
  have hδ : c j-x < eps j := by linarith
  have hleft := rearr_left hδ0 hδ
  rw [show c j-(c j-x)=x by ring] at hleft
  refine ⟨hleft, ?_, ?_, ?_⟩
  · exact rearr_plateau (by linarith) (by linarith [r_pos j])
  · exact rearr_plateau (by linarith) (by linarith [r_pos j])
  · exact rearr_plateau (by linarith) (by linarith [r_pos j])

theorem corner_abs {j k : ℕ} (hk : k=2 ∨ k=3) {x : ℝ}
    (hl : c j-3*cornerStep j/4 ≤ x) (hu : x ≤ c j-cornerStep j/2) :
    slope j*cornerStep j/2 ≤ |dif k (rearr f) (cornerStep j) x| := by
  obtain ⟨h0,h1,h2,h3⟩ := corner_values hl hu
  have hs : 0 < slope j := slope_pos j
  have hh : 0 < cornerStep j := cornerStep_pos j
  have hpos : 0 ≤ slope j*(c j-x) := mul_nonneg hs.le (by linarith)
  have hlo : slope j*cornerStep j/2 ≤ slope j*(c j-x) := by
    have H := mul_le_mul_of_nonneg_left (show cornerStep j/2 ≤ c j-x by linarith) hs.le
    linarith
  rcases hk with rfl|rfl
  · simp [dif,d2,h0,h1,h2]
    rw [show middle j-2*middle j+(middle j+slope j*(c j-x))=slope j*(c j-x) by ring,abs_of_nonneg hpos]
    exact hlo
  · simp [dif,d3,h0,h1,h2,h3]
    rw [abs_of_pos hs,abs_of_nonneg (by linarith : 0 ≤ c j-x)]
    exact hlo

theorem window_subset {j k : ℕ} (hk : k=2 ∨ k=3) :
    Icc (c j-3*cornerStep j/4) (c j-cornerStep j/2) ⊆ Icc 0 (1-(k:ℝ)*cornerStep j) := by
  intro x hx
  have hh := cornerStep_pos j
  have hsmall := cornerStep_le j
  have hleft := (local_inside j).1
  have hright := start_lt (j+1)
  have he : cornerStep j < eps j := by unfold cornerStep; linarith [eps_pos j]
  rw [start_succ] at hright
  have hc : c j= start j+3*r j := rfl
  have hk3 : (k:ℝ) ≤ 3 := by rcases hk with rfl|rfl <;> norm_num
  have hkh := mul_le_mul_of_nonneg_right hk3 hh.le
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem corner_norm {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k=2 ∨ k=3) (j : ℕ) :
    ENNReal.ofReal (slope j*cornerStep j/2*(cornerStep j/4)^(1/p)) ≤
      intervalNorm p (dif k (rearr f) (cornerStep j)) 0 (1-(k:ℝ)*cornerStep j) := by
  have hh := cornerStep_pos j
  have hs := slope_pos j
  have hvol : c j-3*cornerStep j/4 ≤ c j-cornerStep j/2 := by linarith
  unfold intervalNorm
  have hμ : volume.restrict (Icc (c j-3*cornerStep j/4) (c j-cornerStep j/2)) ≤
      volume.restrict (Icc 0 (1-(k:ℝ)*cornerStep j)) := Measure.restrict_mono (window_subset hk) le_rfl
  have H := L_lower hp (show 0 ≤ slope j*cornerStep j/2 by positivity) hvol hμ
      (dif k (rearr f) (cornerStep j)) (fun x hx => corner_abs hk hx.1 hx.2)
  rw [show (c j-cornerStep j/2)-(c j-3*cornerStep j/4)=cornerStep j/4 by ring] at H
  exact H

theorem cornerStep_order {p : ℝ} (j : ℕ) : cornerStep j ≤ 1/(order p:ℝ) := by
  rcases order_cases p with h|h
  · rw [h]; norm_num; linarith [cornerStep_small j]
  · rw [h]; norm_num; exact cornerStep_small j

theorem no_bound_rearr {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1/(order p:ℝ) →
      intervalNorm p (dif (order p) (rearr f) h) 0 (1-(order p:ℝ)*h) ≤ ENNReal.ofReal (C*h^(1+1/p)) := by
  rintro ⟨C,hC,h⟩
  have hp0 : 0 < p := by linarith
  have hz : 0 < (1/4:ℝ)^(1/p)/2 := by positivity
  have hlarge (j : ℕ) : slope j*((1/4:ℝ)^(1/p)/2) ≤ C := by
    have hh := cornerStep_pos j
    have hl := corner_norm hp0 (order_cases p) j
    have hu := h (cornerStep j) hh (cornerStep_order j)
    have hcomp := hl.trans hu
    have hreal : slope j*cornerStep j/2*(cornerStep j/4)^(1/p) ≤ C*(cornerStep j)^(1+1/p) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity [slope_pos j,cornerStep_pos j])).1 hcomp
    have heq : slope j*cornerStep j/2*(cornerStep j/4)^(1/p) =
        (slope j*((1/4:ℝ)^(1/p)/2))*(cornerStep j)^(1+1/p) := by
      rw [show cornerStep j/4=cornerStep j*(1/4) by ring,Real.mul_rpow hh.le (by norm_num : (0:ℝ) ≤ 1/4),
        Real.rpow_add hh,Real.rpow_one]
      ring
    rw [heq] at hreal
    exact le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos hh _)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C/((1/4:ℝ)^(1/p)/2)) (by norm_num : (1:ℝ) < 2)
  rw [← slope_eq] at hj
  exact (not_lt_of_ge (hlarge j)) ((div_lt_iff₀ hz).1 hj)

theorem rearr_not_critical {p : ℝ} (hp : 1 ≤ p) : ¬ Critical p (rearr f) := by
  intro h
  exact no_bound_rearr hp h.2.2
end
end Kolyada
