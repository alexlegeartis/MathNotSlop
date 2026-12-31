import Atomic
open Real
noncomputable section
namespace BM
def meanSq (b c : ℝ) : ℝ := (b^2+c^2)/2
def varBit (b c : ℝ) : ℝ := (b-c)^2/4
def entBit (b c : ℝ) : ℝ :=
  (b^2*Real.log (b^2/meanSq b c)+c^2*Real.log (c^2/meanSq b c))/2

theorem weighted_log_upper (u m : ℝ) (hu : 0≤u) (hm : 0<m) (h : u≤2*m) :
    u*Real.log (u/m)≤u*Real.log 2 := by
  rcases eq_or_lt_of_le hu with h0 | hp
  · simp [←h0]
  have hdiv : u/m≤2 := (div_le_iff₀ hm).2 h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hp hm) hdiv) hu

theorem weighted_log_var (u m : ℝ) (hu : 0≤u) (hm : 0<m) :
    u*Real.log (u/m)≤u*(u/m-1) := by
  rcases eq_or_lt_of_le hu with h0 | hp
  · simp [←h0]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hm)) hu

theorem weighted_log_lower (u m : ℝ) (hu : 0≤u) (hm : 0<m) :
    u-m≤u*Real.log (u/m) := by
  rcases eq_or_lt_of_le hu with h0 | hp
  · rw [← h0]; simp; linarith
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hp hm)
  have he := mul_le_mul_of_nonneg_left hh hu
  rw [inv_div] at he
  have hx : u*(1-m/u)=u-m := by field_simp [hp.ne']
  rwa [hx] at he

theorem bit_entropy_bounds (b c : ℝ) :
    0≤entBit b c ∧ entBit b c≤Real.log 2*meanSq b c ∧ entBit b c≤4*varBit b c := by
  have hm0 : 0≤meanSq b c := by unfold meanSq; positivity
  rcases eq_or_lt_of_le hm0 with hm | hm
  · have hb : b=0 := by unfold meanSq at hm; nlinarith
    have hc : c=0 := by unfold meanSq at hm; nlinarith
    simp [hb,hc,entBit,meanSq,varBit]
  have hb : b^2≤2*meanSq b c := by unfold meanSq; nlinarith
  have hc : c^2≤2*meanSq b c := by unfold meanSq; nlinarith
  have hbe := weighted_log_upper (b^2) (meanSq b c) (sq_nonneg _) hm hb
  have hce := weighted_log_upper (c^2) (meanSq b c) (sq_nonneg _) hm hc
  have hbl := weighted_log_lower (b^2) (meanSq b c) (sq_nonneg _) hm
  have hcl := weighted_log_lower (c^2) (meanSq b c) (sq_nonneg _) hm
  have hbv := weighted_log_var (b^2) (meanSq b c) (sq_nonneg _) hm
  have hcv := weighted_log_var (c^2) (meanSq b c) (sq_nonneg _) hm
  refine ⟨?_,?_,?_⟩
  · unfold entBit
    have he : b^2+c^2=2*meanSq b c := by unfold meanSq; ring
    linarith
  · unfold entBit
    have he : Real.log 2*meanSq b c=(b^2*Real.log 2+c^2*Real.log 2)/2 := by unfold meanSq; ring
    linarith
  · unfold entBit varBit
    have hbound : (b^2*(b^2/meanSq b c-1)+c^2*(c^2/meanSq b c-1))/2≤(b-c)^2 := by
      apply (mul_le_mul_iff_right₀ hm).1
      field_simp [hm.ne']
      unfold meanSq
      nlinarith [sq_nonneg (b*c),sq_nonneg (b^2-c^2),mul_nonneg (sq_nonneg (b-c)) (sq_nonneg (b-c))]
    linarith
end BM

