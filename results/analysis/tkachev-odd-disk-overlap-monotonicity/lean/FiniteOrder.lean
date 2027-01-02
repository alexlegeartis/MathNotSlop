import FiniteData
import Source
import BasicTrig
import FirstPair
open Real Set
namespace Tk
noncomputable section
def oddIdx (k : ℕ) := 2*k+3
lemma root_bounds (J : JacobiInput) (T : TkachevInput) {k : ℕ}
    (hk : 1≤k) (hk' : k≤9) :
    L k<(rho (oddIdx k))^2 ∧ (rho (oddIdx k))^2<U k := by
  have H : FirstRoot k 1 ((rho (oddIdx k))^2) := by
    simpa only [oddIdx,show 2*(k+1)+1=2*k+3 by omega] using root_data J T hk (by decide : 1≤1)
  constructor
  · by_contra hn
    have e := L_positive hk hk' H.1.le (le_of_not_gt hn)
    linarith [H.2.2.1]
  · by_contra hn
    have h := le_of_not_gt hn
    rcases h.eq_or_lt with h|h
    · have E := U_negative hk hk'
      rw [h,H.2.2.1] at E
      linarith
    · exact (not_lt_of_ge (first_pos H ⟨U_pos hk hk',h⟩).le) (U_negative hk hk')
def loT (n : ℕ) : ℝ := (3141592/1000000:ℝ)/(n:ℝ)
def hiT (n : ℕ) : ℝ := (3141593/1000000:ℝ)/(n:ℝ)
def loS (n : ℕ) : ℝ := loT n-(hiT n)^3/6
def hiS (n : ℕ) : ℝ := hiT n-(loT n)^3/6+(hiT n)^5/120
lemma sin_enclose {n : ℕ} (hn : 2≤n) :
    loS n≤sin (angle n) ∧ sin (angle n)≤hiS n := by
  have hn' : 0<(n:ℝ) := by positivity
  have h0 : 0≤loT n := by unfold loT; positivity
  have p1 : (3141592/1000000:ℝ)≤π := by
    have H := pi_gt_d6.le
    norm_num at H ⊢
    exact H
  have p2 : π≤(3141593/1000000:ℝ) := by
    have H := pi_lt_d6.le
    norm_num at H ⊢
    exact H
  have h1 : loT n≤angle n := div_le_div_of_nonneg_right p1 hn'.le
  have h2 : angle n≤hiT n := div_le_div_of_nonneg_right p2 hn'.le
  have h3 := pow_le_pow_left₀ (angle_pos hn).le h2 3
  have h4 := pow_le_pow_left₀ h0 h1 3
  have h5 := pow_le_pow_left₀ (angle_pos hn).le h2 5
  constructor
  · unfold loS; linarith [sin_ge_sub_cube (angle_pos hn).le]
  · unfold hiS; linarith [TkScalar.sin_upper (angle_pos hn).le]
lemma loS_pos {k : ℕ} (hk : 1≤k) (hk' : k≤9) : 0<loS (oddIdx k) := by
  interval_cases k <;> norm_num [loS,loT,hiT,oddIdx]
lemma beta_bounds (J : JacobiInput) (T : TkachevInput) {k : ℕ} (hk : 1≤k) (hk' : k≤9) :
    L k/(hiS (oddIdx k))^2 < (beta (oddIdx k))^2 ∧
    (beta (oddIdx k))^2 < U k/(loS (oddIdx k))^2 := by
  let n:=oddIdx k
  have hn : 2≤n := by unfold n oddIdx; omega
  obtain ⟨hL,hU⟩ := root_bounds J T hk hk'
  obtain ⟨hlo,hhi⟩ := sin_enclose hn
  have lo : 0<loS n := loS_pos hk hk'
  have hi : 0<hiS n := (sin_angle_pos hn).trans_le hhi
  have E := beta_sq n hn
  have E1 := pow_le_pow_left₀ lo.le hlo 2
  have E2 := pow_le_pow_left₀ (sin_angle_pos hn).le hhi 2
  change (loS n)^2≤aN n at E1
  change aN n≤(hiS n)^2 at E2
  constructor
  · apply (div_lt_iff₀ (sq_pos_of_pos hi)).mpr
    exact hL.trans_le (by rw [←E,mul_comm (aN n)]; exact mul_le_mul_of_nonneg_left E2 (sq_nonneg _))
  · apply (lt_div_iff₀ (sq_pos_of_pos lo)).mpr
    exact (show (beta n)^2*(loS n)^2≤(rho n)^2 by
      rw [←E,mul_comm (aN n)]; exact mul_le_mul_of_nonneg_left E1 (sq_nonneg _)).trans_lt hU
lemma finite_gaps {k : ℕ} (hk : 1≤k) (hk' : k≤8) :
    U k/(loS (oddIdx k))^2 < L (k+1)/(hiS (oddIdx (k+1)))^2 := by
  interval_cases k <;> norm_num [U,L,loS,hiS,loT,hiT,oddIdx]
theorem finite_odd (J : JacobiInput) (T : TkachevInput) {k : ℕ} (hk : 1≤k) (hk' : k≤8) :
    beta (oddIdx k)<beta (oddIdx (k+1)) := by
  have H := (beta_bounds J T hk (by omega)).2.trans
    ((finite_gaps hk hk').trans (beta_bounds J T (show 1≤k+1 by omega) (by omega)).1)
  exact lt_of_pow_lt_pow_left₀ 2 (beta_pos T (n:=oddIdx (k+1)) (by unfold oddIdx; omega)).le H
theorem first_odd (J : JacobiInput) (T : TkachevInput) : beta 3<beta 5 := by
  have H := (root_bounds J T (show 1≤1 by decide) (by decide)).1
  change (499999999/10^9:ℝ)<(rho 5)^2 at H
  unfold beta angle
  rw [T.radius_three]
  exact TkScalar.first_pair (T.radius_pos 5 (by decide)).le H.le
end
end Tk
