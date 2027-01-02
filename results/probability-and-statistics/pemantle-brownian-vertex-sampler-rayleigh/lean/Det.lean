import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Real
namespace FieldWitness
lemma tiny {r : ℝ} (hr : 0<r) (hs : r ≤ 1/2^160) :
    r^(9/4:ℝ) ≤ r^2/2^40 := by
  have hq : r^(1/4:ℝ) ≤ 1/2^40 := by
    apply le_of_not_gt
    intro H
    have hn := pow_lt_pow_left₀ H (by norm_num) (by decide : (4:ℕ)≠0)
    rw [← Real.rpow_mul_natCast hr.le,show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at hn
    norm_num at hs hn
    linarith
  rw [show (9/4:ℝ)=(↑(2:ℕ):ℝ)+1/4 by norm_num,Real.rpow_add hr,Real.rpow_natCast]
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hq (sq_nonneg r)
set_option maxHeartbeats 1200000 in
lemma det_bound {p12 p13 p14 F p24 q u a r : ℝ}
    (h12 : 0≤p12) (h12' : p12≤1) (h13 : 0≤p13) (h14 : 0≤p14)
    (hf : 0≤F) (h24 : 0≤p24) (hq : 0≤q)
    (hr : 0<r) (hs : r ≤ 1/2^160)
    (row : F+p24=u-q) (col : F+p13=a-q)
    (tot : F+p24+p13+p14=r-2*q)
    (ht : q≤20*r^(9/4:ℝ))
    (hb : r/60000-50*r^(9/4:ℝ) ≤ F-u*a/r) :
    √(p12*q)+√(p13*p24)<√(p14*F) := by
  have h := tiny hr hs
  have hr1 : r ≤ 1 := hs.trans (by norm_num)
  have hq' : p12*q ≤ (r/200000)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h12' hq,ht,h,sq_nonneg r]
  have m : √(p12*q) ≤ r/200000 := sqrt_le_iff.mpr ⟨by positivity,hq'⟩
  have n : √(p13*p24) ≤ r := sqrt_le_iff.mpr ⟨hr.le,by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h24 hr.le⟩
  have lo : r/65000 ≤ F-u*a/r := by
    nlinarith only [hb,h,mul_le_mul_of_nonneg_left hr1 hr.le,hr]
  have dl : r^2/65000 ≤ r*F-u*a := by
    have g := mul_le_mul_of_nonneg_right lo hr.le
    rw [sub_mul,div_mul_cancel₀ _ hr.ne'] at g
    linarith
  have eq : p14*F-p13*p24 = r*F-u*a + q*(p13+p24+q) := by
    rw [show u=F+p24+q by linarith,show a=F+p13+q by linarith,
      show r=F+p24+p13+p14+2*q by linarith]
    ring
  apply (lt_sqrt (by positivity)).mpr
  have cross := mul_le_mul m n (sqrt_nonneg _) (by positivity)
  linarith only [eq,dl,mul_nonneg hq (add_nonneg (add_nonneg h13 h24) hq),
    cross,sq_sqrt (mul_nonneg h12 hq),sq_sqrt (mul_nonneg h13 h24),hq',sq_pos_of_pos hr]
end FieldWitness
