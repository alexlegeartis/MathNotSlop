import HermiteNorm
import ScaleGaussian

namespace ST
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def Bval : ℕ → ℝ
  | 0 => 1/6
  | 1 => -1/30
  | 2 => 1/42
  | 3 => -1/30
  | 4 => 5/66
  | 5 => -691/2730
  | 6 => 7/6
  | 7 => -3617/510
  | _ => 0

def emMain (f : ℕ → ℝ → ℝ) : ℝ :=
  -2 * ∑ j ∈ Finset.range 8, (Bval j / ((2*(j+1)).factorial:ℝ)) * f (2*j+1) 0

/-- External classical half-line Euler--Maclaurin of order 16, DLMF 2.10.1,
with the periodic Bernoulli bound from DLMF 24.8.1. The factor 4 comes
from the Fourier bound and the factor 2 applied to the entire formula.
The f k are actual successive derivatives. -/
def EMOrder16 : Prop :=
  ∀ f : ℕ → ℝ → ℝ,
    (∀ k<16, ∀ x:ℝ, HasDerivAt (f k) (f (k+1) x) x) →
    (∀ k≤16, Continuous (f k)) →
    (∀ k≤16, IntegrableOn (f k) U) →
    (∀ k≤15, Tendsto (f k) atTop (𝓝 0)) →
    Summable (fun n:ℕ => f 0 (N n)) →
    |2*(∑' n:ℕ, f 0 (N n)) + f 0 0 - 2*(∫ x in U, f 0 x) - emMain f| ≤
      (4*zeta 16/(2*Real.pi)^16) * (∫ x in U, |f 16 x|)

theorem zterm_two (n : ℕ) : zterm 2 n=1/(N n)^2 := by
  unfold zterm
  rw [Real.rpow_neg (N_pos n).le]
  norm_num [Real.rpow_natCast,one_div]

theorem zterm_16_le_two (n : ℕ) : zterm 16 n≤zterm 2 n :=
  Real.rpow_le_rpow_of_exponent_le (N_one_le n) (by norm_num)

theorem zterm_tail_le (n : ℕ) : zterm 2 (n+1)≤1/N n-1/N (n+1) := by
  rw [zterm_two]
  have h : N (n+1)=N n+1 := by unfold N; push_cast; ring
  rw [h]
  have hpos : 0<N n+1 := by positivity [N_pos n]
  have he : 1/N n-1/(N n+1)=1/(N n*(N n+1)) := by
    field_simp [(N_pos n).ne',hpos.ne']
    <;> ring
  rw [he]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (N_pos n) hpos)
  nlinarith [N_pos n]

theorem tail_partial (m : ℕ) : (∑ n ∈ Finset.range m, zterm 2 (n+1)) ≤ 1 - 1/N m := by
  induction m with
  | zero => norm_num [N]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [zterm_tail_le m]

theorem zeta_two_le : zeta 2≤2 := by
  have hs : Summable (zterm 2) := zterm_summable (by norm_num)
  have he := hs.sum_add_tsum_nat_add 1
  have h0 : zterm 2 0=1 := by norm_num [zterm_two,N]
  rw [Finset.sum_range_one,h0] at he
  have ht := (summable_nat_add_iff 1).2 hs
  have hb : (∑' n : ℕ, zterm 2 (n+1))≤1 := by
    apply le_of_tendsto ht.hasSum.tendsto_sum_nat
    exact Eventually.of_forall (fun n => (tail_partial n).trans (sub_le_self _ (by positivity [N_pos n])))
  unfold zeta
  linarith

theorem zeta16_le : zeta 16≤2 := by
  have hs := Summable.tsum_le_tsum zterm_16_le_two
    (zterm_summable (show (1:ℝ)<16 by norm_num)) (zterm_summable (show (1:ℝ)<2 by norm_num))
  exact hs.trans zeta_two_le

theorem emMain_bound {b : ℝ} (hb : 0<b) : emMain (fd b)≤ -1/30 := by
  obtain ⟨h0,h1,h3,h5,h7,h9,h11,h13,h15⟩ := hd_boundary
  have h3' : fd b 3 0= -12 := by unfold fd; simp [h3,hb.ne']
  have h1' : fd b 1 0=0 := by unfold fd; simp [h1]
  have h5' : 0≤fd b 5 0 := by unfold fd; rw [mul_zero,h5]; positivity
  have h7' : fd b 7 0≤0 := by unfold fd; rw [mul_zero,h7]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  have h9' : 0≤fd b 9 0 := by unfold fd; rw [mul_zero,h9]; positivity
  have h11' : fd b 11 0≤0 := by unfold fd; rw [mul_zero,h11]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  have h13' : 0≤fd b 13 0 := by unfold fd; rw [mul_zero,h13]; positivity
  have h15' : fd b 15 0≤0 := by unfold fd; rw [mul_zero,h15]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  norm_num [emMain,Bval,Finset.sum_range_succ,Nat.factorial,h1',h3']
  linarith

theorem rem_coeff_bound (hn : HermiteNorm) :
    (4*zeta 16/(2*Real.pi)^16)*(∫ x in U, |hd 16 x|)≤2 := by
  have hnorm := hd16_L1_bound hn
  have hp : (31/5:ℝ) ≤2*Real.pi := by linarith [Real.pi_gt_d2]
  have hpow : (31/5:ℝ)^16≤(2*Real.pi)^16 := pow_le_pow_left₀ (by norm_num) hp 16
  have hr : 4*zeta 16/(2*Real.pi)^16 ≤ 8/(31/5:ℝ)^16 := by
    calc
      _ ≤ 8/(2*Real.pi)^16 := div_le_div_of_nonneg_right (by linarith [zeta16_le]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
  have hnon : 0≤∫ x in U, |hd 16 x| := integral_nonneg (fun _=>abs_nonneg _)
  have hb := mul_le_mul hr hnorm hnon (by positivity : 0≤8/(31/5:ℝ)^16)
  exact hb.trans (by norm_num)

theorem A2_small (em : EMOrder16) (hn : HermiteNorm) {t : ℝ} (ht : 0<t) (ht2 : t≤1/2) : A2 t<0 := by
  let b := Real.sqrt t
  have hb : 0<b := Real.sqrt_pos.2 ht
  have hbt : b^2=t := Real.sq_sqrt ht.le
  have h0 : fd b 0 0=0 := by unfold fd; simp [hd_boundary.1]
  have h := em (fd b) (fun k _ x=>fd_hasDeriv hb k x)
    (fun k _=>continuous_iff_continuousAt.2 (fun x=>(fd_hasDeriv hb k x).continuousAt))
    (fun k _=>fd_integrable hb k) (fun k _=>fd_decay hb k) (fd_summable hb)
  rw [← fd_A2 hb,hbt,h0,fd_integral_zero hb,add_zero,mul_zero,sub_zero,fd_abs_integral hb] at h
  have hb12 : b^12=t^6 := by rw [show (12:ℕ)=2*6 by norm_num,pow_mul,hbt]
  rw [hb12] at h
  have hh := mul_le_mul_of_nonneg_right (rem_coeff_bound hn) (pow_nonneg ht.le 6)
  have hh' : (4*zeta 16/(2*Real.pi)^16)*(t^6*(∫ x in U, |hd 16 x|))≤2*t^6 := by
    rw [show (4*zeta 16/(2*Real.pi)^16)*(t^6*(∫ x in U, |hd 16 x|))=
        ((4*zeta 16/(2*Real.pi)^16)*(∫ x in U, |hd 16 x|))*t^6 by ring]
    exact hh
  have hp : t^6≤(1/2:ℝ)^6 := pow_le_pow_left₀ ht.le ht2 6
  have hh'' := (le_abs_self (A2 t-emMain (fd b))).trans (h.trans hh')
  have hm := emMain_bound hb
  norm_num at hp
  linarith

end
end ST

