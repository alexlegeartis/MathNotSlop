import Base
import Weights
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

theorem eventual_pred {P : ℕ → Prop} (h : ∀ᶠ n in atTop,P n) :
    ∀ᶠ n in atTop,P (n-1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  exact hN _ (by omega)

theorem eventual_succ {P : ℕ → Prop} (h : ∀ᶠ n in atTop,P n) :
    ∀ᶠ n in atTop,P (n+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN _ (by omega)

theorem d_ge_one {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0≤r) :
    ∀ᶠ n in atTop, 1 ≤ d x n := by
  obtain ⟨N,hN⟩ := eventually_inc h hr
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have he := hN (n-1) (by omega)
  rw [show n-1+1=n by omega] at he
  exact he

theorem u_ge_one {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0≤r) :
    ∀ᶠ n in atTop, 1 ≤ u x n := by
  obtain ⟨N,hN⟩ := eventually_inc h hr
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (u_ge_one_iff h n).2
  linarith [hN n hn]

theorem u_big {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 1 (fun n => u x n-1) := by
  have hinv := reciprocal_big (x:=fun n=>x (n+1)) (by
    filter_upwards [eventual_succ (lower_linear h hr.le)] with n hn
    push_cast at hn
    linarith)
  obtain ⟨C,hC,hb⟩ := Big.bound hinv
  apply stable_weight (C:=C) hr.le hr1 (W_pos 0 1) (W_ratio 0 1)
  have hu := u_ge_one h hr.le
  filter_upwards [hu,eventual_succ hu,hb] with n hn hs hb'
  rw [abs_of_nonneg (sub_nonneg.mpr hs),abs_of_nonneg (sub_nonneg.mpr hn),u_step h n]
  have hi := le_abs_self (1/x (n+1))
  have hrw := bernoulli hr.le hr1.le hn
  linarith

theorem d_bounded {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 0 (d x) := by
  let a := (r+1)/2
  have ha : 0≤a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith
  have hu0 := (u_big h hr hr1).tendsto_zero (by decide)
  have hup : Tendsto (u x) atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hu0.add_const 1
  have hb : ∀ᶠ n in atTop, r*u x n ≤ a := by
    have H := hup.const_mul r
    rw [mul_one] at H
    exact (H.eventually (gt_mem_nhds (show r < a by dsimp [a]; linarith))).mono fun _ hh => hh.le
  apply stable_weight (C:=1) ha ha1 (W_pos 0 0) (W_ratio 0 0)
  filter_upwards [eventual_pred (u_ge_one h hr.le),eventual_pred hb,d_ge_one h hr.le,
    eventual_succ (d_ge_one h hr.le),eventually_ge_atTop (1:ℕ)] with n hu hb' hd hds hn
  have hi := d_upper h hr.le hr1.le hu
  rw [show n-1+2=n+1 by omega,show n-1+1=n by omega] at hi
  rw [abs_of_nonneg (zero_le_one.trans hds),abs_of_nonneg (zero_le_one.trans hd)]
  simp [W]
  nlinarith [mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hd)]

end Stevic
