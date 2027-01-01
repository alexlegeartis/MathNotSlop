import First
import Tail
import LogStep
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

theorem Big.shift {p q : ℕ} {f : ℕ → ℝ} (h : Big p q f) :
    Big p q (fun n=>f (n+1)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  apply Big.of_bound (2*C)
  filter_upwards [eventual_succ hb,W_pos p q,(W_ratio p q).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with n hn hp hr
  have H := (div_lt_iff₀ hp).mp hr
  linarith [mul_le_mul_of_nonneg_left H.le hC.le]

theorem log_lower {n : ℕ} (hn : 0<n) :
    invN (n+1) ≤ logN (n+1)-logN n := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hp1 : 0<(n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/((n:ℝ)+1) by positivity)
  rw [Real.log_div hp.ne' hp1.ne'] at h
  unfold invN logN
  push_cast
  have he : (n:ℝ)/((n:ℝ)+1)-1= -(1/((n:ℝ)+1)) := by field_simp [hp1.ne']; ring
  rw [he] at h
  linarith

theorem log_diff {n : ℕ} (hn : 0<n) :
    logN (n+1)-logN n=Real.log (1+invN n) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hp1 : 0<(n:ℝ)+1 := by positivity
  unfold invN logN
  push_cast
  rw [←Real.log_div hp1.ne' hp.ne']
  congr 1
  field_simp [hp.ne'] <;> ring

theorem log_second : Big 0 3 (fun n=>logN (n+1)-logN n-invN n+(invN n)^2/2) := by
  apply Big.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [log_diff (by omega : 0<n)]
  simpa [invN,W,div_pow] using log_step (invN n) (by unfold invN; positivity)

theorem log_first : Big 0 2 (fun n=>logN (n+1)-logN n-invN n) := by
  have H := Big.sub (Big.weaken log_second (by decide : 0≤0) (by decide : 2≤3))
    (Big.const_mul (Big.mul invN_big invN_big) (1/2))
  apply Big.congr H
  exact Eventually.of_forall (fun n=>by ring)

theorem growth_log {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 1 0 (fun n=>x n-A r*(n:ℝ)) := by
  let e := fun n=>x n-A r*(n:ℝ)
  obtain ⟨C,hC,hb⟩ := (first_increment h hr hr1).bound
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_succ hb)
  let N' := max N 2
  have hd (n) (hn : N'≤n) : |e (n+1)-e n| ≤ C*(logN (n+1)-logN n) := by
    have H := hN n ((le_max_left N 2).trans hn)
    have he : e (n+1)-e n = d x (n+1)-A r := by
      unfold e d
      simp only [Nat.add_sub_cancel]
      push_cast; ring
    rw [he]
    have H' : |d x (n+1)-A r| ≤ C*invN (n+1) := by simpa [W,invN] using H
    exact H'.trans (mul_le_mul_of_nonneg_left (log_lower (show 0<n by unfold N' at hn; omega)) hC.le)
  have he (m) (hm : N'≤m) : |e m-e N'| ≤ C*(logN m-logN N') := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have heq : e (k+1)-e N'=(e (k+1)-e k)+(e k-e N') := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith [hd k hk])
  let D := C+|e N'|+C*|logN N'|
  apply Big.of_bound D
  filter_upwards [eventually_ge_atTop N',log_nat_top.eventually (eventually_ge_atTop (1:ℝ))] with n hn hl
  change |e n| ≤ D*W 1 0 n
  have H := he n hn
  have heq : e n=e n-e N'+e N' := by ring
  suffices hh : |e n| ≤ C*logN n+|e N'|+C*|logN N'| by
    simp [W]
    change _ ≤ D*logN n
    unfold D
    change 1≤logN n at hl
    nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (e N')),
      mul_le_mul_of_nonneg_left hl (mul_nonneg hC.le (abs_nonneg (logN N')))]
  calc
    |e n| ≤ |e n-e N'|+|e N'| := by nth_rw 1 [heq]; exact abs_add_le _ _
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (neg_le_abs (logN N')) hC.le]

theorem constant_limit {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    ∃ C : ℝ, Tendsto (fun n=>x n-A r*(n:ℝ)-B r*logN n) atTop (𝓝 C) ∧
      Big 1 1 (fun n=>x n-A r*(n:ℝ)-B r*logN n-C) := by
  have h1 := (second_increment h hr hr1 (growth_log h hr hr1)).shift
  have h2 := Big.const_mul (Big.weaken log_first (by decide : 0≤1) (by decide : 2≤2)) (B r)
  have h3 : Big 0 2 (fun n=> invN (n+1)-invN n) := by
    apply Big.congr (Big.neg (Big.mul invN_big invN_succ_big))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    unfold invN
    push_cast
    field_simp [hp,show (n:ℝ)+1≠0 by positivity]; ring
  -- h3 only holds eventually, so ignore n=0 (a finite exception).
  have H := Big.add (Big.sub h1 h2) (Big.const_mul (Big.weaken h3 (by decide : 0≤1) (by decide : 2≤2)) (B r))
  apply tail_by_barrier (by decide : 0<1) _ log_bar
  apply Big.congr H
  exact Eventually.of_forall (fun n=>by
    simp only [w1,d,Nat.add_sub_cancel]
    push_cast; ring)

end Stevic
