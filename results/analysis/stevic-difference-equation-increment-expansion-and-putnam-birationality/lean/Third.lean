import Summation
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

def invA (r : ℝ) (n : ℕ) := 1/(A r*(n:ℝ))
def S (r C : ℝ) (n : ℕ) := B r*logN n+C
def w2 (r C : ℝ) (n : ℕ) := w1 r n+(D r*logN n+E r C)*(invN n)^2

theorem affine_log_big (m c : ℝ) : Big 1 0 (fun n=>m*logN n+c) := by
  exact Big.add (Big.const_mul logN_big m) (Big.weaken (Big.const c) (by decide) (by decide))

theorem second_recip {r C : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 1 (fun n=>x n-A r*(n:ℝ)-S r C n)) :
    Big 2 3 (fun n=> 1/x n-invA r n+S r C n*(invA r n)^2) := by
  let u := fun n=>x n-A r*(n:ℝ)
  have hu : Big 1 0 u := growth_log h hr hr1
  have ha : Big 0 1 (invA r) := inv_line hr1
  have ha2 : Big 0 2 (fun n=>(invA r n)^2) := by simpa [pow_two] using Big.mul ha ha
  have hu2 : Big 2 0 (fun n=>(u n)^2) := by simpa [pow_two] using Big.mul hu hu
  have H := Big.sub (Big.mul (Big.mul hu2 ha2) (reciprocal_big (lower_linear h hr.le)))
    (Big.weaken (Big.mul hx ha2) (by decide : 1≤2) (by decide : 3≤3))
  apply Big.congr H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold u invA
  field_simp [hp,(h.1 n).ne',(A_pos hr1).ne']
  <;> ring

theorem square_increment {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 1 2 (fun n=>(d x n)^2-(A r)^2-2*A r*B r*invN n) := by
  have h1 := first_increment h hr hr1
  have h2 := second_increment h hr hr1 (growth_log h hr hr1)
  have H := Big.add (Big.const_mul h2 (2*A r))
    (Big.weaken (Big.mul h1 h1) (by decide : 0≤1) (by decide : 2≤2))
  apply Big.congr H
  exact Eventually.of_forall (fun n=>by unfold w1; ring)

theorem rational_second {r C : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 1 (fun n=>x n-A r*(n:ℝ)-S r C n)) :
    Big 2 3 (fun n=>(d x n)^2/x n-A r*invN n-(-B r*logN n+2*B r-C)*(invN n)^2) := by
  have h1 := Big.weaken (Big.mul (square_increment h hr hr1) (reciprocal_big (lower_linear h hr.le)))
      (by decide : 1≤2) (by decide : 3≤3)
  have h2 := Big.const_mul (Big.weaken (Big.mul invN_big (first_recip h hr hr1 (growth_log h hr hr1)))
      (by decide : 1≤2) (by decide : 3≤3)) (2*A r*B r)
  have h3 := Big.const_mul (second_recip h hr hr1 hx) ((A r)^2)
  apply Big.congr (Big.add (Big.add h1 h2) h3)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold invA invN S
  field_simp [hp,(h.1 n).ne',(A_pos hr1).ne']
  <;> ring

theorem cube_increment {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 1 (fun n=>(d x n)^3-(A r)^3) := by
  have H := Big.mul (first_increment h hr hr1)
    (Big.add (Big.add (d_power2 h hr hr1) (Big.const_mul (d_bounded h hr hr1) (A r))) (Big.const ((A r)^2)))
  apply Big.congr H
  exact Eventually.of_forall (fun n=>by ring)

theorem rational_cube {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 1 3 (fun n=>(d x n)^3/(x n)^2-A r*(invN n)^2) := by
  have hp := reciprocal_big (lower_linear h hr.le)
  have ha := inv_line hr1
  have h1 := Big.weaken (Big.mul (cube_increment h hr hr1) (Big.mul hp hp))
    (by decide : 0≤1) (by decide : 3≤3)
  have h2 := Big.const_mul (Big.mul (first_recip h hr hr1 (growth_log h hr hr1)) (Big.add hp ha)) ((A r)^3)
  apply Big.congr (Big.add h1 h2)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold invN
  field_simp [hn',(h.1 n).ne',(A_pos hr1).ne']
  <;> ring

theorem inv_diff : Big 0 2 (fun n=>invN (n+1)-invN n) := by
  apply Big.congr (Big.neg (Big.mul invN_big invN_succ_big))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold invN
  push_cast
  field_simp [hp,show (n:ℝ)+1≠0 by positivity]; ring

theorem inv_second : Big 0 3 (fun n=>invN (n+1)-invN n+(invN n)^2) := by
  apply Big.congr (Big.mul (Big.mul invN_big invN_big) invN_succ_big)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold invN
  push_cast
  field_simp [hp,show (n:ℝ)+1≠0 by positivity]; ring

theorem inv_sq_diff : Big 0 3 (fun n=>(invN (n+1))^2-(invN n)^2) := by
  apply Big.congr (Big.mul inv_diff (Big.add invN_succ_big invN_big))
  exact Eventually.of_forall (fun n=>by ring)

theorem log_diff_big : Big 0 1 (fun n=>logN (n+1)-logN n) := by
  apply Big.congr (Big.add (Big.weaken log_first (by decide : 0≤0) (by decide : 1≤2)) invN_big)
  exact Eventually.of_forall (fun n=>by ring)

theorem w2_shift (r C : ℝ) : Big 1 3 (fun n=>w2 r C (n+1)-w2 r C n+B r*(invN n)^2) := by
  have h1 := Big.weaken (Big.const_mul inv_second (B r)) (by decide : 0≤1) (by decide : 3≤3)
  have h2 := Big.const_mul (Big.weaken (Big.mul log_diff_big (Big.mul invN_succ_big invN_succ_big))
    (by decide : 0≤1) (by decide : 3≤3)) (D r)
  have h3 := Big.mul (affine_log_big (D r) (E r C)) inv_sq_diff
  apply Big.congr (Big.add (Big.add h1 h2) h3)
  exact Eventually.of_forall (fun n=>by unfold w2 w1; ring)

theorem D_eq {r : ℝ} (hr1 : r<1) : (1-r)*D r= -C2 r*B r := by
  unfold D B A
  field_simp [show 1-r≠0 by linarith]
  <;> ring

theorem E_eq {r : ℝ} (hr1 : r<1) (C : ℝ) :
    (1-r)*E r C = B r+C2 r*(2*B r-C)+C3 r*A r := by
  unfold E A
  field_simp [show 1-r≠0 by linarith]

theorem third_increment {r C : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 1 (fun n=>x n-A r*(n:ℝ)-S r C n)) :
    Big 2 3 (fun n=>d x n-w2 r C n) := by
  have h1 := Big.const_mul (rational_second h hr hr1 hx) (C2 r)
  have h2 := Big.const_mul (Big.weaken (rational_cube h hr hr1) (by decide : 1≤2) (by decide : 3≤3)) (C3 r)
  have h3 := Big.weaken (increment_expansion h hr hr1) (by decide : 0≤2) (by decide : 3≤3)
  have h4 := Big.weaken (w2_shift r C) (by decide : 1≤2) (by decide : 3≤3)
  apply Big.stable hr.le hr1
  apply Big.congr (Big.sub (Big.add (Big.add h1 h2) h3) h4)
  exact Eventually.of_forall (fun n=>by
    unfold w2 w1
    have hA := A_eq hr1
    have hB := B_eq hr1
    have hD := D_eq hr1
    have hE := E_eq hr1 C
    linear_combination
      hA + hB*invN n + hD*logN n*(invN n)^2 + hE*(invN n)^2)

end Stevic
