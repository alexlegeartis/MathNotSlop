import Increment
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

def invN (n : ℕ) : ℝ := 1/(n:ℝ)
def logN (n : ℕ) : ℝ := Real.log (n:ℝ)
def w1 (r : ℝ) (n : ℕ) := A r + B r*invN n

theorem A_pos {r : ℝ} (hr : r<1) : 0 < A r := by unfold A; positivity
theorem A_eq {r : ℝ} (hr : r<1) : A r = 1+r*A r := by
  unfold A
  field_simp [show 1-r≠0 by linarith]
  <;> ring

theorem B_eq {r : ℝ} (hr : r<1) : (1-r)*B r=C2 r*A r := by
  unfold B A
  field_simp [show 1-r≠0 by linarith]
  <;> ring

theorem invN_big : Big 0 1 invN := by
  apply Big.congr (Big.weight 0 1)
  exact Eventually.of_forall (fun n=>by simp [W,invN])
theorem logN_big : Big 1 0 logN := by
  apply Big.congr (Big.weight 1 0)
  exact Eventually.of_forall (fun n=>by simp [W,logN])

theorem invN_succ_big : Big 0 1 (fun n=>invN (n+1)) := by
  apply reciprocal_big (x:=fun n=>(n+1:ℕ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem inv_line {r : ℝ} (hr : r<1) : Big 0 1 (fun n => 1/(A r*(n:ℝ))) := by
  apply Big.congr (Big.const_mul invN_big (1/A r))
  exact Eventually.of_forall (fun n=> by simp [invN,one_div,mul_comm])

theorem d_power2 {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 0 (fun n => (d x n)^2) := by
  simpa [pow_two] using Big.mul (d_bounded h hr hr1) (d_bounded h hr hr1)

theorem d_power3 {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 0 (fun n => (d x n)^3) := by
  simpa [pow_succ] using Big.mul (d_power2 h hr hr1) (d_bounded h hr hr1)

theorem cubic_big {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 2 (fun n=> C3 r*(d x n)^3/(x n)^2) := by
  have hi := reciprocal_big (lower_linear h hr.le)
  have hi2 : Big 0 2 (fun n=> (1/x n)^2) := by simpa [pow_two] using Big.mul hi hi
  have H := Big.const_mul (Big.mul (d_power3 h hr hr1) hi2) (C3 r)
  apply Big.congr H
  exact Eventually.of_forall (fun n => by ring)

theorem first_increment {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 1 (fun n => d x n - A r) := by
  have hI := increment_expansion h hr hr1
  have hInv := reciprocal_big (lower_linear h hr.le)
  have h2 := Big.const_mul (Big.mul (d_power2 h hr hr1) hInv) (C2 r)
  have h3 := Big.weaken (cubic_big h hr hr1) (by decide : 0≤0) (by decide : 1≤2)
  have hBig := Big.add (Big.add h2 h3) (Big.weaken hI (by decide : 0≤0) (by decide : 1≤3))
  apply Big.stable hr.le hr1
  apply Big.congr hBig
  exact Eventually.of_forall (fun n=> by
    have H := A_eq hr1
    dsimp only
    simp only [div_eq_mul_inv]
    linarith [H])

theorem first_recip {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 0 (fun n => x n-A r*(n:ℝ))) :
    Big 1 2 (fun n=> 1/x n-1/(A r*(n:ℝ))) := by
  have H := Big.neg (Big.mul (Big.mul hx (reciprocal_big (lower_linear h hr.le))) (inv_line hr1))
  apply Big.congr H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp [(h.1 n).ne',(A_pos hr1).ne',hp]
  <;> ring

theorem rational_first {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 0 (fun n=>x n-A r*(n:ℝ))) :
    Big 1 2 (fun n=> (d x n)^2/x n-A r*invN n) := by
  have hd := d_bounded h hr hr1
  have hdA := first_increment h hr hr1
  have hplus := Big.add hd (Big.const (A r))
  have hdiff := Big.mul hdA hplus
  have hpart := Big.weaken (Big.mul hdiff (reciprocal_big (lower_linear h hr.le))) (by decide : 0≤1) (by decide : 2≤2)
  have hpart2 := Big.const_mul (first_recip h hr hr1 hx) ((A r)^2)
  have H := Big.add hpart hpart2
  apply Big.congr H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold invN
  field_simp [(h.1 n).ne',(A_pos hr1).ne',hn']
  <;> ring

theorem compare1 {r : ℝ} (hr1 : r<1) :
    Big 0 2 (fun n=> w1 r (n+1) - 1-r*w1 r n-C2 r*A r*invN n) := by
  have H := Big.const_mul (Big.mul invN_big invN_succ_big) (-(B r))
  apply Big.congr H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hn1' : ((n+1:ℕ):ℝ)≠0 := by positivity
  have hA := A_eq hr1
  have hB := B_eq hr1
  unfold w1 invN
  push_cast at *
  field_simp [hn',show (n:ℝ)+1≠0 by positivity]
  nlinarith [congrArg (fun z : ℝ=>z*(n:ℝ)*((n:ℝ)+1)) hA,
    congrArg (fun z : ℝ=>z*((n:ℝ)+1)) hB]

theorem second_increment {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1)
    (hx : Big 1 0 (fun n=>x n-A r*(n:ℝ))) :
    Big 1 2 (fun n=>d x n-w1 r n) := by
  have h1 := Big.const_mul (rational_first h hr hr1 hx) (C2 r)
  have h2 := Big.weaken (cubic_big h hr hr1) (by decide : 0≤1) (by decide : 2≤2)
  have h3 := Big.weaken (increment_expansion h hr hr1) (by decide : 0≤1) (by decide : 2≤3)
  have h4 := Big.weaken (compare1 hr1) (by decide : 0≤1) (by decide : 2≤2)
  have H := Big.sub (Big.add (Big.add h1 h2) h3) h4
  apply Big.stable hr.le hr1
  apply Big.congr H
  exact Eventually.of_forall (fun n=> by ring)

end Stevic
