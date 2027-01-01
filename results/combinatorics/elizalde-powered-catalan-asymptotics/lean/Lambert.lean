import Peak
namespace TouchPeak
open Real
noncomputable section
/-- The positive Lambert parameter expressed in terms of the saddle h. -/
def lambert (n:ℕ) := log (h n)-1
lemma lambert_pos {n:ℕ} (hn:0<n) : 0<lambert n := by
  have H:0<(n:ℝ):=by exact_mod_cast hn
  rw [←eqn n] at H
  exact pos_of_mul_pos_right H (pos n).le
lemma lambert_eq (n:ℕ) : lambert n*exp (lambert n)=(n:ℝ)/exp 1 := by
  rw [lambert, exp_sub, exp_log (pos n), ←mul_div_assoc,mul_comm (log (h n)-1),eqn n]
lemma h_lambert {n:ℕ} (hn:0<n) : h n=(n:ℝ)/lambert n := by
  rw [eq_div_iff (lambert_pos hn).ne']
  exact eqn n
lemma log_lambert (n:ℕ) : log (h n)=lambert n+1 := by unfold lambert;ring
theorem unique_lambert {n:ℕ} (hn:0<n) : ∃! w:ℝ, 0<w ∧ w*exp w=(n:ℝ)/exp 1 := by
  refine ⟨lambert n,⟨lambert_pos hn,lambert_eq n⟩,?_⟩
  intro w hw
  have fmono : StrictMonoOn (fun x:ℝ=>x*exp x) (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact (mul_lt_mul_of_pos_right hxy (exp_pos x)).trans_le
      (mul_le_mul_of_nonneg_left (exp_lt_exp.mpr hxy).le hy.le)
  exact fmono.injOn (hw.1) (lambert_pos hn) (hw.2.trans (lambert_eq n).symm)
end
end TouchPeak
