import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Real Filter Topology
namespace AreaScale
lemma invert {p s C : ℝ} (hp : 1<p) (hs : 1<s) (hc : 1≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℝ in atTop, ∃ m : ℕ, Odd m ∧ 0<m ∧
      exp (C*m*s^m) ≤ N ∧ c*(log N/log (log N))^(log p/log s) ≤ p^m := by
  classical
  have ls := log_pos hs
  have lp := log_pos hp
  have ps : 0<s := by linarith
  have pp : 0<p := by linarith
  have pc : 0<C := by linarith
  let a := log p/log s
  let B := 3*C*s^2/log s
  have pb : 0<B := by unfold B; positivity
  have pa : 0<a := div_pos lp ls
  refine ⟨(B^a)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (exp (C*s))] with N hN
  have np := (exp_pos _).trans_le hN
  have base : C*s ≤ log N := (le_log_iff_exp_le np).mpr hN
  have e : ∃ k : ℕ, log N < C*((2*k+1:ℕ):ℝ)*s^(2*k+1) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (log N)
    refine ⟨k,hk.trans_le ?_⟩
    have h1 : (k:ℝ) ≤ ((2*k+1:ℕ):ℝ) := by push_cast; linarith
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hc).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs.le)))
  let j := Nat.find e
  have hj : 0<j := by
    by_contra! h
    have bad : log N < C*((2*j+1:ℕ):ℝ)*s^(2*j+1) := Nat.find_spec e
    rw [show j=0 by omega] at bad
    simp at bad
    exact (not_lt_of_ge base) bad
  let m := 2*(j-1)+1
  have hm : 0<m := by unfold m; omega
  have hmr : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have lo : C*m*s^m ≤ log N := le_of_not_gt (Nat.find_min e (show j-1<j by omega))
  have up : log N < C*((m+2:ℕ):ℝ)*s^(m+2) := by
    rw [show m+2=2*j+1 by unfold m; omega]
    exact Nat.find_spec e
  refine ⟨m,⟨j-1,rfl⟩,hm,(le_log_iff_exp_le np).mp lo,?_⟩
  have ls0 : s^m ≤ log N := (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc hmr)).trans lo
  have hlog := Real.log_le_log (pow_pos ps m) ls0
  rw [Real.log_pow] at hlog
  have pm : 0 < (m:ℝ) := by positivity
  have ll : 0 < log (log N) := (mul_pos pm ls).trans_le hlog
  have aux : log N / log (log N) ≤ B*s^m := by
    apply (div_le_iff₀ ll).mpr
    apply up.le.trans
    push_cast
    rw [pow_add]
    calc
      _ ≤ C*(3*m)*(s^m*s^2) := by gcongr; linarith
      _ = B*s^m*(m*log s) := by unfold B; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have ev : (s^m)^a = p^m := by
    rw [Real.rpow_def_of_pos (pow_pos ps m),log_pow]
    have eq : (m:ℝ)*log s*a = m*log p := by unfold a; field_simp
    rw [eq,← log_pow,Real.exp_log (pow_pos pp m)]
  apply (inv_mul_le_iff₀ (Real.rpow_pos_of_pos pb a)).mpr
  have hh := Real.rpow_le_rpow (div_nonneg ((pow_pos ps m).le.trans ls0) ll.le) aux pa.le
  rw [Real.mul_rpow pb.le (pow_pos ps m).le,ev] at hh
  exact hh
end AreaScale
