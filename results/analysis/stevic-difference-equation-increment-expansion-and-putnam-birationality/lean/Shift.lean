import Summation
open Filter Topology
namespace Stevic
noncomputable section
def model5 (a b c d l : ℝ) (n : ℕ) :=
  a*n+b*logN n+c+(d*logN n+l)*invN n

lemma shift_model5 {x : ℕ → ℝ} {a b c d l : ℝ}
    (h : Big 2 2 (fun n => x n - model5 a b c d l n)) (m : ℕ) :
    Big 2 2 (fun n => x (n+m)-model5 a b (c+a*m) d (l+b*m) n) := by
  have iv : Big 0 2 (fun n => invN (n+1)-invN n) := by
    apply Big.congr (Big.neg (Big.mul invN_big invN_succ_big))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold invN
    push_cast
    field_simp
    ring
  have dl : Big 0 1 (fun n => logN (n+1)-logN n) := by
    apply Big.congr (Big.add (Big.weaken log_first (le_refl 0) (by decide : 1 ≤ 2)) invN_big)
    exact Eventually.of_forall fun n => by ring
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have v : Big 1 0 (fun n => d*logN n+(l+b*(m:ℝ))) :=
      Big.add (Big.const_mul logN_big d)
        (Big.weaken (Big.const _) (by decide) (by decide))
    have r : Big 2 2 (fun n => b*(logN (n+1)-logN n-invN n)) :=
      Big.weaken (Big.const_mul log_first b) (by decide) (by decide)
    have s : Big 2 2 (fun n => d*((logN (n+1)-logN n)*invN (n+1))) :=
      Big.weaken (Big.const_mul (Big.mul dl invN_succ_big) d) (by decide) (by decide)
    have t : Big 2 2 (fun n => (d*logN n+(l+b*(m:ℝ)))*(invN (n+1)-invN n)) :=
      Big.weaken (Big.mul v iv) (by decide) (by decide)
    apply Big.congr (Big.add (Big.add (Big.add (Big.shift ih) r) s) t)
    filter_upwards with n
    rw [show n+1+m=n+m.succ by omega]
    unfold model5
    push_cast
    ring
end
end Stevic
