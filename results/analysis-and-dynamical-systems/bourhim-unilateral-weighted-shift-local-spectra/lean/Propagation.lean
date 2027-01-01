import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Metric Real
namespace Bourhim
def DiskBound (f : ℂ → ℂ) (z : ℂ) (s M : ℝ) :=
  ∀ w ∈ closedBall z s, ‖f w‖ ≤ M

theorem disk_chain (f : ℂ → ℂ) (a : ℂ) {R s c δ n : ℝ} {N : ℕ}
    (hN : 0 < N) (ha : ‖a‖ ≤ R) (hs : 0 < s) (hstep : ‖a‖ ≤ N*s)
    (hc : 0 < c) (hn : 0 ≤ n) (hd : δ ≤ c / (2 * 4^N))
    (hsmall : DiskBound f a s (exp (-c*n)))
    (hbig : DiskBound f 0 (R+4*s) (exp (δ*n)))
    (three : ∀ z : ℂ, ‖z‖ ≤ R → ∀ u v : ℝ,
      DiskBound f z s (exp u) → DiskBound f z (4*s) (exp v) →
      DiskBound f z (2*s) (exp ((u+v)/2))) :
    DiskBound f 0 s (exp (-c*n / 4^N)) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  let z : ℕ → ℂ := fun j => (1 - (j:ℝ)/N) • a
  have hz (j : ℕ) (hj : j ≤ N) : ‖z j‖ ≤ R := by
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    have h1 : (j:ℝ)/N ≤ 1 := (div_le_one hNp).mpr hj'
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    exact (mul_le_of_le_one_left (norm_nonneg a)
      (sub_le_self _ (by positivity))).trans ha
  have hdist (j : ℕ) : dist (z (j+1)) (z j) ≤ s := by
    unfold z
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    push_cast
    rw [show 1-((j:ℝ)+1)/N-(1-(j:ℝ)/N) = -(1/(N:ℝ)) by ring,
      norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ)),one_div,
      inv_mul_le_iff₀ hNp]
    exact hstep
  have go : ∀ j : ℕ, j ≤ N → DiskBound f (z j) s (exp (-c*n / 4^j)) := by
    intro j
    induction j with
    | zero => intro _; simpa [z] using hsmall
    | succ j ih =>
      intro hj
      have hj' : j ≤ N := by omega
      have hb : DiskBound f (z j) (4*s) (exp (δ*n)) := by
        intro w hw
        apply hbig
        rw [mem_closedBall]
        have e := dist_triangle w (z j) 0
        rw [dist_zero_right] at e ⊢
        rw [dist_zero_right] at e
        linarith [hz j hj',mem_closedBall.mp hw]
      have hd' : δ ≤ c / (2 * 4^j) := hd.trans
        (div_le_div_of_nonneg_left hc.le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj') (by norm_num)))
      intro w hw
      have hw' : w ∈ closedBall (z j) (2*s) := by
        rw [mem_closedBall]
        exact (dist_triangle w (z (j+1)) (z j)).trans
          (by linarith [mem_closedBall.mp hw,hdist j])
      refine (three _ (hz j hj') _ _ (ih hj') hb w hw').trans (exp_le_exp.mpr ?_)
      have ht := mul_le_mul_of_nonneg_right hd' hn
      rw [pow_succ]
      calc
        _ ≤ (-c*n/4^j + c/(2*4^j)*n)/2 := by linarith
        _ = _ := by field_simp <;> ring
  have ez : z N=0 := by unfold z; rw [div_self hNp.ne',sub_self,zero_smul]
  rw [← ez]
  exact go N le_rfl
end Bourhim
