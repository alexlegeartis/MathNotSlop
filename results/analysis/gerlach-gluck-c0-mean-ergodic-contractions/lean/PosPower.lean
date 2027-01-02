import Base
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

theorem pos_real {x : C0 𝕜} (hx : Pos x) (i : ℕ) :
    ((RCLike.re (x i) : ℝ) : 𝕜) = x i := by
  have H := RCLike.re_add_im (x i)
  simpa [(hx i).2] using H

theorem pos_e (j : ℕ) : Pos (e 𝕜 j) := by
  intro i
  by_cases h : i=j <;> simp [h]

theorem pow_pos {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) {x : C0 𝕜} (hx : Pos x) :
    ∀ n : ℕ, Pos ((T^n) x) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact hp _ ih

theorem pow_bound {T : C0 𝕜 →L[𝕜] C0 𝕜} (hc : ‖T‖ ≤ 1) (x : C0 𝕜) :
    ∀ n : ℕ, ‖(T^n) x‖ ≤ ‖x‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (show ‖T ((T^n) x)‖ ≤ ‖(T^n) x‖ by simpa only [one_mul] using T.le_of_opNorm_le hc ((T^n) x)).trans ih

theorem pow_opBound {T : C0 𝕜 →L[𝕜] C0 𝕜} (hc : ‖T‖ ≤ 1) (n : ℕ) :
    ‖T^n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using pow_bound hc x n

theorem pos_norm {x : C0 𝕜} (hx : Pos x) (i : ℕ) : ‖x i‖ = RCLike.re (x i) := by
  nth_rw 1 [← pos_real hx i]
  rw [RCLike.norm_ofReal,abs_of_nonneg (hx i).1]

end GG
