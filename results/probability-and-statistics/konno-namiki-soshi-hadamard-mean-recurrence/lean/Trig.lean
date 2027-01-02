import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real Finset
namespace ScalarWalk
lemma cosineGF (w z : ℝ) (hz : 0 ≤ z) (hl : z < 1) :
    HasSum (fun j : ℕ => cos (j*w)*z^j)
      ((1-z*cos w)/(1-2*z*cos w+z^2)) := by
  let f := fun j : ℕ => cos (j*w)*z^j
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hz hl) ?_
    intro i
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz i)]
    exact mul_le_of_le_one_left (pow_nonneg hz _) (abs_cos_le_one _)
  have h1 : Summable (fun j : ℕ => f (j+1)) := (summable_nat_add_iff 1).mpr hf
  have recu (j : ℕ) : f (j+2) = (2*z*cos w)*f (j+1) - z^2*f j := by
    have e : cos (((j:ℝ)+2)*w) = 2*cos w*cos (((j:ℝ)+1)*w)-cos (j*w) := by
      rw [show ((j:ℝ)+2)*w = (j+1)*w+w by ring,cos_add]
      have h := Real.cos_sub (((j:ℝ)+1)*w) w
      rw [show ((j:ℝ)+1)*w-w = j*w by ring] at h
      linarith
    simp only [f,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,e,pow_add,pow_one]
    ring
  have he := hf.tsum_eq_zero_add
  have hh := h1.tsum_eq_zero_add
  have e2 : (∑' j : ℕ, f (j+2)) =
      (2*z*cos w)*(∑' j : ℕ,f (j+1))-z^2*(∑' j,f j) := by
    simp_rw [recu]
    rw [((h1.mul_left _).tsum_sub (hf.mul_left _)),tsum_mul_left,tsum_mul_left]
  have h0 : f 0=1 := by simp [f]
  have h01 : f 1=cos w*z := by simp [f]
  have hd : 0 < 1-2*z*cos w+z^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one w) hz,sq_pos_of_pos (sub_pos.mpr hl)]
  change (∑' j : ℕ,f (j+1)) = f 1 + ∑' j : ℕ,f (j+2) at hh
  rw [h0] at he
  rw [h01,e2] at hh
  suffices (∑' j, f j) = (1-z*cos w)/(1-2*z*cos w+z^2) from by rw [← this]; exact hf.hasSum
  rw [eq_div_iff hd.ne']
  linear_combination (1-2*z*cos w)*he + hh
lemma sineGF (A θ z : ℝ) (hz : 0 ≤ z) (hl : z < 1) :
    HasSum (fun j : ℕ => (1-A*sin (j*θ)^2)*z^j)
      ((1-A/2)*(1-z)⁻¹ + (A/2)*((1-z*cos (2*θ))/(1-2*z*cos (2*θ)+z^2))) := by
  have h := ((hasSum_geometric_of_lt_one hz hl).mul_left (1-A/2)).add
    ((cosineGF (2*θ) z hz hl).mul_left (A/2))
  have he : (fun j : ℕ => (1-A*sin (j*θ)^2)*z^j) = (fun j : ℕ => (1-A/2)*z^j + (A/2)*(cos (j*(2*θ))*z^j)) := by
    funext j
    rw [show (j:ℝ)*(2*θ) = 2*(j*θ) by ring,cos_two_mul_eq_one_sub]
    ring
  rw [he]
  exact h
lemma finite_cos (θ : ℝ) (n : ℕ) :
    2*sin θ*(∑ j ∈ range n, cos (2*(j:ℝ)*θ)) = sin ((2*(n:ℝ)-1)*θ)+sin θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    rw [show (2*((n:ℝ)+1)-1)*θ=2*n*θ+θ by ring,
        show (2*(n:ℝ)-1)*θ=2*n*θ-θ by ring,sin_add,sin_sub]
    ring
end ScalarWalk
