import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open Set Real
theorem strict_scaled_arsinh {a t : ℝ} (ha : 0 < a) (h1 : a < 1) (ht : 0 < t) :
    a * arsinh (t/a) < arsinh t := by
  let f := fun x : ℝ => arsinh x - a * arsinh (x/a)
  have df : ∀ x, HasDerivAt f ((√(1+x^2))⁻¹ - (√(1+(x/a)^2))⁻¹) x := by
    intro x
    have H := (hasDerivAt_arsinh x).sub
      ((((hasDerivAt_id' x).div_const a).arsinh).const_mul a)
    have hh : a * (√(1+(x/a)^2))⁻¹ • (1/a) = (√(1+(x/a)^2))⁻¹ := by
      rw [smul_eq_mul]
      calc
        _ = (a*(1/a))*(√(1+(x/a)^2))⁻¹ := by ring
        _ = _ := by rw [mul_one_div_cancel ha.ne',one_mul]
    rw [hh] at H
    exact H
  have D : Differentiable ℝ f := fun x => (df x).differentiableAt
  have M : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) D.continuous.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have h : 0 < x := hx
    have l : x < x/a := (lt_div_iff₀ ha).mpr (by nlinarith)
    rw [(df x).deriv]
    apply sub_pos.mpr
    simp only [← one_div]
    exact (one_div_lt_one_div_of_lt (by positivity : 0 < √(1+x^2))
      (Real.sqrt_lt_sqrt (by positivity) (show 1+x^2 < 1+(x/a)^2 by nlinarith)))
  have r := M (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show t ∈ Ici 0 from mem_Ici.mpr ht.le) ht
  simpa [f,sub_pos] using r
