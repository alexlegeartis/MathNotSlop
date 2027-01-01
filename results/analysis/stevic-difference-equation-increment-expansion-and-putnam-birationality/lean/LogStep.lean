import Weights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
namespace Stevic
open Set Filter Topology
lemma log_step (t : ℝ) (ht : 0 ≤ t) :
    |Real.log (1+t)-t+t^2/2| ≤ t^3 := by
  let f := fun x : ℝ => Real.log (1+x)-x+x^2/2
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt f (x^2/(1+x)) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have h := hasDerivAt_id' x
    unfold f
    convert ((((h.const_add 1).log hp.ne').sub h).add ((h.pow 2).div_const 2)) using 1 <;> try rfl
    all_goals norm_num <;> try field_simp <;> ring
  have b (x : ℝ) (hx : x ∈ Icc 0 t) : ‖x^2/(1+x)‖ ≤ t^2 := by
    have hp : 0 < 1+x := by linarith [hx.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
    exact (div_le_self (sq_nonneg _) (by linarith [hx.1] : 1 ≤ 1+x)).trans
      (pow_le_pow_left₀ hx.1 hx.2 2)
  have e := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) b (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [f,Real.norm_eq_abs,abs_of_nonneg ht,pow_succ] using e
end Stevic
