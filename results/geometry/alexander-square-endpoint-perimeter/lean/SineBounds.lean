import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set
namespace Alexander

theorem derivative_compare {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : f 0 ≤ g 0) (hcomp : ∀ t ≥ 0, f' t ≤ g' t)
    {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x := by
  let d := fun t => g t - f t
  have hd (t : ℝ) : HasDerivAt d (g' t-f' t) t := (hg t).sub (hf t)
  have hc : Continuous d := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hm : MonotoneOn d (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(hd t).deriv]
        exact sub_nonneg.2 (hcomp t (interior_subset ht)))
  have he := hm (show (0:ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show x ∈ Ici 0 from hx) hx
  dsimp [d] at he
  linarith

theorem sinLower3 {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ Real.sin x :=
  Real.sin_ge_sub_cube hx

theorem cosUpper4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => 1 - z^2/2 + z^4/24) (-(t - t^3/6)) t := by
    convert! (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2)).add (((hasDerivAt_id t).pow 4).div_const 24)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare Real.hasDerivAt_cos P
    (by norm_num) (fun t ht => neg_le_neg (sinLower3 ht)) hx

theorem sinUpper5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x^3/6 + x^5/120 := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => z - z^3/6 + z^5/120) (1 - t^2/2 + t^4/24) t := by
    convert! (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare Real.hasDerivAt_sin P
    (by norm_num) (fun t ht => cosUpper4 ht) hx

theorem cosLower6 {x : ℝ} (hx : 0 ≤ x) : 1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => 1 - z^2/2 + z^4/24 - z^6/720) (-(t - t^3/6 + t^5/120)) t := by
    convert! ((((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2)).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare P Real.hasDerivAt_cos
    (by norm_num) (fun t ht => neg_le_neg (sinUpper5 ht)) hx

theorem sinLower7 {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 + x^5/120 - x^7/5040 ≤ Real.sin x := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => z - z^3/6 + z^5/120 - z^7/5040) (1 - t^2/2 + t^4/24 - t^6/720) t := by
    convert! ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare P Real.hasDerivAt_sin
    (by norm_num) (fun t ht => cosLower6 ht) hx

theorem cosUpper8 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => 1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320) (-(t - t^3/6 + t^5/120 - t^7/5040)) t := by
    convert! (((((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2)).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720)).add (((hasDerivAt_id t).pow 8).div_const 40320)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare Real.hasDerivAt_cos P
    (by norm_num) (fun t ht => neg_le_neg (sinLower7 ht)) hx

theorem sinUpper9 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880) (1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320) t := by
    convert! (((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040)).add (((hasDerivAt_id t).pow 9).div_const 362880)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare Real.hasDerivAt_sin P
    (by norm_num) (fun t ht => cosUpper8 ht) hx

theorem cosLower10 {x : ℝ} (hx : 0 ≤ x) : 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 ≤ Real.cos x := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => 1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320 - z^10/3628800) (-(t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880)) t := by
    convert! ((((((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2)).add (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720)).add (((hasDerivAt_id t).pow 8).div_const 40320)).sub (((hasDerivAt_id t).pow 10).div_const 3628800)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare P Real.hasDerivAt_cos
    (by norm_num) (fun t ht => neg_le_neg (sinUpper9 ht)) hx

theorem sinLower11 {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 ≤ Real.sin x := by
  have P (t : ℝ) : HasDerivAt (fun z : ℝ => z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880 - z^11/39916800) (1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800) t := by
    convert! ((((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 5).div_const 120)).sub (((hasDerivAt_id t).pow 7).div_const 5040)).add (((hasDerivAt_id t).pow 9).div_const 362880)).sub (((hasDerivAt_id t).pow 11).div_const 39916800)) using 1 <;> first | rfl | (funext z; simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]) | (norm_num; ring)
  exact derivative_compare P Real.hasDerivAt_sin
    (by norm_num) (fun t ht => cosLower10 ht) hx

end Alexander

