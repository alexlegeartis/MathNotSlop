import Divergence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.Bounded
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set Polynomial
namespace BCI
noncomputable section
def Gaus (x : ℝ) : ℝ := Real.exp (-x^2)
theorem gaus_smooth : ContDiff ℝ ⊤ Gaus := by unfold Gaus; fun_prop
def herm : ℕ → Polynomial ℝ
  | 0 => 1
  | m+1 => (herm m).derivative - Polynomial.C 2 * Polynomial.X * herm m
theorem gaus_deriv (m : ℕ) :
    iteratedDeriv m Gaus = fun x => (herm m).eval x * Gaus x := by
  induction m with
  | zero => simp [iteratedDeriv_zero,herm]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hG : HasDerivAt Gaus (-2*x*Gaus x) x := by
      have h := (Real.hasDerivAt_exp (-x^2)).comp x ((hasDerivAt_pow 2 x).neg)
      have hh : Real.exp (-x^2) * (-(2:ℕ)* (x^1)) = -2*x*Gaus x := by
        unfold Gaus
        push_cast
        ring
      convert h using 1 <;> try rfl
      simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
      unfold Gaus
      ring
    have HH := ((herm m).hasDerivAt x).mul hG
    change deriv ((fun x => (herm m).eval x) * Gaus) x = _
    rw [HH.deriv,herm]
    simp
    ring
theorem monomial_gaus_decay (m : ℕ) : Tendsto (fun x : ℝ => x^m * Gaus x) (cocompact ℝ) (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    simpa only [← Real.norm_eq_abs] using (tendsto_norm_cocompact_atTop (E := ℝ))
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp ha
  apply squeeze_zero_norm' _ h
  filter_upwards [ha.eventually (eventually_ge_atTop (1:ℝ))] with x hx
  change 1 ≤ |x| at hx
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_pow,Gaus,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [← sq_abs]
  nlinarith only [hx,sq_nonneg (|x|-1)]
theorem polynomial_gaus_decay (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x * Gaus x) (cocompact ℝ) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    have h := hp.add hq
    simpa only [zero_add, Polynomial.eval_add, add_mul] using h
  | monomial n a =>
    have h := (monomial_gaus_decay n).const_mul a
    simpa [Polynomial.eval_monomial,mul_assoc] using h
theorem gaus_deriv_decay (m : ℕ) : Tendsto (iteratedDeriv m Gaus) (cocompact ℝ) (𝓝 0) := by
  rw [gaus_deriv]; exact polynomial_gaus_decay _
theorem bounded_of_decay {v : ℝ → ℝ} (hc : Continuous v) (hd : Tendsto v (cocompact ℝ) (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |v x| ≤ C := by
  have he : ∀ᶠ x in cocompact ℝ, |v x| < 1 := by
    have hh := hd.norm
    simpa [Real.norm_eq_abs] using hh.eventually (gt_mem_nhds (show ‖(0:ℝ)‖<1 by norm_num))
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp he
  obtain ⟨B,hB⟩ := (hK.image hc.abs).bddAbove
  refine ⟨max 1 B,(zero_le_one.trans (le_max_left _ _)),fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · exact (le_of_lt (hsub hx)).trans (le_max_left _ _)
theorem gaus_deriv_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv m Gaus x| ≤ C :=
  bounded_of_decay (gaus_smooth.continuous_iteratedDeriv m (by simp)) (gaus_deriv_decay m)
end
end BCI
