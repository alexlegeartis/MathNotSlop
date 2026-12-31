import GaussianSmooth
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def affG (r c : ℝ) (x : ℝ) := Gaus (r⁻¹*(x-c))
def affC (ω c : ℝ) (x : ℝ) := Real.cos (ω*(x-c))
theorem affG_smooth (r c : ℝ) : ContDiff ℝ ⊤ (affG r c) := by
  unfold affG Gaus; fun_prop
theorem affC_smooth (ω c : ℝ) : ContDiff ℝ ⊤ (affC ω c) := by
  unfold affC; fun_prop
theorem affine_deriv {v : ℝ → ℝ} (hv : ContDiff ℝ ⊤ v) (m : ℕ) (a c x : ℝ) :
    iteratedDeriv m (fun x => v (a*(x-c))) x = a^m * iteratedDeriv m v (a*(x-c)) := by
  calc
    _ = iteratedDeriv m (fun y => v (a*y)) (x-c) :=
      congrFun (iteratedDeriv_comp_sub_const m (fun y => v (a*y)) c) x
    _ = _ := congrFun (iteratedDeriv_comp_const_mul (hv.of_le (by simp)) a) (x-c)
theorem affine_proper {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    Tendsto (fun x : ℝ => a*(x-c)) (cocompact ℝ) (cocompact ℝ) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-c)).trans (Homeomorph.mulLeft₀ a ha)
  have he : Tendsto e (cocompact ℝ) (cocompact ℝ) := e.map_cocompact.le
  have heq : (fun x : ℝ => a*(x-c)) = e := by funext x; simp [e,sub_eq_add_neg]
  rw [heq]
  exact he
theorem affG_decay {r : ℝ} (hr : 0 < r) (c : ℝ) (m : ℕ) :
    Tendsto (iteratedDeriv m (affG r c)) (cocompact ℝ) (𝓝 0) := by
  have heq : iteratedDeriv m (affG r c) = fun x =>
      r⁻¹^m * iteratedDeriv m Gaus (r⁻¹*(x-c)) := by
    funext x
    exact affine_deriv gaus_smooth m r⁻¹ c x
  rw [heq]
  simpa only [mul_zero,Function.comp_apply] using
    ((gaus_deriv_decay m).comp (affine_proper (inv_ne_zero hr.ne') c)).const_mul (r⁻¹^m)
def GB (m : ℕ) : ℝ := Classical.choose (gaus_deriv_bound m)
theorem GB_nonneg (m : ℕ) : 0 ≤ GB m := (Classical.choose_spec (gaus_deriv_bound m)).1
theorem GB_bound (m : ℕ) (x : ℝ) : |iteratedDeriv m Gaus x| ≤ GB m :=
  (Classical.choose_spec (gaus_deriv_bound m)).2 x
theorem affG_bound {r : ℝ} (hr : 1 ≤ r) (c : ℝ) (m : ℕ) (x : ℝ) :
    |iteratedDeriv m (affG r c) x| ≤ GB m := by
  change |iteratedDeriv m (fun x => Gaus (r⁻¹*(x-c))) x| ≤ _
  rw [affine_deriv gaus_smooth, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ r⁻¹ by positivity)]
  have hrinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hp : r⁻¹^m ≤ 1 := pow_le_one₀ (by positivity) hrinv
  calc
    _ ≤ 1*GB m := mul_le_mul hp (GB_bound _ _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
theorem affC_bound {ω : ℝ} (hω : 0 ≤ ω) (c : ℝ) (m : ℕ) (x : ℝ) :
    |iteratedDeriv m (affC ω c) x| ≤ ω^m := by
  change |iteratedDeriv m (fun x => Real.cos (ω*(x-c))) x| ≤ _
  rw [affine_deriv Real.contDiff_cos,abs_mul,abs_pow,abs_of_nonneg hω]
  exact mul_le_of_le_one_right (pow_nonneg hω _) (Real.abs_iteratedDeriv_cos_le_one _ _)
end
end BCI
