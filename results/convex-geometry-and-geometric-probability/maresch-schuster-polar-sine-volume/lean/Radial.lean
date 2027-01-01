import SineGauge
open MeasureTheory
namespace MS
theorem gauge_radial {n : ℕ} (u : U n) (p : E n → ℝ)
    (pos : ∀ x : U n, 0 < p x)
    (hom : ∀ (t : ℝ), 0 ≤ t → ∀ x : U n, p (t • (x : E n)) = t * p x) :
    {y : E n | p y ≤ 1} = radialSet (fun x => 1 / p x) := by
  ext y
  constructor
  · intro hy
    change p y ≤ 1 at hy
    by_cases hz : y = 0
    · exact ⟨u, 0, le_rfl, (one_div_pos.mpr (pos u)).le, by simp [hz]⟩
    have ht := norm_pos_iff.mpr hz
    let x : U n := ⟨‖y‖⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']⟩
    have e : ‖y‖ • (x : E n) = y := smul_inv_smul₀ ht.ne' y
    refine ⟨x, ‖y‖, ht.le, (le_div_iff₀ (pos x)).mpr ?_, e.symm⟩
    rw [← hom _ ht.le x, e]
    exact hy
  · rintro ⟨x,t,ht,hb,rfl⟩
    change p (t • (x : E n)) ≤ 1
    rw [hom t ht x]
    exact (le_div_iff₀ (pos x)).mp hb
end MS
