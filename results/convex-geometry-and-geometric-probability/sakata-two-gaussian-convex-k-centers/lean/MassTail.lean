import MassScale
namespace Sakata
open MeasureTheory Set Filter Real
open scoped Topology
lemma unitG : G 1 = fun t : ℝ => exp (-(1/2:ℝ) * t^2) := by
  ext t
  unfold G
  congr 1
  ring
lemma unitMass_pos : 0 < mass 1 := by
  unfold mass
  rw [unitG, integral_gaussian]
  positivity
lemma massInterval_limit : Tendsto (massInterval 1) atTop (𝓝 (mass 1)) := by
  have hi : Integrable (G 1) := by
    rw [unitG]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hu : (⋃ r : ℝ, Icc (-r) r) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨|x|, neg_abs_le x, le_abs_self x⟩
  have ht := tendsto_setIntegral_of_monotone (s := fun r : ℝ => Icc (-r) r)
    (fun _ => measurableSet_Icc)
    (fun _ _ h => Icc_subset_Icc (neg_le_neg h) h) hi.integrableOn
  rw [hu, setIntegral_univ] at ht
  exact ht
lemma mass_ratio {α : Type*} {l : Filter α} (ρ A : α → ℝ)
    (h : ∀ᶠ x in l, 0 < ρ x) (ha : ∀ᶠ x in l, 0 ≤ A x)
    (ht : Tendsto (fun x => A x / ρ x) l atTop) :
    Tendsto (fun x => massInterval (ρ x) (A x) / mass (ρ x)) l (𝓝 1) := by
  have hh := (massInterval_limit.comp ht).div_const (mass 1)
  rw [div_self unitMass_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [h, ha] with x hx hy
  rw [massInterval_scale _ _ hx hy, mass_scale _ hx, mul_div_mul_left _ _ hx.ne']
  <;> rfl
end Sakata
