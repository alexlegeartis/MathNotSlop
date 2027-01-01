import Base

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
variable {μ : Measure (V n)} [IsFiniteMeasure μ]
lemma coord_int (hu : UnitMeasure μ) (i j : Fin n) : Integrable (fun u => u i * u j) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [hu] with u hu'
  simp only [Real.norm_eq_abs, abs_mul]
  have hi := radius_coord u i; have hj := radius_coord u j
  rw [hu'] at hi hj
  exact mul_le_one₀ hi (abs_nonneg _) hj

lemma iso_mass (hu : UnitMeasure μ) (hi : Isotropic μ) : μ.real Set.univ = n := by
  calc
    _ = ∫ _u : V n, (1 : ℝ) ∂μ := by simp
    _ = ∫ u, ∑ i : Fin n, u i * u i ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with u h
      simp_rw [← pow_two, ← radius_sq, h, one_pow]
    _ = ∑ i : Fin n, ∫ u, u i * u i ∂μ := by
      rw [integral_finsetSum _ (fun i _ => coord_int hu i i)]
    _ = n := by
      change ∀ i j : Fin n, (∫ u, u i * u j ∂μ) = if i=j then 1 else 0 at hi
      simp [hi]

lemma iso_Q2 (hu : UnitMeasure μ) (hi : Isotropic μ) (x : V n) : Q μ 2 x = radius x ^ 2 := by
  unfold Q
  simp only [Real.rpow_two]
  simp_rw [sq_abs, pow_two, dotProduct, Finset.sum_mul, Finset.mul_sum]
  have hrew : ∀ u : V n, (∑ i : Fin n, ∑ j : Fin n, (x i * u i) * (x j * u j)) =
      ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (u i * u j) := by
    intro u; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [show (fun u : V n => ∑ i : Fin n, ∑ j : Fin n, (x i * u i) * (x j * u j)) =
      (fun u : V n => ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (u i * u j)) from funext hrew]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (coord_int hu i j).const_mul _))]
  change ∀ i j : Fin n, (∫ u, u i * u j ∂μ) = if i=j then 1 else 0 at hi
  simp_rw [integral_finsetSum _ (fun j _ => (coord_int hu _ j).const_mul _), integral_const_mul, hi]
  rw [← pow_two (radius x), radius_sq]
  simp [mul_ite, pow_two]

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def sgn (σ : Perm n) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
lemma sgn_sq (σ : Perm n) : sgn σ * sgn σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sgn,h]

def momentTerm (σ τ : Perm n) (v : Fin n → V n) : ℝ :=
    (sgn σ * sgn τ) * ∏ j, (v j (σ j) * v j (τ j))
lemma moment_term_integrable (hu : UnitMeasure μ) (σ τ : Perm n) :
    Integrable (momentTerm σ τ) (Measure.pi (fun _ : Fin n => μ)) :=
  (Integrable.fintype_prod (fun j => coord_int hu (σ j) (τ j))).const_mul _

lemma det_square_expansion (v : Fin n → V n) :
    detAbs v ^ (2:ℝ) = ∑ σ : Perm n, ∑ τ : Perm n, momentTerm σ τ v := by
  rw [Real.rpow_two, detAbs, sq_abs, Matrix.det_apply', pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  apply Finset.sum_congr rfl; intro τ _
  unfold momentTerm sgn cols
  rw [Finset.prod_mul_distrib]
  ring

lemma moment_term_value (hi : Isotropic μ) (σ τ : Perm n) :
    (∫ v, momentTerm σ τ v ∂(Measure.pi (fun _ : Fin n => μ))) = if σ = τ then 1 else 0 := by
  unfold momentTerm
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j (u : V n) => u (σ j) * u (τ j))]
  change ∀ i j : Fin n, (∫ u, u i * u j ∂μ) = if i=j then 1 else 0 at hi
  simp_rw [hi]
  by_cases he : σ = τ
  · subst τ; simp [sgn_sq]
  · have hx : ∃ j, σ j ≠ τ j := by
      by_contra! h; exact he (Equiv.ext h)
    obtain ⟨j,hj⟩ := hx
    have hz : (∏ i : Fin n, (if σ i = τ i then (1:ℝ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [he,hz]

lemma second_moment (hu : UnitMeasure μ) (hi : Isotropic μ) : D μ 2 = n.factorial := by
  unfold D
  simp_rw [det_square_expansion]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => moment_term_integrable hu σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => moment_term_integrable hu _ τ), moment_term_value hi]
  simp [Fintype.card_perm]

end Haddad
