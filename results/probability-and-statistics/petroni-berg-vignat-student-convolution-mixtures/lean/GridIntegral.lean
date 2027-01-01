import MeasureSupport
open MeasureTheory Finset
namespace GridIntegral
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : ℝ} {N : ℕ}

theorem integrate (h : ∀ᵐ x ∂μ, ∃ j : ℕ, j < N ∧ x = L - j) (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = ∑ j ∈ range N, μ.real {L - (j:ℝ)} * f (L-j) := by
  classical
  let g (j : ℕ) := ({L - (j:ℝ)} : Set ℝ).indicator (fun _ => f (L-j))
  have hg (j : ℕ) : Integrable (g j) μ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have he : f =ᵐ[μ] fun x => ∑ j ∈ range N, g j x := by
    filter_upwards [h] with x hx
    obtain ⟨j,hj,rfl⟩ := hx
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp [g]
    · intro k _ hkj
      apply Set.indicator_of_notMem
      change L - (j:ℝ) ≠ L - (k:ℝ)
      intro eq; apply hkj; exact_mod_cast (show (k:ℝ) = j by linarith)
  rw [integral_congr_ae he, integral_finsetSum _ (fun j _ => hg j)]
  apply sum_congr rfl
  intro j _
  unfold g; rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

theorem unique (h : ∀ᵐ x ∂μ, ∃ j : ℕ, j < N ∧ x = L - j)
    (h' : ∀ᵐ x ∂ν, ∃ j : ℕ, j < N ∧ x = L - j)
    (m : ∀ j : ℕ, j < N → μ.real {L - (j:ℝ)} = ν.real {L - (j:ℝ)}) :
    μ = ν := by
  ext s hs
  have he : (∫ x, s.indicator (fun _ => (1:ℝ)) x ∂μ) =
      ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂ν := by
    rw [integrate h, integrate h']
    exact sum_congr rfl fun j hj => by rw [m j (mem_range.mp hj)]
  rw [integral_indicator_const _ hs, integral_indicator_const _ hs, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at he
  exact (measureReal_eq_measureReal_iff (measure_ne_top μ s) (measure_ne_top ν s)).mp he
end GridIntegral
