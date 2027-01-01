import BoundaryPhase
import Mixture
open MeasureTheory Set Filter Real
namespace WAT
lemma join_moments {σ ν μ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    {b : ℝ → ℂ} (hb : Measurable b) (h1 : ∀ᵐ s ∂σ, ‖b s‖ ≤ 1)
    (hν : ν (Ico 0 (2*π))ᶜ = 0)
    (poisson : ∀ z : ℂ, ‖z‖ < 1 →
      Integrable (poissonWeight z) ν ∧ (∫ t, poissonWeight z t ∂ν) = 1 ∧
      ∀ n : ℕ, (∫ t, poissonWeight z t • (cis (-t)^n) ∂ν) = z^n)
    (hm : ∀ n : ℕ, moment μ n = ∫ s, b s ^ n ∂σ)
    (uniq : ∀ ξ : Measure ℝ, IsFiniteMeasure ξ → ξ (Ico 0 (2*π))ᶜ = 0 →
      (∀ n, moment μ n = moment ξ n) → μ = ξ) :
    (σ.restrict {s | ‖b s‖ = 1}).map (negPhase ∘ b) ≤ μ := by
  let E := {s | ‖b s‖ = 1}
  have me : MeasurableSet E := measurableSet_eq_fun hb.norm measurable_const
  have he : ∀ᵐ s ∂σ.restrict E, ‖b s‖ = 1 := ae_restrict_mem me
  have hi : ∀ᵐ s ∂σ.restrict Eᶜ, ‖b s‖ < 1 := by
    refine (ae_restrict_iff' me.compl).mpr ?_
    exact h1.mono fun s hs hne => lt_of_le_of_ne hs hne
  obtain ⟨ξ,fi,ac,hξ⟩ := mixture hb hi poisson
  let τ := (σ.restrict E).map (negPhase ∘ b)
  haveI : IsFiniteMeasure ξ := fi
  have ht : τ (Ico 0 (2*π))ᶜ = 0 := by
    unfold τ
    rw [Measure.map_apply (negPhase_meas.comp hb) measurableSet_Ico.compl]
    have h : (negPhase ∘ b) ⁻¹' (Ico 0 (2*π))ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun s hs => hs (negPhase_range (b s))
    rw [h,measure_empty]
  have eq : μ = τ + ξ := by
    apply uniq _ inferInstance
    · rw [Measure.add_apply,ht,ac hν,add_zero]
    intro n
    have H (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        Integrable (fun t => cis (-t)^n) ρ := by
      refine Integrable.of_bound ((cis_cont.comp continuous_neg).pow n).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun t => by simp [norm_pow,cis_norm]
    have B : Integrable (fun t => b t^n) σ := by
      refine Integrable.of_bound (hb.pow_const n).aestronglyMeasurable 1 ?_
      exact h1.mono fun t h => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
    rw [hm n]
    unfold moment
    rw [integral_add_measure (H τ) (H ξ)]
    change _ = moment τ n + moment ξ n
    rw [hξ n,show moment τ n = _ from boundary_moments hb he n,integral_add_compl me B]
  rw [eq]
  exact Measure.le_add_right (μ:=τ) (ν:=τ) (ν':=ξ) le_rfl
end WAT
