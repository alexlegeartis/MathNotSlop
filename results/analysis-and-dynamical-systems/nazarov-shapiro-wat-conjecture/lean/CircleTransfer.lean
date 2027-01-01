import BoundaryPhase
open MeasureTheory Set Real
open scoped ENNReal
namespace WAT
lemma ac_normalized {τ : Measure ℝ} (hac : τ ≪ volume)
    (hs : τ (Ico 0 (2*π))ᶜ = 0) : τ ≪ m := by
  have ha : ∀ᵐ t ∂τ, t ∈ angles := by
    exact (show ∀ᵐ t ∂τ, t ∈ Ico 0 (2*π) from hs).mono fun _ ht => ⟨ht.1,ht.2.le⟩
  have h := hac.restrict angles
  rw [Measure.restrict_eq_self_of_ae_mem ha] at h
  intro s hz
  rw [m,Measure.smul_apply,smul_eq_mul] at hz
  have hc : ENNReal.ofReal (1/(2*π)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact h ((mul_eq_zero.mp hz).resolve_left hc)

lemma circle_transfer {ρ : Measure ℝ} {b : ℝ → ℂ}
    (hb : Measurable b) (hu : ∀ᵐ t ∂ρ, ‖b t‖ = 1)
    (hac : ρ.map (negPhase ∘ b) ≪ volume) :
    ρ.map b ≪ m.map (fun t => cis (-t)) := by
  have hs : (ρ.map (negPhase ∘ b)) (Ico 0 (2*π))ᶜ = 0 := by
    rw [Measure.map_apply (negPhase_meas.comp hb) measurableSet_Ico.compl]
    have h : (negPhase ∘ b) ⁻¹' (Ico 0 (2*π))ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun s hs => hs (negPhase_range (b s))
    rw [h,measure_empty]
  have hg : Measurable (fun t : ℝ => cis (-t)) := (cis_cont.comp continuous_neg).measurable
  have H := (ac_normalized hac hs).map hg
  rw [Measure.map_map hg (negPhase_meas.comp hb)] at H
  have he : (fun t : ℝ => cis (-t)) ∘ (negPhase ∘ b) =ᵐ[ρ] b :=
    hu.mono fun _ h => cis_negPhase h
  rwa [Measure.map_congr he] at H
end WAT
