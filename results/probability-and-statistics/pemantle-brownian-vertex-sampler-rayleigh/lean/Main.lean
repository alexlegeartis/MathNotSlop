import Final
import FanoBridge
import Comparison
import Labels
namespace BrownVertex
open Set MeasureTheory Finset
lemma gen_mass {Ω : Type*} [MeasurableSpace Ω] (G : AmbientBM 4 Ω) (p : Fin 4 → ℝ)
    (z : Fin 4 → ℂ) :
    generating (fun i => mass G four p (pairs i)) z =
      ∑ T ∈ four, (mass G four p T:ℂ)*∏ j ∈ T,z j := by
  have E (f : Finset (Fin 4) → ℂ) :
      (∑ i, f (pairs i)) = ∑ T ∈ four,f T := by
    rw [← four_image,Finset.sum_image (fun _ _ _ _ h=>pairs_inj h)]
  exact E (fun T => (mass G four p T:ℂ)*∏ j ∈ T,z j)
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {M : BrownianFamily Ω} (H : ExitFacts M)
variable (G : AmbientBM 4 Ω') (S : SamplerFacts G)
include H S in
theorem source_uniform (R : ChartRestart G M) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/2^160) :
    let u := (1/2+Real.sqrt 2/8)*ε
    let v := (1/2-Real.sqrt 2/8)*ε
    let p : Fin 4 → ℝ := ![1-u,1-v,u,v]
    let w : Fin 6 → ℝ := fun i => mass G four p (pairs i)
    (∃ z : Fin 4 → ℝ, (∀ i, 0 < z i) ∧ 0 < Z w z ∧
      (∀ j, 0 ≤ tilted w z j) ∧ (∑ j,tilted w z j)=1 ∧
      inc (tilted w z) 0 * inc (tilted w z) 3 < joint (tilted w z) 0 3) ∧
    (∃ z : Fin 4 → ℂ, (∀ i, 0 < (z i).im) ∧
      (∑ T ∈ four, (mass G four p T:ℂ)*∏ j ∈ T,z j) = 0) := by
  dsimp only
  rw [← start_chart ε]
  obtain ⟨hc,⟨z,hz,h0⟩⟩ := actual_uniform H G S R he hs
  exact ⟨hc,⟨z,hz,(gen_mass G (chart (start ε)) z).symm.trans h0⟩⟩
end BrownVertex

#print axioms BrownVertex.chart_isometry
#print axioms BrownVertex.hyp_hull
#print axioms BrownVertex.lap_h_nonpos
#print axioms BrownVertex.lap_g
#print axioms BrownVertex.output
#print axioms BrownVertex.ball_occ
#print axioms BrownVertex.rare
#print axioms BrownVertex.sector
#print axioms FieldWitness.det_bound
#print axioms FieldWitness.pair14
#print axioms FieldWitness.complex_witness
#print axioms BrownVertex.tilt_cov
#print axioms BrownVertex.actual_uniform
#print axioms BrownVertex.source_uniform
#print axioms Fano.basis_labels
#print axioms Fano.actual_fano_uniform
#print axioms Fano.actual_fano_zero
#print axioms BrownComparison.uniform_basis_SR
