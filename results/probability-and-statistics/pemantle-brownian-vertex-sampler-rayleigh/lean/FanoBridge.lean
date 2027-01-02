import Sampler
import Special

namespace Fano
open Set Finset BrownVertex
lemma card_bases : bases.card = 28 := by decide +kernel
lemma degree_bases (i : Fin 7) : (bases.filter (fun S => i ∈ S)).card = 12 := by
  fin_cases i <;> decide +kernel
noncomputable def bary : Fin 7 → ℝ := fun _ => 3/7
lemma bary_poly : bary ∈ poly bases := by
  have h : bases.Nonempty := by
    rw [← Finset.card_pos,card_bases]; decide
  have E := bary_mem bases h
  have K : bary = (fun i => (∑ S ∈ bases,vertex S i)/(bases.card:ℝ)) := by
    funext i
    simp only [bary,vertex]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,degree_bases,card_bases]
    norm_num
  rw [K]
  exact E

variable {Ω : Type*} [MeasurableSpace Ω] (G : AmbientBM 7 Ω) (S : SamplerFacts G)
include S in
theorem actual_fano_zero :
    ∃ z : Fin 7 → ℂ, (∀ i, 0 < (z i).im) ∧
      ∑ T ∈ bases,(mass G bases bary T : ℂ)*(∏ i ∈ T,z i) = 0 := by
  refine ⟨Fano.z,Fano.pos,witness _ ?_⟩
  intro f hf hs T hT
  exact S.equiv bases f hf hs bary bary_poly bary rfl T hT
include S in
theorem actual_fano_uniform (T : Triple) (hT : T ∈ bases) :
    mass G bases bary T = 1/28 := by
  have inv : Invariant (mass G bases bary) := by
    intro f hf hs T hT
    exact S.equiv bases f hf hs bary bary_poly bary rfl T hT
  have tot := S.norm bases bary bary_poly
  rw [Finset.sum_congr rfl (same _ inv),Finset.sum_const,nsmul_eq_mul,card_bases] at tot
  rw [same _ inv T hT]
  norm_num at tot
  linarith
end Fano
