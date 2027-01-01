import Half
import Classify
open scoped ENNReal
open MeasureTheory Filter Topology
namespace EPPF

theorem nongibbs_half (P : Law) (h : Represents halfLaw P) : ¬Gibbs P := by
  intro H
  obtain ⟨W,V,hw,hW,hV,g⟩ := H
  have J := half_p31 P h
  have E := half_p22 P h
  rw [g [2,0]] at J
  rw [g [1,1]] at E
  have J' : V 4 2 * W 2 = 1/16 := by simpa [total,hw] using J
  have E' : V 4 2 * (W 1*W 1)=0 := by simpa [total] using E
  have H : V 4 2=0 := (mul_eq_zero.mp E').resolve_right (mul_pos (hW 1) (hW 1)).ne'
  rw [H,zero_mul] at J'
  norm_num at J'

theorem half_rate (P : Law) (S : SampleLaw halfLaw P) :
    ∀ᵐ x ∂S.ν, Tendsto (fun n => (blocksSeen x.2 n : ℝ)/n) atTop (𝓝 (1/2:ℝ)) := by
  have H := one_rate S half_one
  have E : ∀ᵐ x ∂S.ν, x.1=halfMass := by
    apply ae_of_ae_map (p := fun s : Mass => s=halfMass) measurable_fst.aemeasurable
    rw [S.marginal]
    change ∀ᵐ s ∂Measure.dirac halfMass, s=halfMass
    simp [ae_dirac_eq]
  filter_upwards [H,E] with x hx he
  rw [he] at hx
  simpa [halfMass] using hx

theorem pitman_counterexample (N : NacuInput) (K : KingmanInput) (I : SamplingInput) :
    ∃ (P : Law) (S : SampleLaw halfLaw P),
      Represents halfLaw P ∧ Markov P ∧ Diverges S ∧ ¬Gibbs P ∧
      P.p [2,0]=1/16 ∧ P.p [1,1]=0 ∧
      (∀ᵐ x ∂S.ν, Tendsto (fun n => (blocksSeen x.2 n : ℝ)/n) atTop (𝓝 (1/2:ℝ))) := by
  obtain ⟨P,hP⟩ := K.2 halfLaw
  obtain ⟨S⟩ := I halfLaw P hP
  exact ⟨P,S,hP,(markov_iff_single N P).mpr (single_one halfLaw P hP half_one),
    (diverges_iff S).mpr half_infinite,nongibbs_half P hP,half_p31 P hP,half_p22 P hP,half_rate P S⟩

theorem not_pitman_form_half (P : Law) (h : Represents halfLaw P) :
    ¬Pitman46Form P := by
  rintro ⟨α,hα,hα',V,hV,F⟩
  exact nongibbs_half P h (normalized_is_gibbs P ⟨V,hV,Or.inr ⟨α,hα',F⟩⟩)
end EPPF
