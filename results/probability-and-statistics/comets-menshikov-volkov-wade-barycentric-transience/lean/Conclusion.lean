import Escape
import Position
open MeasureTheory Filter Real
open scoped ENNReal
namespace CMVW
lemma relative_liminf : ∀ᵐ ω ∂μ, liminf (fun n=>ENNReal.ofReal |X ω n-G ω n|) atTop < ∞ := by
  filter_upwards [relative_returns] with ω h
  obtain ⟨C,hC⟩ := h
  have H : ∃ᶠ n in atTop, ENNReal.ofReal |X ω n-G ω n|≤ENNReal.ofReal C := by
    refine hC.mono fun n hn=>?_ 
    rw [←Y_eq]
    exact ENNReal.ofReal_le_ofReal hn
  exact (liminf_le_of_frequently_le' H).trans_lt ENNReal.ofReal_lt_top
lemma not_relative_escape : ∀ᵐ ω ∂μ, ¬ Tendsto (fun n=>|X ω n-G ω n|) atTop atTop := by
  filter_upwards [relative_returns] with ω h
  obtain ⟨C,hC⟩ := h
  intro H
  have a : ∀ᶠ n in atTop, C+1≤|X ω n-G ω n| := tendsto_atTop.mp H _
  have b := hC.and_eventually a
  obtain ⟨n,hn,hm⟩ := b.exists
  rw [←Y_eq] at hm
  linarith
lemma refutes_biconditional :
    (∀ᵐ ω ∂μ, Tendsto (fun n=>|X ω n|) atTop atTop) ∧
    ¬ (∀ᵐ ω ∂μ, Tendsto (fun n=>|X ω n-G ω n|) atTop atTop) := by
  refine ⟨absolute_escape,fun h=>?_⟩
  have q : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h,not_relative_escape] with ω a b
    exact b a
  have j : μ Set.univ=0 := by simpa [ae_iff] using q
  exact one_ne_zero (show (1:ℝ≥0∞)=0 by simpa using j)
lemma full_conclusion : ∀ᵐ ω ∂μ,
    liminf (fun n=>ENNReal.ofReal |X ω n-G ω n|) atTop < ∞ ∧
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 70*log ((n:ℝ)+1)-C≤X ω n) ∧
    Tendsto (fun n=>|X ω n|) atTop atTop := by
  filter_upwards [relative_liminf,growth,absolute_escape] with ω h1 h2 h3
  exact ⟨h1,h2,h3⟩
end CMVW
