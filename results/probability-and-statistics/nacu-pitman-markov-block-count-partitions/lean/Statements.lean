import Counter
import Bounded
import MassSemantics
import Recurrence
import NextEvent
import Filtration
open scoped ENNReal
open MeasureTheory Filter Topology
namespace EPPF

def StandardGibbs (P : Law) : Prop :=
  ∃ V : ℕ→ℕ→ℝ, V 1 1=1 ∧ (∀ n k, 0≤V n k) ∧
   (( (∀ l, P.p l=V (total l) l.length) ∧
      ∀ n k, 0<k → k≤n → V n k=(k:ℝ)*V (n+1) k+V (n+1) (k+1)) ∨
    ∃ α : ℝ, α<1 ∧
      (∀ l, P.p l=V (total l) l.length*(l.map (rising α)).prod) ∧
      ∀ n k, 0<k → k≤n → V n k=((n:ℝ)-α*k)*V (n+1) k+V (n+1) (k+1))

theorem p_one (P : Law) : P.p [0]=1 := by
  have H := P.cons []
  rw [P.init] at H
  simpa [joins,ext] using H.symm

theorem standard_gibbs (P : Law) : NormalizedGibbs P ↔ StandardGibbs P := by
  constructor
  · rintro ⟨V,hV,H⟩
    rcases H with H|⟨α,hα,H⟩
    · have E : V 1 1=1 := by have J := H [0]; rw [p_one] at J; simpa [total] using J.symm
      exact ⟨V,E,hV,Or.inl ⟨H,flat_recurrence P V H⟩⟩
    · have E : V 1 1=1 := by
        have J := H [0]; rw [p_one] at J
        simpa [total,rising] using J.symm
      exact ⟨V,E,hV,Or.inr ⟨α,hα,H,rising_recurrence P α hα V H⟩⟩
  · rintro ⟨V,h₁,hV,(⟨H,J⟩|⟨α,hα,H,J⟩)⟩
    · exact ⟨V,hV,Or.inl H⟩
    · exact ⟨V,hV,Or.inr ⟨α,hα,H⟩⟩

def AtMostOneAtom (R : PaintLaw) : Prop := ∀ᵐ s ∂R.μ, ∀ i≥1, s.1 i=0

def DustOrTwo (R : PaintLaw) : Prop :=
  ∀ᵐ s ∂R.μ, (s.2=1 ∧ ∀ i, s.1 i=0) ∨ (s.2=0 ∧ ∀ i≥2, s.1 i=0)

theorem one_atom_literal (R : PaintLaw) : OneAtom R ↔ AtMostOneAtom R := by
  constructor
  · intro H
    filter_upwards [H,R.proper] with s h hp
    exact (cap_failure s.1 hp.1 1).mp h
  · intro H
    filter_upwards [H,R.proper] with s h hp
    exact (cap_failure s.1 hp.1 1).mpr h

/-- Full Markov-count classification on the actual random partition sample paths. -/
theorem actual_classification (N : NacuInput) (P : Law) (R : PaintLaw)
    (h : Represents R P) (S : SampleLaw R P) :
    ActualMarkov S ↔ StandardGibbs P ∨ AtMostOneAtom R ∨ DustOrTwo R := by
  rw [actual_markov_iff S,classification_normalized N P R h,standard_gibbs P,
    one_atom_literal R,two_family_semantics R] <;> rfl

/-- The extra restriction of almost-sure divergence. -/
theorem actual_infinite_classification (N : NacuInput) (P : Law) (R : PaintLaw)
    (h : Represents R P) (S : SampleLaw R P) (D : Diverges S) :
    ActualMarkov S ↔ StandardGibbs P ∨
      (AtMostOneAtom R ∧ ∀ᵐ s ∂R.μ, s.1 0<1) := by
  rw [actual_markov_iff S,infinite_classification N P R h S D,standard_gibbs P]
  constructor
  · rintro (g|⟨o,d⟩)
    · exact Or.inl g
    · exact Or.inr ⟨(one_atom_literal R).mp o,(one_dust_parameter R o).mp d⟩
  · rintro (g|⟨o,d⟩)
    · exact Or.inl g
    · have o' := (one_atom_literal R).mpr o
      exact Or.inr ⟨o',(one_dust_parameter R o').mpr d⟩

/-- Pitman's original premise with no dust yields his classical Gibbs form. -/
theorem actual_pitman_dustfree (N : NacuInput) (T : Pitman46Input)
    (P : Law) (R : PaintLaw) (h : Represents R P) (S : SampleLaw R P)
    (D : Diverges S) (hd : DustFree R) (H : ActualMarkov S) : Pitman46Form P :=
  pitman_dustfree N T P R h S D hd ((actual_markov_iff S).mp H)

/-- The literal original negative answer, with both exact probabilities and rate. -/
theorem actual_pitman_counterexample (N : NacuInput) (K : KingmanInput) (I : SamplingInput) :
    ∃ (P : Law) (S : SampleLaw halfLaw P),
      Represents halfLaw P ∧ ActualMarkov S ∧ Diverges S ∧ ¬Pitman46Form P ∧
      ¬Gibbs P ∧ P.p [2,0]=1/16 ∧ P.p [1,1]=0 ∧
      (∀ᵐ x ∂S.ν, Tendsto (fun n => (blocksSeen x.2 n : ℝ)/n) atTop (𝓝 (1/2:ℝ))) := by
  obtain ⟨P,S,h,H,D,ng,p31,p22,rate⟩ := pitman_counterexample N K I
  exact ⟨P,S,h,(actual_markov_iff S).mpr H,D,not_pitman_form_half P h,ng,p31,p22,rate⟩
theorem probability_classification (N : NacuInput) (P : Law) (R : PaintLaw)
    (h : Represents R P) (S : SampleLaw R P) :
    ProbabilityMarkov S ↔ StandardGibbs P ∨ AtMostOneAtom R ∨ DustOrTwo R :=
  (actual_probability_markov S).symm.trans (actual_classification N P R h S)
theorem representation_and_classification (N : NacuInput) (K : KingmanInput)
    (I : SamplingInput) (P : Law) :
    ∃ (R : PaintLaw) (S : SampleLaw R P), Represents R P ∧
      (ProbabilityMarkov S ↔ StandardGibbs P ∨ AtMostOneAtom R ∨ DustOrTwo R) := by
  obtain ⟨R,hR⟩ := K.1 P
  obtain ⟨S⟩ := I R P hR
  exact ⟨R,S,hR,probability_classification N P R hR S⟩
end EPPF
