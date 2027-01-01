import Mathlib.MeasureTheory.Measure.GiryMonad
namespace CompactChain
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {S : Type} [MeasurableSpace S]
def PastEv (i : ℤ) (A : Set (ℤ → S)) : Prop :=
  MeasurableSet A ∧ ∀ x y : ℤ → S, (∀ j, j ≤ i → x j = y j) → (x ∈ A ↔ y ∈ A)
def FutureEv (i : ℤ) (A : Set (ℤ → S)) : Prop :=
  MeasurableSet A ∧ ∀ x y : ℤ → S, (∀ j, i ≤ j → x j = y j) → (x ∈ A ↔ y ∈ A)

-- The standard Markov formula at lag two BEFORE specializing the transition.
structure PathLaw (m : Measure S) (K : S → Measure S) (ν : Measure (ℤ → S)) : Prop where
  prob : IsProbabilityMeasure ν
  stationary : ∀ i : ℤ, ∀ A : Set (ℤ → S), MeasurableSet A →
    ν {x | (fun j => x (j+i)) ∈ A} = ν A
  marginal : ∀ i : ℤ, ∀ B : Set S, MeasurableSet B → ν {x | x i ∈ B} = m B
  step : ∀ i : ℤ, ∀ A, PastEv i A → ∀ B : Set S, MeasurableSet B →
    ν (A ∩ {x | x (i+1) ∈ B}) = ∫⁻ x in A, K (x i) B ∂ν
  pair : ∀ i : ℤ, ∀ D : Set (S × S), MeasurableSet D →
    ν {x | (x i,x (i+1)) ∈ D} = ∫⁻ s, K s {t | (s,t) ∈ D} ∂m
  -- f(s) is the conditional probability of B starting at s at i+2.
  tail : ∀ i : ℤ, ∀ B, FutureEv (i+2) B →
    ∃ f : S → ℝ≥0∞, Measurable f ∧ (∫⁻ s, f s ∂m) = ν B ∧
      ∀ A, PastEv i A → ν (A ∩ B) = ∫⁻ x in A, (∫⁻ s, f s ∂((K (x i)).bind K)) ∂ν

def ExtensionInput (S : Type) [MeasurableSpace S] : Prop :=
  ∀ (m : Measure S) (K : S → Measure S), IsProbabilityMeasure m → Measurable K →
    (∀ s, IsProbabilityMeasure (K s)) → m.bind K = m → ∃ ν, PathLaw m K ν

variable {m : Measure S} {K : S → Measure S} {ν : Measure (ℤ → S)}
lemma independent_halves (h : PathLaw m K ν) (mix : ∀ s, (K s).bind K = m)
    (i : ℤ) (A B : Set (ℤ → S)) (ha : PastEv i A) (hb : FutureEv (i+2) B) :
    ν (A ∩ B) = ν A * ν B := by
  obtain ⟨f,_,hf,hs⟩ := h.tail i B hb
  rw [hs A ha]
  simp only [mix, hf, lintegral_const, Measure.restrict_apply_univ, mul_comm]

lemma independent_pair (h : PathLaw m K ν) (mix : ∀ s, (K s).bind K = m)
    (A B : Set S) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ν ({x | x 0 ∈ A} ∩ {x | x 2 ∈ B}) = ν {x | x 0 ∈ A} * ν {x | x 2 ∈ B} := by
  apply independent_halves h mix 0
  · exact ⟨(measurable_pi_apply 0) ha, fun x y e => by
      change x 0 ∈ A ↔ y 0 ∈ A
      rw [e 0 le_rfl]⟩
  · exact ⟨(measurable_pi_apply 2) hb, fun x y e => by
      change x 2 ∈ B ↔ y 2 ∈ B
      rw [e 2 (by decide)]⟩

lemma all_edges (h : PathLaw m K ν) (D : Set (S × S)) (hd : MeasurableSet D)
    (good : ∀ s, K s {t | (s,t) ∈ D} = 1) (hm : IsProbabilityMeasure m) :
    ∀ᵐ x ∂ν, ∀ i : ℤ, (x i, x (i+1)) ∈ D := by
  letI := h.prob
  apply ae_all_iff.mpr
  intro i
  have he : ν {x | (x i,x (i+1)) ∈ D} = 1 := by
    rw [h.pair i D hd]
    simp [good]
  have hs : MeasurableSet {x : ℤ → S | (x i,x (i+1)) ∈ D} :=
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1))) hd
  rw [ae_iff]
  have hc := measure_compl (μ := ν) hs (measure_ne_top ν _)
  rw [he,measure_univ,tsub_self] at hc
  exact hc
end
end CompactChain
