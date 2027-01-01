import Process
namespace CompactChain
open MeasureTheory
open scoped ENNReal
noncomputable section

local instance (e:Data↪ℕ) : MeasurableSpace (Space e) := borel (Space e)
local instance (e:Data↪ℕ) : BorelSpace (Space e) := ⟨rfl⟩
local instance : MeasurableSpace Palette := borel Palette
local instance : BorelSpace Palette := ⟨rfl⟩

/-- Literal answer to HHL §9, §11(iv), with k=2, ε=1. The probability
space is the Borel path space with coordinate maps. The sole external
input is the standard two-sided stationary Markov path extension for
a probability-preserving transition, not any mixing or jump property. -/
theorem hhl_question (ext:StandardExtension) :
    ∃ (e:Data↪ℕ) (ν:Measure (ℤ→Space e)),
      CompactSpace (Space e) ∧ PathLaw (μ e) (P e) ν ∧
      Indep02 ν ∧ (∀ᵐ x ∂ν, ∀ i:ℤ,1≤dist (x i) (x (i+1))) := by
  obtain ⟨e,he⟩ := compact_markov_density
  obtain ⟨ν,h,h02,_,hj,_⟩ := path_conclusions e ext
  exact ⟨e,ν,he.1,h,h02,hj⟩

/-- All claims of the pinned main theorem, in one construction. -/
theorem full_note (ext:StandardExtension) :
    ∃ (e:Data↪ℕ) (ν:Measure (ℤ→Space e)),
      CompactSpace (Space e) ∧ Countable (Space e) ∧
      IsProbabilityMeasure (μ e) ∧ Measurable (P e) ∧
      (∀ s,IsProbabilityMeasure (P e s)) ∧
      Continuous (fun z:Space e×Space e=>pActual e z.1 z.2) ∧
      (∀ s t,0≤pActual e s t) ∧
      (∀ s,P e s=(μ e).withDensity (fun t=>ENNReal.ofReal (pActual e s t))) ∧
      (∀ O:Set (Space e), IsOpen O→O.Nonempty→0<μ e O) ∧
      (μ e).bind (P e)=μ e ∧ (∀ s,(P e s).bind (P e)=μ e) ∧
      (∀ s,P e s {t|1≤dist s t}=1) ∧
      PathLaw (μ e) (P e) ν ∧ Indep02 ν ∧ IndepHalves ν ∧
      (∀ᵐ x ∂ν, ∀ i:ℤ,1≤dist (x i) (x (i+1))) ∧
      Finite Palette ∧ IsProbabilityMeasure (ν.map (colorPath e)) ∧
      Stationary (ν.map (colorPath e)) ∧ IndepHalves (ν.map (colorPath e)) ∧
      (∀ᵐ x ∂(ν.map (colorPath e)), ∀ i:ℤ,x i≠x (i+1)) := by
  obtain ⟨e,hc,hcount,hm,hmp,hp,hpc,hpn,hd,hfull,hstat,hmix,hj⟩ := compact_markov_density
  obtain ⟨ν,hn,hi,hh,ha,hf,hprob,hss,hih,hproper⟩ := path_conclusions e ext
  exact ⟨e,ν,hc,hcount,hm,hmp,hp,hpc,hpn,hd,hfull,hstat,hmix,hj,hn,hi,hh,ha,hf,hprob,hss,hih,hproper⟩

#print axioms BlockSign.block
#print axioms CompactChain.correlation
#print axioms CompactChain.centered
#print axioms CompactChain.kernelIdentities
#print axioms CompactChain.p_same_color
#print axioms CompactChain.p_nonneg
#print axioms CompactChain.p_cont
#print axioms CompactChain.compact_markov_density
#print axioms CompactChain.path_conclusions
#print axioms CompactChain.hhl_question
#print axioms CompactChain.full_note
end
end CompactChain
