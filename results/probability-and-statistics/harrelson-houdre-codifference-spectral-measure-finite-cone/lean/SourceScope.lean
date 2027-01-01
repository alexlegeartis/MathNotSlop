import Decision
import DegreeMeasure
import ModelNormalize
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

/-- Literal ordered-block definition in HH 2001 author manuscript p.3:
every index in the second block is more than m beyond every index in
the first. Ordering within each finite tuple is immaterial. -/
def OrderedDependentLaw (m : ℕ) (Q : Measure (ℤ→ℝ)) : Prop :=
  ∀ (d e : ℕ) (j : Fin d→ℤ) (k : Fin e→ℤ),
    (∀ i l, (m:ℤ) < k l-j i) →
    Measure.map (fun x : ℤ→ℝ => ((fun i => x (j i)),(fun l => x (k l)))) Q =
      (Measure.map (fun x : ℤ→ℝ => fun i => x (j i)) Q).prod
      (Measure.map (fun x : ℤ→ℝ => fun l => x (k l)) Q)

def SourceClass (m : ℕ) (P : IDLaw ℤ) : Prop :=
  Stationary P ∧ OrderedDependentLaw m P.law

def SourceClassLaw (m : ℕ) (Q : Measure (ℤ→ℝ)) : Prop :=
  RawID Q ∧ (∀ s : ℤ, Measure.map (fun x : ℤ→ℝ => fun j => x (j+s)) Q=Q) ∧
    OrderedDependentLaw m Q

theorem ordered_of_strong {m : ℕ} {P : IDLaw ℤ} (hP : Class m P) : SourceClass m P := by
  refine ⟨hP.1,?_⟩
  intro d e j k h
  apply hP.2 d e j k
  intro i l
  have hp := h i l
  rw [abs_of_nonpos (by omega)]
  omega

/-- Exact source forward HH Theorem 2.1, including its weaker ordered
definition. The reverse from independent generator vectors in Def2.1
also has independence for arbitrary pairwise-separated finite index sets,
since the two groups of generator times are disjoint. -/
def SourceHHPrior : Prop :=
  (∀ m (P : IDLaw ℤ), SourceClass m P → ∃ G : IDLaw (Fin (m+1)), MAExp m P G) ∧
  (∀ m (G : IDLaw (Fin (m+1))), ∃ P : IDLaw ℤ, Class m P ∧ MAExp m P G)

theorem source_prior_to_HH (hh : SourceHHPrior) : HHPrior :=
  ⟨fun m P hP => hh.1 m P (ordered_of_strong hP),hh.2⟩

theorem source_law_normalize (fl : FiniteLogPrior) (m : ℕ) (Q : Measure (ℤ→ℝ))
    (hQ : SourceClassLaw m Q) :
    ∃ P : IDLaw ℤ, P.law=Q ∧ SourceClass m P := by
  obtain ⟨P,hP⟩ := normalized_of_raw fl Q hQ.1
  refine ⟨P,hP,stationary_from_law P ?_,?_⟩
  · rw [hP]
    exact hQ.2.1
  · rw [hP]
    exact hQ.2.2

theorem source_necessary_coeff (hh : SourceHHPrior) (lk : LKPrior)
    {m : ℕ} (P : IDLaw ℤ) (hP : SourceClass m P) :
    ∃ B : ℝ, cod P 0 0=(B:ℂ) ∧ FiniteCone B (processData m P) ∧
      (∀ h : ℕ, m<h → cod P 0 (h:ℤ)=0) := by
  obtain ⟨G,HG⟩ := hh.1 m P hP
  obtain ⟨g,b,a,ν,L⟩ := lk m G
  let B := (∑ l, mass (ofR (a l))) + ∫ x, mass (jump x) ∂ν
  refine ⟨B,constant_rep HG L,?_,fun h h' => tail_zero HG h'⟩
  rw [data_rep HG L]
  exact compress (fun l => ofR (a l)) (fun l => Or.inl (real_ofR (a l)))
    continuous_jump.measurable (integrable_mass_jump L.2.1) (fun x => Or.inr (circ_jump x))

theorem source_every_process_spectrum (hh : SourceHHPrior) (lk : LKPrior)
    {m : ℕ} (P : IDLaw ℤ) (hP : SourceClass m P) :
    ∃ (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m),
      (∀ l,0≤t l) ∧ (∀ l,RealVec (v l) ∨ Circ (v l)) ∧
      ∀ n : ℤ, momentZ (spectral haarCircle (density t v)) n=cod P 0 n := by
  obtain ⟨B,hB,HC,hTail⟩ := source_necessary_coeff hh lk P hP
  obtain ⟨t,v,ht,hv,hB',hD⟩ := HC
  exact ⟨t,v,ht,hv,cod_all_pos hP.1 (compressed_moments P hB hTail t v ht hB' hD)⟩

def SourceOccurs (m : ℕ) (μ : Measure Circle) : Prop :=
  ∃ P : IDLaw ℤ, SourceClass m P ∧ ∀ h : ℤ,momentZ μ h=cod P 0 h

theorem source_harrelson_houdre (hh : SourceHHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique) (m : ℕ) (μ : Measure Circle)
    [IsFiniteMeasure μ] : SourceOccurs m μ ↔ ConeDensity m μ := by
  constructor
  · rintro ⟨P,hP,hμ⟩
    obtain ⟨t,v,ht,hv,he⟩ := source_every_process_spectrum hh lk P hP
    exact ⟨t,v,ht,hv,uq μ _ inferInstance (finite_density t v)
      (fun h => (hμ h).trans (he h).symm)⟩
  · intro hm
    obtain ⟨P,hP,he⟩ := (harrelson_houdre (source_prior_to_HH hh) lk gen uq m μ).mpr hm
    exact ⟨P,ordered_of_strong hP,he⟩

theorem source_and_strong_same (hh : SourceHHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique) (m : ℕ) (μ : Measure Circle)
    [IsFiniteMeasure μ] : SourceOccurs m μ ↔ Occurs m μ := by
  rw [source_harrelson_houdre hh lk gen uq,harrelson_houdre (source_prior_to_HH hh) lk gen uq]

/-- Every actual ordinary source law, without being equipped with a chosen
normalized logarithm, has a well-defined all-moment spectrum and the finite
representation, via the independently established finite log theorem. -/
theorem source_law_spectrum (fl : FiniteLogPrior) (hh : SourceHHPrior)
    (lk : LKPrior) {m : ℕ} (Q : Measure (ℤ→ℝ)) (hQ : SourceClassLaw m Q) :
    ∃ (P : IDLaw ℤ) (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m),
      P.law=Q ∧ (∀ l,0≤t l) ∧ (∀ l,RealVec (v l) ∨ Circ (v l)) ∧
      ∀ n : ℤ, momentZ (spectral haarCircle (density t v)) n=cod P 0 n := by
  obtain ⟨P,hP,hclass⟩ := source_law_normalize fl m Q hQ
  obtain ⟨t,v,ht,hv,he⟩ := source_every_process_spectrum hh lk P hclass
  exact ⟨P,t,v,hP,ht,hv,he⟩

/-- The selected normalized exponent does not depend on the patching choices. -/
theorem normalized_law_unique {I : Type*} (P Q : IDLaw I) (h : P.law=Q.law) :
    P.psi=Q.psi := by
  funext t
  have hp := P.psi_cont t
  have hq := Q.psi_cont t
  have h0 : P.psi ((0:ℝ) • t)=Q.psi ((0:ℝ) • t) := by simp [P.psi_zero,Q.psi_zero]
  have he (r : ℝ) : Complex.exp (P.psi (r • t))=Complex.exp (Q.psi (r • t)) := by
    rw [P.char_eq,Q.char_eq,h]
  simpa only [one_smul] using congrFun (curve_log_unique hp hq h0 he) 1

end
end Codiff
