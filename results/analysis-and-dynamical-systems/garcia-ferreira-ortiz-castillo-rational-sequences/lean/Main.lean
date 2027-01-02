import Endpoint
import RationalModel
import ScModel
import Mathlib.Topology.MetricSpace.Polish
namespace RationalSeq
open Set Topology TopologicalSpace
/-- Clopen cylinders form a basis, with no external zero-dimensionality assumption. -/
lemma cantor_basis : IsTopologicalBasis {s : Set C | IsClopen s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro s hs
    exact hs.isOpen
  · intro x u hx hu
    obtain ⟨v,⟨z,d,rfl⟩,hv,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _=>Bool)).exists_subset_of_mem_open hx hu
    refine ⟨PiNat.cylinder z d,⟨?_,PiNat.isOpen_cylinder _ _ _⟩,hv,hsub⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun i hi=>isClosed_singleton
lemma cantor_cover : Covering C := cover_of_basis cantor_basis
/-- The prior classification (BKO, Cor. 3.8(1)): all irrational A_n are Q^ℕ. -/
def IrrationalPrior : Prop :=
  ∀ n : ℕ, 0<n → Nonempty (↥(A n (univ : Set Irr)) ≃ₜ (ℕ→ℚ))
theorem irrational_levels (H : IrrationalPrior) {n m : ℕ} (hn:0<n) (hm:0<m) :
    Nonempty (↥(A n (univ : Set Irr)) ≃ₜ ↥(A m (univ : Set Irr))) := by
  obtain ⟨f⟩ := H n hn
  obtain ⟨g⟩ := H m hm
  exact ⟨f.trans g.symm⟩
noncomputable def rational_A_model (q : ℚ ≃ₜ ↥FBits) (n : ℕ) :
    ↥(A n (univ : Set ℚ)) ≃ₜ ↥(A n FBits) := by
  let f : ℚ→C := fun x=>(q x).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp q.isEmbedding
  have h : range f=FBits := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact (q y).property,
      fun hx=>⟨q.symm ⟨x,hx⟩,by simp [f]⟩⟩
  have e := A_embedding_homeo hf n
  rwa [h] at e
theorem rational_levels (q : ℚ ≃ₜ ↥FBits) (hs : StrictInput)
    (hu : BKOupper C) (ha : AbsD (K C) (K C))
    {n m : ℕ} (hn:0<n) (hm:n<m) :
    ¬Nonempty (↥(A n (univ : Set ℚ)) ≃ₜ ↥(A m (univ : Set ℚ))) := by
  rintro ⟨f⟩
  exact (levels cantor_cover hs hu ha hn hm).2
    ⟨(rational_A_model q n).symm.trans (f.trans (rational_A_model q m))⟩
/-- Exact source question and classification; all non-mathlib priors are explicit
    known descriptive-set-theoretic facts, not target-specific hypotheses. -/
theorem source_answer (sier : SierpinskiInput) (hp : StrictP) (hs : StrictInput)
    (hB : BKOwhole) (hu : BKOupper C) (ha : AbsP (K Irr) (K C)) (hd : AbsD (K C) (K C))
    (hI : IrrationalPrior) :
    ¬Nonempty (Sc Irr ≃ₜ Sc ℚ) ∧
    (∀ n : ℕ, 0<n → IsCompleteD n (A n FBits)) ∧
    (∀ n m : ℕ, 0<n → n<m →
      ¬Nonempty (↥(A n (univ : Set ℚ)) ≃ₜ ↥(A m (univ : Set ℚ)))) ∧
    (∀ n m : ℕ, 0<n → 0<m →
      Nonempty (↥(A n (univ : Set Irr)) ≃ₜ ↥(A m (univ : Set Irr)))) := by
  obtain ⟨q⟩ := model sier
  exact ⟨exact_question hB hp cantor_cover q ha,
    fun n hn=>finite_bits_complete hu hn,
    fun n m hn hm=>rational_levels q hs hu hd hn hm,
    fun n m hn hm=>irrational_levels hI hn hm⟩
/-- In particular, every zero-dimensional Polish test space is allowed. -/
theorem polish_source_hardness {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    (h : IsTopologicalBasis {s : Set Y | IsClopen s}) {n : ℕ} (hn:0<n)
    (S : Set Y) (hs : D2 n S) :
    ∃ f : Y→K C, Continuous f ∧ f ⁻¹' A n FBits=S := by
  letI := upgradeIsCompletelyMetrizable Y
  exact reduction (cover_of_basis h) rowE hn S hs
/-- Literal general Polish-ambient extension (Hurewicz trace + known CDH and upper bound). -/
theorem polish_general_complete {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    (H : TraceInput Z) (D : CDHInput) (hu : BKOupper Z)
    (X : Set Z) (hx : FSigma X) (hg : ¬IsGδ X) {n : ℕ} (hn:0<n) :
    IsCompleteD n (A n X) := by
  letI := upgradeIsCompletelyMetrizable Z
  exact general_complete H D hu X hx hg hn
end RationalSeq

#print axioms RationalSeq.sequence_compact
#print axioms RationalSeq.sc_model
#print axioms RationalSeq.reduction
#print axioms RationalSeq.gate_cont
#print axioms RationalSeq.assemble_mem_iff
#print axioms RationalSeq.assemble_cont
#print axioms RationalSeq.A_preimage
#print axioms RationalSeq.bits_preperfect
#print axioms RationalSeq.source_answer
#print axioms RationalSeq.general_complete
#print axioms RationalSeq.polish_source_hardness
#print axioms RationalSeq.polish_general_complete
#print axioms RationalSeq.notP_all
#print axioms RationalSeq.exact_question
#print axioms RationalSeq.finite_bits_complete
#print axioms RationalSeq.rational_levels
#print axioms RationalSeq.irrational_levels
#print axioms RationalSeq.trace_hardness
#print axioms RationalSeq.A_embedding_homeo
#print axioms RationalSeq.emptyRows_reduction
#print axioms RationalSeq.controls_reduce
