import Mathlib.Topology.GDelta.MetrizableSpace
import Cover
import Reduction
import Embed
namespace RationalSeq
open Set Topology Filter TopologicalSpace
lemma bits_countable : FBits.Countable := by
  classical
  let f := fun s : Finset ℕ => fun i : ℕ => decide (i ∈ s)
  apply (countable_range f).mono
  intro x hx
  have h : {i | x i = true}.Finite := hx
  refine ⟨h.toFinset,?_⟩
  funext i
  simp [f,h.mem_toFinset]
lemma bits_dense : Dense FBits := by
  intro x
  have ht : Tendsto (fun k => truncate k x) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_gt_atTop i).mono fun k hk => by simp [truncate,hk]
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun k => truncate_finite k x)
def CDHInput : Prop :=
  ∀ A B : Set C, A.Countable → Dense A → B.Countable → Dense B →
    ∃ e : C ≃ₜ C, e '' A = B
variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]
def FSigma {Y : Type*} [TopologicalSpace Y] (S : Set Y) := ∃ F : ℕ → Set Y, (∀ i, IsClosed (F i)) ∧ S = ⋃ i, F i
def TraceInput (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ X : Set Z, FSigma X → ¬ IsGδ X →
    ∃ f : C → Z, IsEmbedding f ∧ (f ⁻¹' X).Countable ∧ Dense (f ⁻¹' X)
lemma trace_hardness (H : TraceInput Z) (D : CDHInput)
    (X : Set Z) (hX : FSigma X) (hnX : ¬IsGδ X) {n : ℕ} (hn : 0<n)
    {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y] (hc : Covering Y)
    (S : Set Y) (hs : D2 n S) :
    ∃ g : Y → K Z, Continuous g ∧ g ⁻¹' A n X = S := by
  obtain ⟨f,hf,ht,hd⟩ := H X hX hnX
  obtain ⟨e,he⟩ := D _ _ bits_countable bits_dense ht hd
  have hg : IsEmbedding (f ∘ e) := hf.comp e.isEmbedding
  have hp : (f ∘ e) ⁻¹' X = FBits := by
    rw [preimage_comp,← he,preimage_image_eq _ e.injective]
  obtain ⟨u,hu,hsu⟩ := reduction hc rowE hn S hs
  refine ⟨NonemptyCompacts.map _ hg.continuous ∘ u,
    hg.continuous.nonemptyCompacts_map.comp hu,?_⟩
  rw [preimage_comp,A_preimage hg,hp,hsu]
lemma separates {Y : Type*} [TopologicalSpace Y] (H : StrictInput)
    (hc : Covering C) {n m : ℕ} (hn : n<m)
    (S : Set Y) (hS : D2 n S)
    (absD : ∀ A : Set Y, ∀ B : Set (K C), (↥A ≃ₜ ↥B) → D2 n A → D2 n B) :
    ¬Nonempty (↥S ≃ₜ ↥(A m FBits)) := by
  rintro ⟨e⟩
  exact exact_lower H hn _ (reduction hc rowE (by omega : 0<m)) (absD _ _ e hS)
end RationalSeq
