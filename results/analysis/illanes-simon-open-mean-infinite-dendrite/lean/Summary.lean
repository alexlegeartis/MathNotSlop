import Endpoints
import NoCircle
import Hyperspace
import Mathlib.Topology.Instances.CantorSet
open Set Filter Topology TopologicalSpace
open scoped Topology
namespace ISMean
noncomputable section

lemma qr_quot : IsQuotientMap qr :=
  IsQuotientMap.of_surjective_continuous qr_surj qr_cont
lemma ends_embedding : IsEmbedding ends :=
  (ends_cont.isClosedEmbedding ends_inj).isEmbedding
lemma not_finite_tree : ¬ Set.Finite {p : D | arcEndpoint p} := endpoints_infinite

def binaryWord (a : ℕ→Bool) : Addr := fun i=>if a i then 1 else 0
lemma binaryWord_inj : Function.Injective binaryWord := by
  intro a b H
  funext i
  have H' := congrFun H i
  cases h₁ : a i <;> cases h₂ : b i <;> simp [binaryWord,h₁,h₂] at H' ⊢
lemma binaryWord_cont : Continuous binaryWord := by
  apply continuous_pi
  intro i
  have hf : Continuous (fun b : Bool => if b then (1:Fin 3) else 0) := continuous_of_discreteTopology
  exact hf.comp (continuous_apply i)
def cantorEnds : cantorSet → D := ends ∘ binaryWord ∘ cantorSetHomeomorphNatToBool
lemma cantorEnds_emb : IsEmbedding cantorEnds := by
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hC : Continuous cantorEnds :=
    ends_cont.comp (binaryWord_cont.comp cantorSetHomeomorphNatToBool.continuous)
  have hI : Function.Injective cantorEnds :=
    ends_inj.comp (binaryWord_inj.comp cantorSetHomeomorphNatToBool.injective)
  exact (hC.isClosedEmbedding hI).isEmbedding
lemma cantorEnds_endpoint (z : cantorSet) : arcEndpoint (cantorEnds z) :=
  endpoint_one _

/-- Literally the two-point hyperspace retraction fixes every singleton. -/
lemma ret_of_singleton (K : F2) (x : D) (hK : (K.1 : Set D)={x}) : ret K=x := by
  have H : K=singletonF x := Subtype.ext (SetLike.coe_injective (hK.trans (singletonF_coe x).symm))
  rw [H,singletonF_ret]

/-- Every part of the existence claim, for the explicit metric model. -/
theorem ternary_open_mean :
    Nonempty D ∧ CompactSpace D ∧ ConnectedSpace D ∧ LocallyConnectedSpace D ∧
    (∀ f : Circle→D, Continuous f → ¬ Function.Injective f) ∧
    Set.Infinite {p : D | arcEndpoint p} ∧
    (∀ n (f : Fin n→Ht→D), (∀ i,Continuous (f i)) → (∀ i,Function.Injective (f i)) →
      ¬ (∀ p : D, ∃ i t,f i t=p)) ∧
    IsEmbedding cantorEnds ∧ (∀ z,arcEndpoint (cantorEnds z)) ∧
    Continuous meanPair ∧ IsOpenMap meanPair ∧ LipschitzWith 1 meanPair ∧
    (∀ x y,mean x y=mean y x) ∧ (∀ x,mean x x=x) ∧
    Continuous ret ∧ IsOpenMap ret ∧ IsEmbedding singletonF ∧
    (∀ K x,(K.1 : Set D)={x} → ret K=x) := by
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,no_circle,
    endpoints_infinite,no_finite_arc_cover,cantorEnds_emb,cantorEnds_endpoint,mean_cont,mean_open,mean_lipschitz,
    mean_comm,mean_self,ret_cont,ret_open,singletonF_embedding,ret_of_singleton⟩

#print axioms qr_quot
#print axioms ternary_open_mean
end
end ISMean
