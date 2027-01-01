import OpenMean
import Compact
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Data.Set.Card
open Set Filter Topology TopologicalSpace
open scoped Topology
namespace ISMean
noncomputable section

abbrev F2 := {K : NonemptyCompacts D // ∃ a b : D, (K : Set D)={a,b}}

lemma F2_iff_encard (K : NonemptyCompacts D) :
    (∃ a b : D,(K : Set D)={a,b}) ↔ (K : Set D).encard≤2 := by
  constructor
  · rintro ⟨a,b,hK⟩
    rw [hK]
    calc
      ({a,b} : Set D).encard ≤ ({b} : Set D).encard+1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; exact one_add_one_eq_two
  · intro H
    by_cases h : (K : Set D).encard≤1
    · obtain he | ⟨a,ha⟩ := Set.encard_le_one_iff_eq.mp h
      · exact False.elim (K.nonempty.ne_empty he)
      · exact ⟨a,a,by simpa using ha⟩
    · obtain ⟨a,b,ha,hb,hab⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge h)
      have HS : ({a,b}:Set D)⊆(K:Set D) := by
        intro z hz
        rcases hz with rfl|rfl <;> assumption
      have hfin : (K : Set D).Finite := Set.finite_of_encard_le_coe H
      refine ⟨a,b,?_⟩
      exact (hfin.eq_of_subset_of_encard_le' HS (by rwa [Set.encard_pair hab])).symm

def pairC (z : D×D) : NonemptyCompacts D :=
  ({z.1}:NonemptyCompacts D) ⊔ {z.2}
lemma pairC_coe (z : D×D) : (pairC z : Set D)={z.1,z.2} := by
  simp [pairC,NonemptyCompacts.coe_sup,Set.pair_comm]
def pairF (z : D×D) : F2 := ⟨pairC z,⟨z.1,z.2,pairC_coe z⟩⟩
lemma pairF_surj : Function.Surjective pairF := by
  rintro ⟨K,a,b,hK⟩
  refine ⟨(a,b),Subtype.ext (SetLike.coe_injective ?_)⟩
  exact (pairC_coe _).trans hK.symm
lemma pairC_cont : Continuous pairC :=
  (NonemptyCompacts.continuous_singleton.comp continuous_fst).sup
  (NonemptyCompacts.continuous_singleton.comp continuous_snd)
lemma pairF_cont : Continuous pairF := pairC_cont.subtype_mk _
lemma pairF_quot : IsQuotientMap pairF := IsQuotientMap.of_surjective_continuous pairF_surj pairF_cont

lemma pair_fiber_mean (x y : D×D) (H : pairF x=pairF y) : meanPair x=meanPair y := by
  have Hset : ({x.1,x.2}:Set D)={y.1,y.2} := by
    rw [← pairC_coe,← pairC_coe]
    exact congrArg (fun z : F2=>(z.1:Set D)) H
  have h₁ : x.1=y.1 ∨ x.1=y.2 := by
    have H₁ : x.1∈({x.1,x.2}:Set D) := by simp
    rw [Hset] at H₁
    simpa using H₁
  have h₂ : x.2=y.1 ∨ x.2=y.2 := by
    have H₂ : x.2∈({x.1,x.2}:Set D) := by simp
    rw [Hset] at H₂
    simpa using H₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · have H₂ : y.2∈({x.1,x.2}:Set D) := by rw [Hset]; simp
    rw [h₁,h₂] at H₂
    have h : y.2=y.1 := by simpa using H₂
    simp [meanPair,h₁,h₂,h]
  · simp [meanPair,h₁,h₂]
  · simp [meanPair,h₁,h₂,mean_comm]
  · have H₁ : y.1∈({x.1,x.2}:Set D) := by rw [Hset]; simp
    rw [h₁,h₂] at H₁
    have h : y.1=y.2 := by simpa using H₁
    simp [meanPair,h₁,h₂,h]

def ret (K : F2) : D := meanPair (Function.surjInv pairF_surj K)
lemma ret_pairF (z : D×D) : ret (pairF z)=meanPair z := by
  apply pair_fiber_mean
  exact Function.rightInverse_surjInv pairF_surj _
lemma ret_comp : ret ∘ pairF=meanPair := funext ret_pairF
lemma ret_cont : Continuous ret := pairF_quot.continuous_iff.mpr (ret_comp.symm ▸ mean_cont)
lemma ret_open : IsOpenMap ret := by
  intro U hU
  have H : ret '' U = meanPair '' (pairF ⁻¹' U) := by
    ext x; constructor
    · rintro ⟨K,hK,rfl⟩
      obtain ⟨z,rfl⟩ := pairF_surj K
      exact ⟨z,hK,(ret_pairF z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨pairF z,hz,ret_pairF z⟩
  rw [H]
  exact mean_open _ (hU.preimage pairF_cont)

def singletonF (x : D) : F2 := pairF (x,x)
lemma singletonF_cont : Continuous singletonF := pairF_cont.comp (continuous_id.prodMk continuous_id)
lemma singletonF_coe (x : D) : ((singletonF x).1 : Set D)={x} := by simp [singletonF,pairF,pairC_coe]
lemma singletonF_ret (x : D) : ret (singletonF x)=x := by
  simp [singletonF,ret_pairF,meanPair,mean_self]
lemma singletonF_inj : Function.Injective singletonF := fun x y H=>by
  simpa only [singletonF_ret] using congrArg ret H
lemma singletonF_embedding : IsEmbedding singletonF :=
  (singletonF_cont.isClosedEmbedding singletonF_inj).isEmbedding
lemma retract_on_F2 : Continuous (singletonF ∘ ret) ∧
    ∀ x : D, (singletonF ∘ ret) (singletonF x)=singletonF x :=
  ⟨singletonF_cont.comp ret_cont,fun x=>congrArg singletonF (singletonF_ret x)⟩

#print axioms F2_iff_encard
#print axioms ret
#print axioms ret_open
#print axioms singletonF_embedding
end
end ISMean
