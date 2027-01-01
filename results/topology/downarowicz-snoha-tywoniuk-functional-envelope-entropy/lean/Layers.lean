import ClopenTrace
import NonEqui
import FiniteLayers
import Entropy
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Fintype.BigOperators
open Set Filter Function TopologicalSpace
open scoped Topology Classical
namespace DST
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {m : ℕ}

lemma binaryMap_locallyConstant (τ : Trace m X) (a b : X) (ω : Fin m→Bool) :
    IsLocallyConstant (binaryMap τ a b ω : X→X) := by
  intro V
  have H : (binaryMap τ a b ω) ⁻¹' V =
      (if b∈V then selected τ ω else ∅) ∪
      (if a∈V then (selected τ ω)ᶜ else ∅) := by
    ext x
    change (if x∈selected τ ω then b else a)∈V ↔ _
    by_cases h : x∈selected τ ω <;> by_cases ha : a∈V <;> by_cases hb : b∈V <;> simp [h,ha,hb]
  rw [H]
  apply IsOpen.union
  · split_ifs <;> first | exact (selected_clopen τ ω).isOpen | exact isOpen_empty
  · split_ifs <;> first | exact (selected_clopen τ ω).compl.isOpen | exact isOpen_empty

def layer (τ : Trace m X) (a b : X) (hab : a≠b) : Finset C(X,X) :=
  Finset.univ.map ⟨binaryMap τ a b,binaryMap_inj τ hab⟩
lemma layer_card (τ : Trace m X) (a b : X) (hab : a≠b) :
    (layer τ a b hab).card=2^m := by
  simp [layer,Fintype.card_fun]
lemma layer_repr (τ : Trace m X) (a b : X) (hab : a≠b) {f : C(X,X)}
    (hf : f∈layer τ a b hab) : ∃ ω, binaryMap τ a b ω=f := by
  obtain ⟨ω,_,hω⟩ := Finset.mem_map.mp hf
  exact ⟨ω,hω⟩

lemma layer_separated (T : C(X,X)) (τ : Trace m X) (a b : X) (hab : a≠b)
    (ε : ℝ) (j : ℕ) (H : ε<dist ((T : X→X)^[j] a) ((T : X→X)^[j] b)) :
    Separated (envelope T) (j+1) ε (layer τ a b hab) := by
  intro f hf g hg hfg
  obtain ⟨ω,rfl⟩ := layer_repr τ a b hab hf
  obtain ⟨η,rfl⟩ := layer_repr τ a b hab hg
  have hne : ω≠η := by
    rintro rfl; exact hfg rfl
  obtain ⟨i,hi⟩ : ∃ i,ω i≠η i := by
    by_contra! h
    exact hne (funext h)
  refine ⟨j,Nat.lt_succ_self j,?_⟩
  apply lt_of_lt_of_le _ (ContinuousMap.dist_apply_le_dist (τ.p i))
  rw [iterate_envelope,iterate_envelope,binaryMap_at,binaryMap_at]
  cases hω : ω i <;> cases hη : η i <;> simp [hω,hη] at hi ⊢
  · exact H
  · rwa [dist_comm]

/-- Compact family of locally constant maps. At time n(k) it contains
a binary layer of size 2^(k*n(k)), separated at one fixed positive scale. -/
lemma compact_spikes (T : C(X,X)) (hT : ¬UEq (T : X→X))
    (htrace : ∀ m : ℕ,Nonempty (Trace m X)) :
    ∃ (K : Set C(X,X)) (ε : ℝ) (n : ℕ→ℕ),
      IsCompact K ∧ K.Nonempty ∧ 0<ε ∧
      (∀ f∈K,IsLocallyConstant (f : X→X)) ∧
      (∀ k,k≤n k) ∧ (∀ k,0<n k) ∧
      (∀ k,(2^(k*n k):ℕ∞)≤sepMax (envelope T) K (n k) ε) := by
  obtain ⟨ε,a,b,j,x,hε,ha,hb,hj,hsep⟩ := common_limit_witness T hT
  let n : ℕ→ℕ := fun k=>j k+1
  let m : ℕ→ℕ := fun k=>k*n k
  let τ : (k : ℕ)→Trace (m k) X := fun k=>Classical.choice (htrace (m k))
  have hab (k : ℕ) : a k≠b k := by
    intro he
    have H := hsep k
    rw [he,dist_self] at H
    linarith
  let L : ℕ→Finset C(X,X) := fun k=>layer (τ k) (a k) (b k) (hab k)
  let c : C(X,X) := ContinuousMap.const X x
  let K : Set C(X,X) := insert c (⋃ k,(L k : Set C(X,X)))
  have hKC : IsCompact K := by
    apply finite_layers_compact c _ (fun k=> (L k).finite_toSet)
    intro V hV hc
    obtain ⟨δ,hδ,HV⟩ := Metric.isOpen_iff.mp hV c hc
    have ha' := Metric.tendsto_nhds.mp ha δ hδ
    have hb' := Metric.tendsto_nhds.mp hb δ hδ
    filter_upwards [ha',hb'] with k haK hbK
    intro f hf
    obtain ⟨ω,rfl⟩ := layer_repr (τ k) (a k) (b k) (hab k) hf
    apply HV
    exact (binaryMap_close (τ k) (a k) (b k) x ω).trans_lt (max_lt haK hbK)
  refine ⟨K,ε,n,hKC,⟨c,mem_insert _ _⟩,hε,?_,?_,?_,?_⟩
  · intro f hf
    rcases hf with rfl|hf
    · exact IsLocallyConstant.const _
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hf
      obtain ⟨ω,rfl⟩ := layer_repr (τ k) (a k) (b k) (hab k) hk
      exact binaryMap_locallyConstant _ _ _ _
  · intro k; exact (hj k).trans (Nat.le_succ _)
  · intro k; exact Nat.zero_lt_succ _
  · intro k
    have hsub : (↑(L k):Set C(X,X))⊆K :=
      fun f hf=>Or.inr (mem_iUnion.mpr ⟨k,hf⟩)
    have H := card_le_sepMax (envelope T) hsub
      (layer_separated T (τ k) (a k) (b k) (hab k) ε (j k) (hsep k))
    rw [show (L k).card=2^(m k) from layer_card _ _ _ _,Nat.cast_pow,Nat.cast_ofNat] at H
    exact H

#print axioms compact_spikes
#print axioms layer_separated
end
end DST
