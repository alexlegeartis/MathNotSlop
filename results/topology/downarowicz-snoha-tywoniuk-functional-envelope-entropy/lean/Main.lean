import EntropyBridge
import Layers
import Growth
open Set Filter Function TopologicalSpace Dynamics
open scoped Topology
namespace DST
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

theorem entropy_infinite_of_traces (T : C(X,X)) (hT : ¬UEq (T : X→X))
    (htrace : ∀ m : ℕ,Nonempty (Trace m X)) :
    entropy (envelope T)=⊤ ∧
      ∃ K : Set C(X,X),IsCompact K ∧ K.Nonempty ∧
        (∀ f∈K,IsLocallyConstant (f : X→X)) ∧ entropyOn (envelope T) K=⊤ := by
  obtain ⟨K,ε,n,hKC,hKn,hε,hLC,hn,hp,hspikes⟩ := compact_spikes T hT htrace
  have H := growth_top_of_sep_spikes (envelope T) K ε n hn hp hspikes
  have hle : growth (envelope T) K ε≤entropyOn (envelope T) K :=
    le_iSup₂ (f:=fun r (_:0<r)=>growth (envelope T) K r) ε hε
  rw [H] at hle
  have hKtop : entropyOn (envelope T) K=⊤ := top_le_iff.mp hle
  have hle' : entropyOn (envelope T) K≤entropy (envelope T) :=
    le_iSup_of_le K (le_iSup₂ (f:=fun (_:IsCompact K) (_:K.Nonempty)=>entropyOn (envelope T) K) hKC hKn)
  rw [hKtop] at hle'
  exact ⟨top_le_iff.mp hle',⟨K,hKC,hKn,hLC,hKtop⟩⟩

theorem entropy_infinite_of_components (T : C(X,X)) (hT : ¬UEq (T : X→X))
    (hI : Infinite (Set.range (connectedComponent : X→Set X))) :
    entropy (envelope T)=⊤ :=
  (entropy_infinite_of_traces T hT (trace_of_components hI)).1


/-- Arbitrarily many nonempty disjoint clopen cells, and hence arbitrarily
large finite clopen partitions, suffice for the infinite branch. -/
theorem entropy_infinite_of_clopen_cells (T : C(X,X)) (hT : ¬UEq (T : X→X))
    (hC : ∀ m : ℕ, ∃ U : Fin m→Set X,
      (∀ i,IsClopen (U i)) ∧ (∀ i,(U i).Nonempty) ∧
      Pairwise fun i j=>Disjoint (U i) (U j)) : entropy (envelope T)=⊤ := by
  apply (entropy_infinite_of_traces T hT ?_).1
  intro m
  obtain ⟨U,hC,hN,hD⟩ := hC m
  exact trace_of_disjoint_clopens m U hC hN hD

lemma uniform_metric_exact (f g : C(X,X)) : dist f g=⨆ x,dist (f x) (g x) :=
  ContinuousMap.dist_eq_iSup

/-- Literal DST Question 1, all continuous selfmaps on nonempty compact
zero-dimensional metric spaces, with actual uniform metric. -/
theorem question1 (T : C(X,X)) (hZ : IsTopologicalBasis {s : Set X | IsClopen s}) :
    (UEq (T : X→X) → entropy (envelope T)=0) ∧
    (¬UEq (T : X→X) → entropy (envelope T)=⊤) := by
  letI : Nonempty C(X,X) := ⟨T⟩
  refine ⟨fun h=>entropy_zero_of_eqc _ (envelope_eqc T h),fun h=>?_⟩
  exact entropy_infinite_of_components T h
    (infinite_components_of_zero_dimensional hZ (not_eqc_infinite T h))

theorem entropy_zero_iff (T : C(X,X)) (hZ : IsTopologicalBasis {s : Set X | IsClopen s}) :
    entropy (envelope T)=0 ↔ Equicontinuous (fun j : ℕ=>(T : X→X)^[j]) := by
  rw [← UEq_equicont]
  constructor
  · intro H
    by_contra hn
    have h := (question1 T hZ).2 hn
    rw [H] at h
    exact (show (0:EReal)≠⊤ by simp) h
  · exact (question1 T hZ).1

theorem dichotomy (T : C(X,X)) (hZ : IsTopologicalBasis {s : Set X | IsClopen s}) :
    entropy (envelope T)=0 ∨ entropy (envelope T)=⊤ := by
  by_cases h : UEq (T : X→X)
  · exact Or.inl ((question1 T hZ).1 h)
  · exact Or.inr ((question1 T hZ).2 h)

theorem compact_local_infinite_entropy (T : C(X,X))
    (hZ : IsTopologicalBasis {s : Set X | IsClopen s})
    (hT : ¬Equicontinuous (fun j : ℕ=>(T : X→X)^[j])) :
    ∃ K : Set C(X,X),IsCompact K ∧ K.Nonempty ∧
      (∀ f∈K,IsLocallyConstant (f : X→X)) ∧ entropyOn (envelope T) K=⊤ := by
  have h : ¬UEq (T : X→X) := fun H=>hT ((UEq_equicont _).mp H)
  exact (entropy_infinite_of_traces T h (trace_of_components
    (infinite_components_of_zero_dimensional hZ (not_eqc_infinite T h)))).2


/-- For compact metric spaces the standard totally disconnected
formulation of zero-dimensionality gives the same conclusion. -/
theorem question1_totallyDisconnected [TotallyDisconnectedSpace X] (T : C(X,X)) :
    entropy (envelope T)=0 ↔ Equicontinuous (fun j : ℕ=>(T : X→X)^[j]) :=
  entropy_zero_iff T isTopologicalBasis_isClopen

theorem components_dichotomy (T : C(X,X))
    (hI : Infinite (Set.range (connectedComponent : X→Set X))) :
    (Equicontinuous (fun j : ℕ=>(T : X→X)^[j]) → entropy (envelope T)=0) ∧
    (¬Equicontinuous (fun j : ℕ=>(T : X→X)^[j]) → entropy (envelope T)=⊤) := by
  letI : Nonempty C(X,X) := ⟨T⟩
  refine ⟨fun h=>entropy_zero_of_eqc _ (envelope_eqc T ((UEq_equicont _).mpr h)),fun h=>?_⟩
  exact entropy_infinite_of_components T (fun H=>h ((UEq_equicont _).mp H)) hI

#print axioms components_dichotomy
#print axioms question1_totallyDisconnected
#print axioms entropy_infinite_of_clopen_cells
#print axioms uniform_metric_exact
#print axioms entropyOn_right_limit
#print axioms separated_finite
#print axioms question1
#print axioms entropy_zero_iff
#print axioms dichotomy
#print axioms compact_local_infinite_entropy
#print axioms entropy_infinite_of_components
#print axioms entropyOn_eq_cover
#print axioms sepMax_attained
end
end DST
