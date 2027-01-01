import Envelope
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
open Set Filter Function TopologicalSpace
open scoped Topology Classical
namespace DST
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- Independently selectable clopen traces on finitely many distinct
connected components; disjointification is unnecessary for the construction. -/
structure Trace (m : ℕ) (X : Type*) [TopologicalSpace X] where
  p : Fin m→X
  U : Fin m→Set X
  clopen : ∀ i, IsClopen (U i)
  trace : ∀ i j,p i∈U j ↔ i=j


/-- Disjoint nonempty clopen cells (in particular a partition) supply
a trace family with no additional assumption on their union. -/
lemma trace_of_disjoint_clopens (m : ℕ) (U : Fin m→Set X)
    (hC : ∀ i,IsClopen (U i)) (hN : ∀ i,(U i).Nonempty)
    (hD : Pairwise fun i j=>Disjoint (U i) (U j)) : Nonempty (Trace m X) := by
  choose p hp using hN
  refine ⟨⟨p,U,hC,?_⟩⟩
  intro i j
  constructor
  · intro h
    by_contra hn
    exact (Set.disjoint_left.mp (hD hn)) (hp i) h
  · rintro rfl
    exact hp i

lemma exists_clopen_sep (x y : X) (hxy : connectedComponent x≠connectedComponent y) :
    ∃ U : Set X, IsClopen U ∧ x∈U ∧ y∉U := by
  have H : y∉connectedComponent x := fun hy=>hxy (connectedComponent_eq hy)
  rw [connectedComponent_eq_iInter_isClopen] at H
  simp only [Set.mem_iInter,not_forall] at H
  obtain ⟨U,hU⟩ := H
  exact ⟨U.1,U.2.1,U.2.2,hU⟩

lemma trace_of_components (h : Infinite (Set.range (connectedComponent : X→Set X))) (m : ℕ) :
    Nonempty (Trace m X) := by
  letI : Infinite (Set.range (connectedComponent : X→Set X)) := h
  let e := Infinite.natEmbedding (Set.range (connectedComponent : X→Set X))
  let p : Fin m→X := fun i=>Classical.choose (e i.val).2
  have hp (i : Fin m) : connectedComponent (p i)=(e i.val).1 := Classical.choose_spec (e i.val).2
  have hdistinct {i j : Fin m} (hne : i≠j) : connectedComponent (p i)≠connectedComponent (p j) := by
    intro he
    apply hne
    apply Fin.ext
    apply e.injective
    exact Subtype.ext ((hp i).symm.trans (he.trans (hp j)))
  have H (i j : Fin m) : ∃ U : Set X,IsClopen U ∧ p i∈U ∧ (i≠j → p j∉U) := by
    by_cases h : i=j
    · exact ⟨univ,isClopen_univ,mem_univ _,fun hne=>False.elim (hne h)⟩
    · obtain ⟨U,hU,hi,hj⟩ := exists_clopen_sep (p i) (p j) (hdistinct h)
      exact ⟨U,hU,hi,fun _=>hj⟩
  choose U hU hpU hxU using H
  let V : Fin m→Set X := fun i=>⋂ j,U i j
  refine ⟨⟨p,V,fun i=>isClopen_iInter_of_finite (hU i),?_⟩⟩
  intro i j
  constructor
  · intro hm
    by_contra hn
    exact (hxU j i (Ne.symm hn)) (mem_iInter.mp hm i)
  · rintro rfl
    exact mem_iInter.mpr (hpU i)

lemma infinite_components_of_zero_dimensional
    (hB : IsTopologicalBasis {s : Set X | IsClopen s}) (hI : Infinite X) :
    Infinite (Set.range (connectedComponent : X→Set X)) := by
  letI : Infinite X := hI
  letI : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hB
  have H (x : X) : connectedComponent x={x} :=
    totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance x
  let f : X→Set.range (connectedComponent : X→Set X) := fun x=>⟨connectedComponent x,mem_range_self x⟩
  apply Infinite.of_injective f
  intro x y he
  have hs : connectedComponent x=connectedComponent y := congrArg Subtype.val he
  rw [H x,H y] at hs
  exact singleton_injective hs

variable {m : ℕ}

/-- Union of clopen traces whose bit is 1. -/
def selected (τ : Trace m X) (ω : Fin m→Bool) : Set X :=
  ⋃ i,if ω i then τ.U i else ∅
lemma selected_clopen (τ : Trace m X) (ω : Fin m→Bool) : IsClopen (selected τ ω) := by
  apply isClopen_iUnion_of_finite
  intro i
  split_ifs <;> first | exact τ.clopen i | exact isClopen_empty
lemma selected_at (τ : Trace m X) (ω : Fin m→Bool) (i : Fin m) :
    τ.p i∈selected τ ω ↔ ω i=true := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hω : ω j=true
    · simp [hω] at hj
      have hij := (τ.trace i j).mp hj
      simpa [hij] using hω
    · simp [hω] at hj
  · intro h
    exact mem_iUnion.mpr ⟨i,by simp [h,(τ.trace i i).mpr rfl]⟩

def binaryMap (τ : Trace m X) (a b : X) (ω : Fin m→Bool) : C(X,X) :=
  ⟨fun x=>if x∈selected τ ω then b else a,
    Continuous.if (p:=fun x=>x∈selected τ ω) (f:=fun _=>b) (g:=fun _=>a) (by
      change ∀ x∈frontier (selected τ ω),b=a
      rw [(selected_clopen τ ω).frontier_eq]; simp) continuous_const continuous_const⟩
lemma binaryMap_at (τ : Trace m X) (a b : X) (ω : Fin m→Bool) (i : Fin m) :
    binaryMap τ a b ω (τ.p i)=if ω i then b else a := by
  change (if τ.p i∈selected τ ω then b else a)=_
  rw [selected_at]
  cases h : ω i <;> simp [h]
lemma binaryMap_inj (τ : Trace m X) {a b : X} (hab : a≠b) :
    Function.Injective (binaryMap τ a b) := by
  intro ω η h
  funext i
  have H := congrArg (fun f : C(X,X)=>f (τ.p i)) h
  rw [binaryMap_at,binaryMap_at] at H
  cases hω : ω i <;> cases hη : η i <;> simp [hω,hη,hab,Ne.symm hab] at H ⊢
lemma binaryMap_close (τ : Trace m X) (a b c : X) (ω : Fin m→Bool) :
    dist (binaryMap τ a b ω) (ContinuousMap.const X c)≤max (dist a c) (dist b c) := by
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  change dist (if x∈selected τ ω then b else a) c≤_
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

#print axioms trace_of_disjoint_clopens
#print axioms trace_of_components
#print axioms infinite_components_of_zero_dimensional
#print axioms binaryMap_inj
end
end DST
