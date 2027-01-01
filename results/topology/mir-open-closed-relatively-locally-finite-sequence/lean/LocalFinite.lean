import Hausdorff
import Mathlib.Topology.Closure
import Mathlib.Topology.Bases

namespace Mir
open Set Filter Topology

def FinitelyLocated {α : Type*} [TopologicalSpace α] (U : Set α) : Prop :=
  ∀ C : Set α, C⊆U → IsClosed C → C.Finite

def RelLocFinite (α : Type*) [TopologicalSpace α] : Prop :=
  ∀ x : α, ∃ U : Set α, U∈𝓝 x ∧ FinitelyLocated U

theorem closure_of_filter (p : P) (T : Set D) (hT : T∈p.val) :
    (Sum.inr p : X)∈closure (Sum.inl '' T) := by
  rw [mem_closure_iff]
  intro U hU hp
  obtain ⟨A,N,L,hA,hL,hsub⟩ := open_basis hU p hp
  obtain ⟨d,hdA,hdT⟩ := Ultrafilter.nonempty_of_mem (inter_mem hA.1 hT)
  exact ⟨Sum.inl d,hsub (inl_basic.mpr (Or.inl hdA)),⟨d,hdT,rfl⟩⟩

theorem in_closed_of_filter (C : Set X) (hC : IsClosed C) (p : P)
    (h : (Sum.inl ⁻¹' C : Set D)∈p.val) : (Sum.inr p : X)∈C := by
  apply closure_minimal (s:=Sum.inl '' (Sum.inl ⁻¹' C : Set D)) ?_ hC
    (closure_of_filter p _ h)
  exact image_preimage_subset _ _

theorem outside_accumulation (T : Set D) (hT : T.Infinite) :
    ∃ p q : P,p≠q ∧ (Sum.inr p : X)∈closure (Sum.inl '' T) ∧
      (Sum.inr q : X)∈closure (Sum.inl '' T) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := two_selected T hT
  exact ⟨p,q,hpq,closure_of_filter p T hp,closure_of_filter q T hq⟩

theorem basic_finitelyLocated (p : P) (A : Set D) (N : ℕ) (L : List (Set D)) :
    FinitelyLocated (Basic p A N L) := by
  intro C hCsub hCclosed
  by_contra hC
  have hi : (Sum.inr ⁻¹' C : Set P).Finite :=
    (finite_singleton p).subset (fun q hq ↦ inr_basic.mp (hCsub hq))
  have hT : (Sum.inl ⁻¹' C : Set D).Infinite := by
    intro hT
    exact hC (finite_preimage_inl_and_inr.mp ⟨hT,hi⟩)
  obtain ⟨q,r,hqr,hq,hr⟩ := two_selected _ hT
  have hq' := inr_basic.mp (hCsub (in_closed_of_filter C hCclosed q hq))
  have hr' := inr_basic.mp (hCsub (in_closed_of_filter C hCclosed r hr))
  exact hqr (hq'.trans hr'.symm)

theorem closed_discrete_finite (C : Set X) (hC : IsClosed C)
    (hmiss : ∀ p : P, (Sum.inr p : X)∉C) : C.Finite := by
  have hi : (Sum.inr ⁻¹' C : Set P).Finite := finite_empty.subset (fun p hp ↦ False.elim (hmiss p hp))
  have hT : (Sum.inl ⁻¹' C : Set D).Finite := by
    by_contra hT
    obtain ⟨q,r,hqr,hq,hr⟩ := two_selected _ hT
    exact hmiss q (in_closed_of_filter C hC q hq)
  exact finite_preimage_inl_and_inr.mp ⟨hT,hi⟩

theorem domain_RLF : RelLocFinite X := by
  intro x
  cases x with
  | inl d =>
    refine ⟨{Sum.inl d},(isolated d).mem_nhds (mem_singleton _),?_⟩
    intro C hC _
    exact (finite_singleton _).subset hC
  | inr p =>
    refine ⟨Basic p (core p) 0 [],
      (basic_open p (core p) 0 [] (core_valid p) good_nil).mem_nhds (inr_basic.mpr rfl),
      basic_finitelyLocated p (core p) 0 []⟩

theorem dense_D : Dense (range (Sum.inl : D→X)) := by
  intro x
  cases x with
  | inl d => exact subset_closure ⟨d,rfl⟩
  | inr p =>
    have H := closure_of_filter p univ univ_mem
    simpa only [image_univ] using H

instance domainSeparable : TopologicalSpace.SeparableSpace X :=
  ⟨range (Sum.inl : D→X),countable_range _,dense_D⟩

end Mir
