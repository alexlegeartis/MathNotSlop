import Base
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
open Set Topology TopologicalSpace
namespace FGP
variable {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
  {f : K → K} {F : Z → Z} {i : K → Z}
lemma external_inj (h : Literal f F i) (s : Strong F i)
    {x y : Z} (hx : x ∉ range i) (e : F x = F y) : x = y := by
  have hy : y ∉ range i := fun m => h.2.2.2.2.2.1 hx (e.symm ▸ h.2.2.2.1 m)
  obtain ⟨g,hg⟩ := s.2.2.2
  have eq : g ⟨x,hx⟩ = g ⟨y,hy⟩ := Subtype.ext ((hg ⟨x,hx⟩).trans (e.trans (hg ⟨y,hy⟩).symm))
  exact congrArg Subtype.val (g.injective eq)
lemma homeo_extension [CompactSpace Z] [T2Space Z] (h : Literal f F i)
    (s : Strong F i) (hf : Function.Injective f) : ∃ g : Z ≃ₜ Z, ⇑g = F := by
  have inj : Function.Injective F := by
    intro x y e
    by_cases hx : x ∈ range i
    · by_cases hy : y ∈ range i
      · obtain ⟨u,rfl⟩ := hx
        obtain ⟨v,rfl⟩ := hy
        rw [h.2.2.1, h.2.2.1] at e
        exact congrArg i (hf (h.2.1.injective e))
      · exact (external_inj h s hy e.symm).symm
    · exact external_inj h s hx e
  let g : Z ≃ Z := Equiv.ofBijective F ⟨inj,s.1⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := g) h.1,rfl⟩
lemma unique_external (h : Literal f F i) (s : Strong F i)
    (z : Z) (hz : z ∉ range i) : ∃! u : ℤ → Z, FullOrbit F u ∧ u 0 = z := by
  obtain ⟨g,hg⟩ := s.2.2.2
  let e : Equiv.Perm ↥((range i)ᶜ) := g.toEquiv
  let x : ↥((range i)ᶜ) := ⟨z,hz⟩
  let u : ℤ → Z := fun j => ((e ^ j) x).val
  have hu : FullOrbit F u := by
    intro j
    unfold u
    rw [add_comm j, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (hg _).symm
  have h0 : u 0 = z := by simp [u,x]
  refine ⟨u,⟨hu,h0⟩,?_⟩
  rintro v ⟨hv,hv0⟩
  funext j
  induction j using Int.induction_on with
  | zero => exact hv0.trans h0.symm
  | succ n ih => rw [← hv _,← hu _,ih]
  | pred n ih =>
    symm
    apply external_inj h s ((e ^ (-(n:ℤ)-1)) x).property
    rw [hu _,hv _,sub_add_cancel,ih]
end FGP
