import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.GroupTheory.FreeGroup.Basic
open TopologicalSpace Set
namespace AVM
section
variable {X : Type*} [t : TopologicalSpace X]
noncomputable def markovGT (X : Type*) [TopologicalSpace X] : GroupTopology (FreeGroup X) :=
  GroupTopology.coinduced FreeGroup.of
noncomputable section
local instance tFG : TopologicalSpace (FreeGroup X) := (markovGT X).toTopologicalSpace
local instance gFG : IsTopologicalGroup (FreeGroup X) := (markovGT X).toIsTopologicalGroup
theorem markov_of : Continuous (FreeGroup.of : X → FreeGroup X) :=
  GroupTopology.coinduced_continuous _
variable {G : Type*} [Group G] [tg : TopologicalSpace G] [IsTopologicalGroup G]
theorem markov_hom (f : FreeGroup X →* G) (h : Continuous (fun x => f (FreeGroup.of x))) :
    Continuous f := by
  let B : GroupTopology (FreeGroup X) := ⟨induced f tg, topologicalGroup_induced f⟩
  apply continuous_iff_le_induced.mpr
  change markovGT X ≤ B
  unfold markovGT GroupTopology.coinduced
  apply sInf_le
  change TopologicalSpace.coinduced FreeGroup.of t ≤ induced f tg
  exact continuous_iff_coinduced_le.mp (continuous_induced_rng.mpr h)
theorem markov_lift {g : X → G} (hg : Continuous g) : Continuous (FreeGroup.lift g) := by
  apply markov_hom
  simp only [FreeGroup.lift_apply_of]; exact hg
theorem universal {g : X → G} (hg : Continuous g) :
    ∃! f : FreeGroup X →* G, Continuous f ∧ ∀ x, f (FreeGroup.of x) = g x := by
  refine ⟨FreeGroup.lift g, ⟨markov_lift hg,fun _ => FreeGroup.lift_apply_of (f:=g)⟩,?_⟩
  exact fun f hf => FreeGroup.ext_hom _ _ fun x => (hf.2 x).trans (FreeGroup.lift_apply_of (f:=g)).symm
theorem markov_t2 [T2Space G]
    (sep : ∀ a b : FreeGroup X, a ≠ b → ∃ g : X → G, Continuous g ∧
       FreeGroup.lift g a ≠ FreeGroup.lift g b) : T2Space (FreeGroup X) := by
  constructor
  intro a b hab
  obtain ⟨g,hg,hne⟩ := sep a b hab
  obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation hne
  have h := markov_lift hg
  exact ⟨_,_,hU.preimage h,hV.preimage h,ha,hb,hd.preimage _⟩
end
end
end AVM
