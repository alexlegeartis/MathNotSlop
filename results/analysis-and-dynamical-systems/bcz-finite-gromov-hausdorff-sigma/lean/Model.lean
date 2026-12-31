import GH
import Mathlib.Topology.MetricSpace.Isometry
noncomputable section
open Set Function
namespace BCZ

-- Uniqueness of the correspondence-metric model. Any standard presentation
-- of the nonempty finite GH space, with the classical correspondence
-- distance formula on finite arrays, is isometric to this quotient.
theorem actual_model {Z:Type} [MetricSpace Z] (f:Code→Z)
    (hs:Surjective f) (hd:∀ X Y,dist (f X) (f Y)=rawGH X Y) :
    Nonempty (GH ≃ᵢ Z) := by
  let g := fun x:GH=>f (Rep x)
  have hg (x y:GH) : dist (g x) (g y)=dist x y := by
    change dist (f (Rep x)) (f (Rep y))=dist x y
    rw [hd,← mkGH_dist,mkGH_Rep,mkGH_Rep]
  have hi : Isometry g := isometry_iff_dist_eq.mpr hg
  have hsurj : Surjective g := by
    intro z
    obtain ⟨X,rfl⟩ := hs z
    refine ⟨mkGH X,?_⟩
    apply eq_of_dist_eq_zero
    change dist (f (Rep (mkGH X))) (f X)=0
    rw [hd,← mkGH_dist,mkGH_Rep,dist_self]
  exact ⟨⟨Equiv.ofBijective g ⟨hi.injective,hsurj⟩,hi⟩⟩

end BCZ
