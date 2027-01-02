import FixedPoints
import Facets
open Set
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Version 1, all continuous isometry-equivariant center functions. -/
theorem version1 {v : I→V} (hv : AffineIndependent ℝ v) :
    (∀ C : (I→V)→V,IsoCenter C → C v=bary v) ↔ Equifacetal v :=
  (unique_transitive hv).trans (equi_iff_trans v).symm
/-- Version 2, one explicit finite family independent of the simplex. -/
theorem version2 :
    ∃ C : Option (Test I)→(I→V)→V,
      (∀ a,Center (C a)) ∧ ∀ v,AffineIndependent ℝ v →
        (Equifacetal v ↔ ∀ a,C a v=C none v) := by
  refine ⟨family,family_center,?_⟩
  intro v hv
  exact (equi_iff_trans v).trans (finite_family_transitive hv).symm
/-- Every symmetry-fixed point of the actual affine span is attained by a globally defined
continuous center, with even similarity equivariance. -/
theorem fixed_point_characterization {v : I→V} (hv : AffineIndependent ℝ v) {p : V} :
    (∃ C : (I→V)→V, Center C ∧ C v=p) ↔
      p∈affineSpan ℝ (range v) ∧ Fixed v p := by
  constructor
  · rintro ⟨C,hC,rfl⟩; exact iso_fixed (center_iso hC) hv
  · rintro ⟨hs,hf⟩; exact realize_fixed hv hs hf
end
end Edmonds
