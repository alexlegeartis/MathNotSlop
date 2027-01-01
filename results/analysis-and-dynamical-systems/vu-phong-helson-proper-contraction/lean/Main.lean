import Realize
import Assemble
import GroupBridge
open Filter Topology Set NormedSpace TopologicalSpace MeasureTheory
namespace Helson
noncomputable section
lemma counterexample (K0 : Korner) (D : C0Dual) (K : KreinInput) (F : DFJPInput) (R : LocalReciprocal) (N : HelsonNull) :
    Nonempty Counterexample := by
  obtain ⟨E,hE,g,hg,hgs⟩ := K0
  let z : ZSpace E := ⟨g,hgs⟩
  have hz : z≠0 := by intro h; exact hg (congrArg Subtype.val h)
  obtain ⟨I⟩ := orbitW_interp D K F z
  let M := realization z I
  have hr := I.reflexive
  let G := groupData M hr
  letI : SeparableSpace (NewSpace M) := (e M).surjective.denseRange.separableSpace (e M).continuous
  obtain ⟨y,hy⟩ := realization_nonzero z I hz
  have hey : e M y≠0 := fun h=>hy ((e M).injective (h.trans (map_zero _).symm))
  exact assemble G ⟨e M y,hey⟩ E hE (M.S 1).toLinearIsometry.toContinuousLinearMap (e M) (U_e M 1) (spectrum_sub M R hE.1 hE.2.1) N
end
end Helson
#print axioms Helson.counterexample
#print axioms Helson.invertible
#print axioms Helson.cni_adjoint
#print axioms Helson.nondecay
#print axioms Helson.nondecay_adjoint
#print axioms Helson.boundary_full
#print axioms Helson.boundary_helson
#print axioms Helson.boundary_null
#print axioms Helson.not_strongly_stable
