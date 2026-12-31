import Orbit
import Retract
import Model
import Fiber

noncomputable section
namespace BCZ

/-- Banakh–Cauty–Zarichnyi (2007), Question 1063.
The nonempty finite Gromov–Hausdorff space is homeomorphic to the
finite-support subspace of real ℓ². Haver's theorem and Mogilski's
recognition theorem are the explicit, previously established inputs.
All hypotheses of these two general theorems are constructed above. -/
theorem bcz_question1063 (hHaver:HaverPrior) (hMogilski:MogilskiPrior) :
    Nonempty (GH ≃ₜ SigmaHilbert) := by
  have E := GH_exhaust stratum_fd
  have A := GH_AR_of_ANR (hHaver GH E GH_locally_contractible)
  exact hMogilski GH GH_separable E A GH_strongUniversal
    (fun C hC _=>GH_strongZ C hC)

/-- The same conclusion for any presentation of finite GH space with
the classical half-minimum-distortion correspondence distance formula. -/
theorem bcz_question1063_standard_model {Z:Type} [MetricSpace Z]
    (f:Code→Z) (hs:Function.Surjective f)
    (hd:∀ X Y,dist (f X) (f Y)=rawGH X Y)
    (hHaver:HaverPrior) (hMogilski:MogilskiPrior) :
    Nonempty (Z ≃ₜ SigmaHilbert) := by
  obtain ⟨e⟩ := actual_model f hs hd
  obtain ⟨h⟩ := bcz_question1063 hHaver hMogilski
  exact ⟨e.toHomeomorph.symm.trans h⟩

#print axioms rawGH_triangle
#print axioms mkGH_equiv_iff
#print axioms separating_rep
#print axioms actual_model
#print axioms arbitrarily_small_contractible_balls
#print axioms stratum_fd
#print axioms strata_exhaust
#print axioms compact_packing_bound
#print axioms paint_continuous
#print axioms strongZ
#print axioms recover_marker
#print axioms relative_universality
#print axioms GH_AR_of_ANR
#print axioms GH_strongUniversal
#print axioms bcz_question1063
#print axioms bcz_question1063_standard_model

end BCZ
