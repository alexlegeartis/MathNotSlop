import Bump
import Taylor
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The source target cw(L) allows every positive width. The stronger
fixed-width conclusion implies this literal version. -/
def OpenAtPlaneAny (L : Submodule ℝ E) {d : ℝ} (A : WB E d) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ (d' : ℝ), 0<d' →
    ∀ C : WB L d', hausdorffDist C.K (planeProject L A).K<δ →
      ∃ B : WB E d, (planeProject L B).K=C.K ∧ hausdorffDist B.K A.K<ε

lemma openAtPlaneAny_imp (L : Submodule ℝ E) {d : ℝ} (hd : 0<d)
    {A : WB E d} (h : OpenAtPlaneAny L A) : OpenAtPlane L A := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  exact ⟨δ,hδ,hh d hd⟩

/-- Bazylevych Q2, both literal target and stronger fixed-width target,
all n>m≥2 and positive fixed d, with actual orthogonal projection and
Hausdorff metric. Exactly three independently classical typed inputs:
smooth positive-curvature fixed-width approximation, Euclidean diameter
completion, and density of planar finite-pinching bodies. -/
theorem bazylevych_question2
    (L : Submodule ℝ E)
    (PS : SmoothDensityPrior (Full L Lᗮ))
    (PD : CompletionPrior L) (PR : ReuleauxPrior L)
    (hm : 2≤Module.finrank ℝ L) (hn : Module.finrank ℝ L<Module.finrank ℝ E)
    {d : ℝ} (hd : 0<d) :
    ∀ A0 : WB E d, ∀ ε>0, ∃ A : WB E d, hausdorffDist A.K A0.K<ε ∧
      ¬OpenAtPlane L A ∧ ¬OpenAtPlaneAny L A := by
  intro A0 ε hε
  obtain ⟨A,hA,hN⟩ := bazylevych_full L PS taylorPrior bumpPrior PD PR hm hn hd A0 ε hε
  exact ⟨A,hA,hN,fun h=>hN (openAtPlaneAny_imp L hd h)⟩

end Baz
