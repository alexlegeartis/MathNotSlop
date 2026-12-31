import Relative
open Set Filter Function Submodule Metric Bornology TopologicalSpace
open scoped Pointwise Topology
namespace Fonf
noncomputable section

def FonfWitness (M : Submodule ℝ H2) (W : Set M) : Prop :=
  W.Nonempty ∧ IsClosed W ∧ IsBounded W ∧ Convex ℝ W ∧
  ∀ f : M→ₗ[ℝ]ℝ, f≠0→ContinuousOn f W→
    ¬∃ x∈W,∀ y∈W,f y≤f x

-- Source exact theorem: a dense proper algebraic hyperplane with the
-- nonattainment question refuted even on the given space itself.
def Counterexample (l : H2→ₗ[ℝ]ℝ) : Prop :=
  let M := LinearMap.ker l
  l≠0 ∧ M≠⊤ ∧ Module.rank ℝ (H2 ⧸ M)=1 ∧ Dense (M:Set H2) ∧
  SeparableSpace M ∧ ¬CompleteSpace M ∧
  (∀ W : Set M,W.Nonempty→IsClosed W→IsBounded W→Convex ℝ W→Attaining M W) ∧
  (∀ W : Set M,W.Nonempty→IsClosed W→IsBounded W→Convex ℝ W→
    affineSpan ℝ W=⊤→ContinuouslyAttaining M W) ∧
  (¬∃ W : Set M,FonfWitness M W)

theorem ker_proper {l : H2→ₗ[ℝ]ℝ} (hl : l≠0) : LinearMap.ker l≠⊤ := by
  rwa [Ne,LinearMap.ker_eq_top]

theorem codimension_one {l : H2→ₗ[ℝ]ℝ} (hl : l≠0) : Module.rank ℝ (H2 ⧸ LinearMap.ker l)=1 := by
  have he := (l.quotKerEquivOfSurjective (LinearMap.surjective hl)).rank_eq
  simpa using he

theorem proper_dense_incomplete {M : Submodule ℝ H2} (hproper : M≠⊤) (hdense : Dense (M:Set H2)) :
    ¬ CompleteSpace M := by
  intro hc
  have hclosed : IsClosed (M:Set H2) := (completeSpace_coe_iff_isComplete.mp hc).isClosed
  have he := hclosed.closure_eq
  rw [hdense.closure_eq] at he
  exact hproper (SetLike.ext' he.symm)

theorem exact_fonf_counterexample (prior : WeakCompactnessInput H2) :
    ∃ l : H2→ₗ[ℝ]ℝ,Counterexample l := by
  obtain ⟨l,hl,hd,hselect⟩:=hyperplane_selection prior
  let M := LinearMap.ker l
  have hp := ker_proper hl
  have hsep : SeparableSpace M := by
    letI : SeparableSpace H2 := H2_separable
    letI : SecondCountableTopology H2 := inferInstance
    infer_instance
  have hall := every_W_attains prior l hd hselect
  refine ⟨l,hl,hp,codimension_one hl,hd,hsep,proper_dense_incomplete hp hd,hall,?_ ,?_⟩
  · intro W hn hc hb hv ha
    exact full_affine_attains prior l hd hselect W hn hc hb hv ((affine_full_iff_difference_span M hn).mp ha)
  · rintro ⟨W,hn,hc,hb,hv,hbad⟩
    obtain ⟨f,hf,hcont,x,hx,hmax⟩:=hall W hn hc hb hv
    exact hbad f hf hcont ⟨x,hx,hmax⟩

#print axioms exact_fonf_counterexample
end
end Fonf
