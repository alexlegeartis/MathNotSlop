import Eigen
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Difference body, spelled out to avoid any convention about pointwise
notation. This is precisely the source's C−C. -/
def DifferenceBody (K : Set E) : Set E :=
  {z | ∃ x∈K, ∃ y∈K, z=x-y}

lemma difference_ball {d : ℝ} (hd : 0<d) (A : WB E d) :
    DifferenceBody A.K=closedBall 0 d := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [mem_closedBall,dist_zero_right,←dist_eq_norm]
    exact A.bound x hx y hy
  · intro hz
    rw [mem_closedBall,dist_zero_right] at hz
    by_cases h : z=0
    · obtain ⟨x,hx⟩ := A.nonempty
      exact ⟨x,hx,x,hx,by rw [h,sub_self]⟩
    have hn : 0<‖z‖ := norm_pos_iff.mpr h
    let u := ‖z‖⁻¹ • z
    have hu : ‖u‖=1 := by simp [u,norm_smul,hn.ne']
    have hzu : z=‖z‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    obtain ⟨x,hx,y,hy,he⟩ := A.antipodal u hu
    let r := ‖z‖/d
    have hr : 0≤r := by dsimp [r]; positivity
    have hr' : r≤1 := (div_le_one hd).mpr hz
    have hxy : r • x+(1-r) • y∈A.K := A.convex hx hy hr (by linarith) (by ring)
    refine ⟨r • x+(1-r) • y,hxy,y,hy,?_⟩
    have hrD : r*d=‖z‖ := div_mul_cancel₀ _ hd.ne'
    calc
      z=‖z‖ • u := hzu
      _=(r*d) • u := congrArg (fun a : ℝ => a • u) hrD.symm
      _=r • (d • u) := (smul_smul r d u).symm
      _=r • (x-y) := by rw [he]
      _=r • x+(1-r) • y-y := by module

/-- Converse equivalence to the printed difference-ball definition. -/
def ofDifference {K : Set E} {d : ℝ} (hd : 0<d) (hc : IsCompact K)
    (hn : K.Nonempty) (hv : Convex ℝ K) (he : DifferenceBody K=closedBall 0 d) : WB E d where
  K := K
  compact := hc
  nonempty := hn
  convex := hv
  bound := by
    intro x hx y hy
    have hh : x-y∈DifferenceBody K := ⟨x,hx,y,hy,rfl⟩
    rw [he,mem_closedBall,dist_zero_right,←dist_eq_norm] at hh
    exact hh
  antipodal := by
    intro u hu
    have hh : d • u∈closedBall (0:E) d := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu,mul_one]
    rw [←he] at hh
    obtain ⟨x,hx,y,hy,hh⟩ := hh
    exact ⟨x,hx,y,hy,hh.symm⟩

lemma transport_symm_carrier {d : ℝ} (f : E≃ₗᵢ[ℝ] F) (A : WB E d) :
    (transport f.symm (transport f A)).K=A.K := by
  change f.symm '' (f '' A.K)=A.K
  rw [Set.image_image]
  simp

lemma transport_unsymm_carrier {d : ℝ} (f : E≃ₗᵢ[ℝ] F) (B : WB F d) :
    (transport f (transport f.symm B)).K=B.K := transport_symm_carrier f.symm B

variable [FiniteDimensional ℝ E]

/-- Exact Hausdorff openness at a point of the orthogonal projection to any
subspace, in the fixed-width domain and target. -/
def OpenAtPlane (L : Submodule ℝ E) {d : ℝ} (A : WB E d) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ C : WB L d, hausdorffDist C.K (planeProject L A).K<δ →
    ∃ B : WB E d, (planeProject L B).K=C.K ∧ hausdorffDist B.K A.K<ε

lemma openAtPlane_imp (L : Submodule ℝ E) {d : ℝ} {A : WB E d} (h : OpenAtPlane L A) :
    OpenAt (transport L.orthogonalDecomposition A) := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro C hC
  obtain ⟨B,hB,hclose⟩ := hh C hC
  exact ⟨transport L.orthogonalDecomposition B,hB,by rwa [transport_haus]⟩

/-- Original scope: arbitrary orthogonal m-plane in an arbitrary finite
dimensional Euclidean ambient space, 2≤m<n, any fixed d>0. -/
theorem bazylevych
    (L : Submodule ℝ E)
    (PS : SmoothDensityPrior (Full L Lᗮ))
    (PC : SupportCriterionPrior (Full L Lᗮ))
    (PT : TaylorPrior (Full L Lᗮ)) (PB : BumpPrior (Full L Lᗮ))
    (PD : CompletionPrior L) (PR : ReuleauxPrior L)
    (hm : 2≤Module.finrank ℝ L) (hn : Module.finrank ℝ L<Module.finrank ℝ E)
    {d : ℝ} (hd : 0<d) :
    ∀ A0 : WB E d, ∀ ε>0, ∃ A : WB E d, hausdorffDist A.K A0.K<ε ∧ ¬OpenAtPlane L A := by
  have hz : 0<Module.finrank ℝ Lᗮ := by
    have he := L.finrank_add_finrank_orthogonal
    omega
  intro A0 ε hε
  let f := L.orthogonalDecomposition
  obtain ⟨B,hB,hnB⟩ := dense_nonopen PS PC PT PB compressedEigen PD PR hm hz hd (transport f A0) ε hε
  let A := transport f.symm B
  have he : (transport f A).K=B.K := transport_unsymm_carrier f B
  refine ⟨A,?_,?_⟩
  · have hh := transport_haus f A A0
    rw [he] at hh
    exact hh ▸ hB
  · intro h
    obtain ho := openAtPlane_imp L h
    apply hnB
    intro e he'
    obtain ⟨δ,hδ,h⟩ := ho e he'
    refine ⟨δ,hδ,?_⟩
    intro C hc
    have hp : (project (transport f A)).K=(project B).K := by
      change fst '' (transport f A).K=fst '' B.K
      rw [he]
    rw [←hp] at hc
    obtain ⟨D,hD,hh⟩ := h C hc
    rw [he] at hh
    exact ⟨D,hD,hh⟩

end Baz
