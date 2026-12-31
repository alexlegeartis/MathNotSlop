import SupportConvex
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

/-- The classical support criterion is itself derived, without any external
geometric support-function assumption. -/
theorem supportCriterion : SupportCriterionPrior F := by
  intro H h hs hw hc
  by_cases hn : ∃ x : F, x≠0
  · obtain ⟨x₀,hx₀⟩ := hn
    let K : Set F := {p | ∀ y, ⟪p,y⟫_ℝ≤H y}
    let p : F→F := fun x => (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ H x)
    have hp (x y : F) : ⟪p x,y⟫_ℝ=fderiv ℝ H x y := InnerProductSpace.toDual_symm_apply
    have hmem {x : F} (hx : x≠0) : p x∈K := by
      intro y
      rw [hp]
      exact hom_gradient_support h hs hw hc hx y
    have hnon : K.Nonempty := ⟨p x₀,hmem hx₀⟩
    have hclosed : IsClosed K := by
      have he : K=⋂ y : F, {q | ⟪q,y⟫_ℝ≤H y} := by ext q; simp [K]
      rw [he]
      exact isClosed_iInter (fun y=>isClosed_le (by fun_prop) continuous_const)
    have hconv : Convex ℝ K := by
      intro a ha b hb r s hr hs' hrs
      intro y
      change ⟪r • a+s • b,y⟫_ℝ≤H y
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (ha y) hr
      have h2 := mul_le_mul_of_nonneg_left (hb y) hs'
      calc
        r*⟪a,y⟫_ℝ+s*⟪b,y⟫_ℝ≤r*H y+s*H y := add_le_add h1 h2
        _=H y := by rw [←add_mul,hrs,one_mul]
    have hn0 := norm_pos_iff.mpr hx₀
    let u₀ := ‖x₀‖⁻¹ • x₀
    have hu₀ : ‖u₀‖=1 := by simp [u₀,norm_smul,hn0.ne']
    have huv : (sphere (0:F) 1).Nonempty := ⟨u₀,by rwa [mem_sphere,dist_zero_right]⟩
    have hcon : ContinuousOn H (sphere (0:F) 1) := by
      intro x hx
      have hx' : ‖x‖=1 := by rwa [mem_sphere,dist_zero_right] at hx
      have hxn : x≠0 := by intro he; rw [he,norm_zero] at hx'; norm_num at hx'
      exact (hs x hxn).continuousAt.continuousWithinAt
    obtain ⟨w,hwS,hwmax⟩ := (isCompact_sphere (0:F) 1).exists_isMaxOn huv hcon
    have hbound : K⊆closedBall (0:F) (max 0 (H w)) := by
      intro q hq
      rw [mem_closedBall,dist_zero_right]
      by_cases hq0 : q=0
      · rw [hq0,norm_zero]; exact le_max_left _ _
      have hqn := norm_pos_iff.mpr hq0
      let u := ‖q‖⁻¹ • q
      have hu : ‖u‖=1 := by simp [u,norm_smul,hqn.ne']
      have hsu : u∈sphere (0:F) 1 := by rwa [mem_sphere,dist_zero_right]
      have hqu : ⟪q,u⟫_ℝ=‖q‖ := by
        change ⟪q,‖q‖⁻¹ • q⟫_ℝ=‖q‖
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
        field_simp [hqn.ne']
      have hh := hq u
      rw [hqu] at hh
      exact hh.trans ((hwmax hsu).trans (le_max_right _ _))
    exact ⟨K,isCompact_of_isClosed_isBounded hclosed (isBounded_closedBall.subset hbound),hnon,hconv,fun x=>by
      by_cases hx : x=0
      · subst x
        refine ⟨p x₀,hmem hx₀,?_,?_⟩
        · rw [hom_zero h,inner_zero_right]
        · intro q hq; rw [hom_zero h,inner_zero_right]
      · refine ⟨p x,hmem hx,?_,fun q hq=>hq x⟩
        rw [hp,hom_euler h hs hx]⟩
  · push_neg at hn
    refine ⟨{0},isCompact_singleton,⟨0,by simp⟩,convex_singleton 0,?_⟩
    intro x
    rw [hn x,hom_zero h]
    exact ⟨0,by simp,by simp,fun q hq=>by simp⟩

/-- All conclusions of the exact source now follow without an assumed
support-function criterion. -/
theorem bazylevych_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    (PS : SmoothDensityPrior (Full L Lᗮ))
    (PT : TaylorPrior (Full L Lᗮ)) (PB : BumpPrior (Full L Lᗮ))
    (PD : CompletionPrior L) (PR : ReuleauxPrior L)
    (hm : 2≤Module.finrank ℝ L) (hn : Module.finrank ℝ L<Module.finrank ℝ E)
    {d : ℝ} (hd : 0<d) :
    ∀ A0 : WB E d, ∀ ε>0, ∃ A : WB E d, hausdorffDist A.K A0.K<ε ∧ ¬OpenAtPlane L A :=
  bazylevych L PS supportCriterion PT PB PD PR hm hn hd

end Baz
