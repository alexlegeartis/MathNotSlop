import Homogeneous
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every punctured-space derivative lies below H globally. Lines through
zero use the width inequality; other lines use the actual Hessian. -/
theorem hom_gradient_support {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x) (hw : ∀ x, 0≤H x+H (-x))
    (hc : ∀ x : F, ‖x‖=1 → ∀ y : F, ⟪x,y⟫_ℝ=0 → 0≤D2 H x y y)
    {x : F} (hx : x≠0) (y : F) : fderiv ℝ H x y≤H y := by
  have he := hom_euler h hs hx
  by_cases hline : ∃ r : ℝ, y=r • x
  · obtain ⟨r,rfl⟩ := hline
    by_cases hr : 0≤r
    · rw [map_smul,smul_eq_mul,he,h r hr]
    have hr' : 0≤-r := by linarith
    have heq : r • x=(-r) • (-x) := by module
    calc
      fderiv ℝ H x (r • x)=r*H x := by rw [map_smul,smul_eq_mul,he]
      _≤(-r)*H (-x) := by nlinarith [mul_nonneg hr' (hw x)]
      _=H (r • x) := by rw [heq,h (-r) hr']
  let v := y-x
  let L := fun t : ℝ=>x+t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hLn (t : ℝ) : L t≠0 := by
    intro ht
    have htn : t≠0 := by intro h0; subst t; simp [L,hx] at ht
    have h1 : t • y=(t-1) • x := by
      change x+t • (y-x)=0 at ht
      calc
        t • y=x+t • (y-x)+(t-1) • x := by module
        _=(t-1) • x := by rw [ht,zero_add]
    apply hline
    refine ⟨t⁻¹*(t-1),?_⟩
    rw [←smul_smul,←h1,smul_smul,inv_mul_cancel₀ htn,one_smul]
  let g := H ∘ L
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ H (L t) v) t :=
    ((hs (L t) (hLn t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hg' : deriv g=(fun t=>fderiv ℝ H (L t) v) := by
    funext t
    exact (hg t).deriv
  have hg2 (t : ℝ) : HasDerivAt (deriv g) (D2 H (L t) v v) t := by
    have h2 := (((hs (L t) (hLn t)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2' := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (L t) h2
    rw [hg']
    exact h2'.comp_hasDerivAt t (hL t)
  have hconv : ConvexOn ℝ univ g := by
    apply convexOn_univ_of_deriv2_nonneg (fun t=>(hg t).differentiableAt) (fun t=>(hg2 t).differentiableAt)
    intro t
    change 0≤deriv (deriv g) t
    rw [(hg2 t).deriv]
    exact hom_hessian_nonneg h hs hc (hLn t) v
  have hsec := hconv.le_slope_of_hasDerivAt (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) (by norm_num) (hg 0)
  have hL0 : L 0=x := by simp [L]
  have hL1 : L 1=y := by simp [L,v]
  have hg0 : g 0=H x := congrArg H hL0
  have hg1 : g 1=H y := congrArg H hL1
  rw [hL0,slope_def_field,hg0,hg1,sub_zero,div_one] at hsec
  change fderiv ℝ H x (y-x)≤_ at hsec
  rw [map_sub,he] at hsec
  linarith

end Baz
