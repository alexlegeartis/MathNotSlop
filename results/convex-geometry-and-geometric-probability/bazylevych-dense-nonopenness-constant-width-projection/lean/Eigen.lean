import Analytic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

lemma embed_norm (u : E) : ‖embed (Z:=Z) u‖=‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [embed]

/-- Compressed eigenvector theorem follows from Mathlib's spectral theorem;
not an unverified assumption. -/
theorem compressedEigen : CompressedEigenPrior E Z := by
  intro u hu hm B hB
  have hun : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  let K := (ℝ ∙ u)ᗮ
  have hK : 0<Module.finrank ℝ K := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hun] at h
    change 1+Module.finrank ℝ K=Module.finrank ℝ E at h
    omega
  let J0 : K→ₗ[ℝ] Full E Z :=
    { toFun := fun x => embed (x:E)
      map_add' := fun x y => embed_add (x:E) (y:E)
      map_smul' := fun r x => embed_smul r (x:E) }
  let J := J0.mkContinuous 1 (fun x=>by change ‖embed (Z:=Z) (x:E)‖≤1*‖x‖; rw [embed_norm,one_mul]; exact le_rfl)
  let C : K→L[ℝ] K→L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ K (Full E Z) ℝ).flip J).comp (B.comp J)
  have hC (x y : K) : C x y=B (embed (x:E)) (embed (y:E)) := rfl
  let T := ((InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp C).toLinearMap
  have hT (x y : K) : ⟪T x,y⟫_ℝ=C x y := by
    exact InnerProductSpace.toDual_symm_apply
  have hsym : T.IsSymmetric := by
    intro x y
    calc
      ⟪T x,y⟫_ℝ=C x y := hT x y
      _=C y x := by rw [hC,hC,hB]
      _=⟪T y,x⟫_ℝ := (hT y x).symm
      _=⟪x,T y⟫_ℝ := real_inner_comm x (T y)
  let i : Fin (Module.finrank ℝ K) := ⟨0,hK⟩
  let v : K := hsym.eigenvectorBasis rfl i
  have hv : ‖v‖=1 := (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one i
  have hTv : T v=(hsym.eigenvalues rfl i:ℝ) • v := hsym.apply_eigenvectorBasis rfl i
  refine ⟨(v:E),hv,Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property,?_⟩
  intro w huw hvw
  let w' : K := ⟨w,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huw⟩
  rw [←hC v w',←hT,hTv,real_inner_smul_left]
  change _*⟪(v:E),w⟫_ℝ=0
  rw [hvw,mul_zero]
end Baz
