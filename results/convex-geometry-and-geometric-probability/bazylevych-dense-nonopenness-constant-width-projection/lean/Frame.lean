import Support
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- Standard real spectral theorem on the orthogonal complement of a unit
vector, applied to an arbitrary symmetric bilinear form. -/
def EigenDirectionPrior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (u : E), ‖u‖=1 → 2≤Module.finrank ℝ E →
  ∀ B : E→L[ℝ] E→L[ℝ] ℝ, (∀ x y, B x y=B y x) →
    ∃ v : E, ‖v‖=1 ∧ ⟪u,v⟫_ℝ=0 ∧
      ∀ w : E, ⟪u,w⟫_ℝ=0 → ⟪v,w⟫_ℝ=0 → B v w=0

lemma unit_exists (h : 0<Module.finrank ℝ E) : ∃ u : E, ‖u‖=1 := by
  let i : Fin (Module.finrank ℝ E) := ⟨0,h⟩
  exact ⟨stdOrthonormalBasis ℝ E i,(stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i⟩

noncomputable def normalPlane (u v : E) : Submodule ℝ E :=
  Submodule.span ℝ (range (fun i : Fin 2 => if i=0 then u else v))

lemma normalPlane_u (u v : E) : u∈normalPlane u v := by
  apply Submodule.subset_span
  exact ⟨0,by simp⟩

lemma normalPlane_v (u v : E) : v∈normalPlane u v := by
  apply Submodule.subset_span
  exact ⟨1,by simp⟩

lemma normalPlane_dim {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : ⟪u,v⟫_ℝ=0) :
    Module.finrank ℝ (normalPlane u v)=2 := by
  have hvo : ⟪v,u⟫_ℝ=0 := by rwa [real_inner_comm]
  have ho : Orthonormal ℝ (fun i : Fin 2 => if i=0 then u else v) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [real_inner_self_eq_norm_sq,hu,hv,huv,hvo]
  unfold normalPlane
  rw [finrank_span_eq_card ho.linearIndependent,Fintype.card_fin]

noncomputable def uL (u v : E) : normalPlane u v := ⟨u,normalPlane_u u v⟩
noncomputable def vL (u v : E) : normalPlane u v := ⟨v,normalPlane_v u v⟩
noncomputable def baseL (u v : E) (t : ℝ) : normalPlane u v := uL u v+t • vL u v
noncomputable def arcDir (u v : E) (t : ℝ) : normalPlane u v :=
  ‖baseL u v t‖⁻¹ • baseL u v t

lemma baseL_ne {u v : E} (hu : ‖u‖=1) (huv : ⟪u,v⟫_ℝ=0) (t : ℝ) :
    baseL u v t≠0 := by
  intro h
  have hinner : ⟪u,(baseL u v t:E)⟫_ℝ=1 := by
    change ⟪u,u+t • v⟫_ℝ=1
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,huv]
    ring
  rw [h] at hinner
  simp at hinner

lemma arcDir_unit {u v : E} (hu : ‖u‖=1) (huv : ⟪u,v⟫_ℝ=0) (t : ℝ) :
    ‖arcDir u v t‖=1 := by
  have hn := norm_pos_iff.mpr (baseL_ne hu huv t)
  rw [arcDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ hn.ne'

lemma arcDir_cont {u v : E} (hu : ‖u‖=1) (huv : ⟪u,v⟫_ℝ=0) :
    Continuous (arcDir u v) := by
  have hb : Continuous (baseL u v) := by unfold baseL; fun_prop
  unfold arcDir
  exact ((continuous_norm.comp hb).inv₀ (fun t => norm_ne_zero_iff.mpr (baseL_ne hu huv t))).smul hb

lemma baseL_scale {u v : E} (hu : ‖u‖=1) (huv : ⟪u,v⟫_ℝ=0) (t : ℝ) :
    baseL u v t=‖baseL u v t‖ • arcDir u v t := by
  unfold arcDir
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (baseL_ne hu huv t)),one_smul]

def ext (z : Z) : Full E Z := WithLp.toLp 2 (0,z)
@[simp] lemma ext_fst (z : Z) : fst (ext (E:=E) z)=0 := rfl
@[simp] lemma ext_snd (z : Z) : snd (ext (E:=E) z)=z := rfl

lemma ext_unit {z : Z} (hz : ‖z‖=1) : ‖ext (E:=E) z‖=1 := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [ext,hz]

lemma ext_inner (x : Full E Z) (z : Z) : ⟪x,ext z⟫_ℝ=⟪snd x,z⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp [ext]
lemma embed_cross_ext (u : E) (z : Z) : ⟪embed u,ext z⟫_ℝ=0 := by rw [ext_inner,embed_snd,inner_zero_left]
lemma ext_cross_embed (u : E) (z : Z) : ⟪ext z,embed u⟫_ℝ=0 := by rw [embed_inner,ext_fst,inner_zero_left]

lemma embed_add (u v : E) : embed (Z:=Z) (u+v)=embed u+embed v := by
  apply WithLp.ofLp_injective
  simp [embed,WithLp.ofLp_add,Prod.mk_add_mk]
lemma embed_smul (t : ℝ) (u : E) : embed (Z:=Z) (t • u)=t • embed u := by
  apply WithLp.ofLp_injective
  simp [embed,WithLp.ofLp_smul]
lemma embed_pair (u v : E) : ⟪embed (Z:=Z) u,embed v⟫_ℝ=⟪u,v⟫_ℝ := by rw [embed_inner,embed_fst]

end Baz
