import Renorming

noncomputable section
namespace MaximalNorm

universe u

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The approximation property, with finite rank maps approximating the
identity uniformly on each compact set. -/
def ApproximationProperty (𝕜 V : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] : Prop :=
  ∀ K : Set V, IsCompact K → ∀ ε > (0:ℝ),
    ∃ P : V →L[𝕜] V, FinRankK P ∧ ∀ x∈K, ‖P x-x‖<ε

def mulI : Op Y := ((Complex.I : ℂ) • (1:COp Y)).restrictScalars ℝ

lemma mulI_apply (x : Y) : mulI x = Complex.I • x := rfl
lemma mulI_sq (x : Y) : mulI (mulI x) = -x := by
  rw [mulI_apply,mulI_apply,smul_smul,Complex.I_mul_I,neg_one_smul]
lemma mulI_norm (x : Y) : ‖mulI x‖=‖x‖ := by rw [mulI_apply,norm_smul,Complex.norm_I,one_mul]

lemma finRank_mul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P T : Op V) (hp : FinRank P) : FinRank (P*T) := by
  haveI : FiniteDimensional ℝ P.toLinearMap.range := hp
  change FiniteDimensional ℝ (P.toLinearMap.comp T.toLinearMap).range
  exact FiniteDimensional.of_injective (Submodule.inclusion (LinearMap.range_comp_le_range _ _))
    (Submodule.inclusion_injective _)

lemma finRank_mul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T P : Op V) (hp : FinRank P) : FinRank (T*P) := by
  haveI : FiniteDimensional ℝ P.toLinearMap.range := hp
  change FiniteDimensional ℝ (T.toLinearMap.comp P.toLinearMap).range
  rw [LinearMap.range_comp]
  infer_instance

lemma finRank_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (P : Op V) (hp : FinRank P) : FinRank (c • P) := by
  haveI : FiniteDimensional ℝ P.toLinearMap.range := hp
  have h : (c • P).toLinearMap.range ≤ P.toLinearMap.range := by
    rintro y ⟨x,rfl⟩
    exact ⟨c • x,by simp⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective _)

/-- The standard real-to-complex averaging P ↦ (P−JPJ)/2. -/
def averaged (P : Op Y) : Op Y := (1/2 : ℝ) • (P - mulI*P*mulI)

lemma averaged_apply (P : Op Y) (x:Y) :
    averaged P x = (1/2:ℝ) • (P x - mulI (P (mulI x))) := rfl

lemma averaged_commutes (P : Op Y) (x:Y) :
    averaged P (mulI x) = mulI (averaged P x) := by
  rw [averaged_apply,averaged_apply,mulI_sq,map_neg,map_neg,map_smul,map_sub,mulI_sq]
  congr 1
  abel

lemma averaged_complex_smul (P : Op Y) (z : ℂ) (x:Y) :
    averaged P (z•x)=z•averaged P x := by
  have hz : z = (z.re:ℂ)+(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [add_smul,add_smul,map_add,mul_smul,mul_smul]
  change averaged P (z.re•x)+averaged P (z.im•mulI x) =
    z.re•averaged P x+z.im•mulI (averaged P x)
  rw [map_smul,map_smul,averaged_commutes]

def averagedC (P : Op Y) : COp Y where
  toLinearMap := { toFun := averaged P, map_add' := map_add _, map_smul' := averaged_complex_smul P }
  cont := (averaged P).continuous

lemma averaged_finite (P : Op Y) (hp : FinRank P) : FinRankK (averagedC P) := by
  have h2 := finRank_mul_right _ (mulI : Op Y) (finRank_mul_left mulI P hp)
  have hneg : FinRank (-(mulI*P*mulI)) := by
    simpa using finRank_smul (-1) _ h2
  have hS : FinRank (averaged P) := finRank_smul _ _ (by simpa [sub_eq_add_neg] using finRank_add _ _ hp hneg)
  have he : (averagedC P).toLinearMap.range.restrictScalars ℝ =
      (averaged P).toLinearMap.range := by ext x; rfl
  haveI : FiniteDimensional ℝ ((averagedC P).toLinearMap.range.restrictScalars ℝ) := he ▸ hS
  haveI : FiniteDimensional ℝ (averagedC P).toLinearMap.range := inferInstanceAs
    (FiniteDimensional ℝ ((averagedC P).toLinearMap.range.restrictScalars ℝ))
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

theorem real_AP_implies_complex_AP (h : ApproximationProperty ℝ Y) :
    ApproximationProperty ℂ Y := by
  intro K hK ε hε
  let L := K ∪ (mulI : Op Y) '' K
  have hL : IsCompact L := hK.union (hK.image mulI.continuous)
  obtain ⟨P,hP,hnear⟩ := h L hL ε hε
  refine ⟨averagedC P,averaged_finite P hP,?_⟩
  intro x hx
  have h1 := hnear x (Or.inl hx)
  have h2 := hnear (mulI x) (Or.inr ⟨x,hx,rfl⟩)
  have he : averaged P x-x = (1/2:ℝ) • ((P x-x)-mulI (P (mulI x)-mulI x)) := by
    rw [averaged_apply,map_sub,mulI_sq]
    module
  change ‖averaged P x-x‖<ε
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hh := norm_sub_le (P x-x) (mulI (P (mulI x)-mulI x))
  rw [mulI_norm] at hh
  linarith

end MaximalNorm

