import EssNorm

set_option linter.unusedSectionVars false
open Set Filter Topology Submodule
open scoped InnerProductSpace
namespace Wojcik
variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable def normingError (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem error_pos (n : ℕ) : 0<normingError n := by unfold normingError; positivity

noncomputable def pick (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    {n : ℕ} (f : Fin n→H) : H :=
  letI : FiniteDimensional 𝕜 (span 𝕜 (range f)) := FiniteDimensional.span_of_finite 𝕜 (finite_range f)
  Classical.choose (norming_in_orthogonal A hA hnz (span 𝕜 (range f)) (normingError n) (error_pos n))

theorem pick_spec (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    {n : ℕ} (f : Fin n→H) :
    pick A hA hnz f∈(span 𝕜 (range f))ᗮ ∧ ‖pick A hA hnz f‖=1 ∧
      ‖A‖-normingError n<‖A (pick A hA hnz f)‖ := by
  letI : FiniteDimensional 𝕜 (span 𝕜 (range f)) := FiniteDimensional.span_of_finite 𝕜 (finite_range f)
  exact Classical.choose_spec (norming_in_orthogonal A hA hnz (span 𝕜 (range f)) (normingError n) (error_pos n))

noncomputable def normPrefix (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) :
    (n : ℕ) → Fin n→H
  | 0 => Fin.elim0
  | n+1 => Fin.snoc (normPrefix A hA hnz n) (pick A hA hnz (normPrefix A hA hnz n))

noncomputable def normingSeq (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (n : ℕ) : H :=
  pick A hA hnz (normPrefix A hA hnz n)

theorem prefix_agrees (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    (n : ℕ) (j : Fin n) : normPrefix A hA hnz n j=normingSeq A hA hnz j.val := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [normPrefix,normingSeq]
    · simp only [normPrefix,Fin.snoc_castSucc,Fin.val_castSucc]
      exact ih j

theorem normingSeq_norm (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (n : ℕ) :
    ‖normingSeq A hA hnz n‖=1 :=
  (pick_spec A hA hnz (normPrefix A hA hnz n)).2.1

theorem normingSeq_near (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (n : ℕ) :
    ‖A‖-normingError n<‖A (normingSeq A hA hnz n)‖ :=
  (pick_spec A hA hnz (normPrefix A hA hnz n)).2.2

theorem normingSeq_orthogonal_lt (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    {i j : ℕ} (hij : i<j) :
    inner 𝕜 (normingSeq A hA hnz i) (normingSeq A hA hnz j)=0 := by
  have hh := (pick_spec A hA hnz (normPrefix A hA hnz j)).1
  have hm : normPrefix A hA hnz j ⟨i,hij⟩ ∈ span 𝕜 (range (normPrefix A hA hnz j)) :=
    subset_span ⟨⟨i,hij⟩,rfl⟩
  have he := (Submodule.mem_orthogonal _ _).mp hh _ hm
  rw [prefix_agrees] at he
  exact he

theorem normingSeq_orthogonal (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    {i j : ℕ} (hij : i≠j) :
    inner 𝕜 (normingSeq A hA hnz i) (normingSeq A hA hnz j)=0 := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact normingSeq_orthogonal_lt A hA hnz h
  · exact inner_eq_zero_symm.mp (normingSeq_orthogonal_lt A hA hnz h)

theorem normingSeq_orthonormal (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) :
    Orthonormal 𝕜 (normingSeq A hA hnz) :=
  ⟨normingSeq_norm A hA hnz,fun i j h=>normingSeq_orthogonal A hA hnz h⟩

def NormingSpace (A : H →L[𝕜] E) (U : Submodule 𝕜 H) : Prop :=
  ∀ ε : ℝ, 0<ε→∃ x : H, x∈U ∧ ‖x‖=1 ∧ ‖A‖-ε<‖A x‖

theorem normingSpace_mono (A : H →L[𝕜] E) {U V : Submodule 𝕜 H} (hU : NormingSpace A U)
    (hUV : U≤V) : NormingSpace A V := by
  intro ε hε
  obtain ⟨x,hx,hx1,hxA⟩:=hU ε hε
  exact ⟨x,hUV hx,hx1,hxA⟩

theorem normingSpace_proj_norm (A : H →L[𝕜] E) (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]
    (hU : NormingSpace A U) : ‖A.comp U.starProjection‖=‖A‖ := by
  have hle : ‖A.comp U.starProjection‖≤‖A‖ := (A.opNorm_comp_le _).trans
    (by have hh:=U.starProjection_norm_le; nlinarith [norm_nonneg A,norm_nonneg U.starProjection])
  apply le_antisymm hle
  by_contra hn
  let δ := (‖A‖-‖A.comp U.starProjection‖)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  obtain ⟨x,hx,hx1,hxA⟩:=hU δ hδ
  have hxP := (U.starProjection_eq_self_iff).mpr hx
  have hh := (A.comp U.starProjection).le_opNorm x
  rw [hx1,mul_one,ContinuousLinearMap.comp_apply,hxP] at hh
  dsimp [δ] at hxA
  linarith

theorem closure_span_ortho (s t : Set H) (h : ∀ x∈s, ∀ y∈t, inner 𝕜 x y=0) :
    (span 𝕜 s).topologicalClosure ⟂ (span 𝕜 t).topologicalClosure := by
  rw [Submodule.isOrtho_iff_le,Submodule.orthogonal_closure]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
  apply span_le.mpr
  intro x hx
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  have hle : span 𝕜 t≤(𝕜 ∙ x)ᗮ := span_le.mpr (fun z hz =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (h x hx z hz))
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hy)

noncomputable def normingSpan (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (j : ℕ) :
    Submodule 𝕜 H :=
  (span 𝕜 (range (fun n : ℕ=>normingSeq A hA hnz (3*n+j)))).topologicalClosure

theorem normingSpan_closed (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (j : ℕ) :
    IsClosed (normingSpan A hA hnz j : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance normingSpan_complete (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (j : ℕ) :
    CompleteSpace (normingSpan A hA hnz j) :=
  (normingSpan_closed A hA hnz j).completeSpace_coe

theorem normingSpan_is_norming (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) (j : ℕ) :
    NormingSpace A (normingSpan A hA hnz j) := by
  intro ε hε
  obtain ⟨n,hn⟩:=exists_nat_gt (1/ε)
  let k := 3*n+j
  have hK : 1/ε<(k:ℝ)+1 := by
    have hh : (n:ℝ)≤(k:ℝ)+1 := by
      have hnat : n≤k+1 := by dsimp [k]; omega
      exact_mod_cast hnat
    linarith
  have hk : normingError k<ε := by
    unfold normingError
    have hpos : 0<(k:ℝ)+1 := by positivity
    rw [div_lt_iff₀ hpos]
    have hh := (div_lt_iff₀ hε).mp hK
    nlinarith
  refine ⟨normingSeq A hA hnz k,?_,normingSeq_norm _ _ _ _,?_⟩
  · exact Submodule.le_topologicalClosure _ (subset_span ⟨n,rfl⟩)
  · have hh:=normingSeq_near A hA hnz k
    linarith

theorem normingSpan_ortho (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0)
    (i j : ℕ) (hi : i<3) (hj : j<3) (hij : i≠j) :
    normingSpan A hA hnz i ⟂ normingSpan A hA hnz j := by
  apply closure_span_ortho
  rintro x ⟨m,rfl⟩ y ⟨n,rfl⟩
  exact normingSeq_orthogonal A hA hnz (by omega)

end Wojcik

