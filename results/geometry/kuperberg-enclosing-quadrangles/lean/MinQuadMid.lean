module
public import MinQuadTilt

set_option autoImplicit false
@[expose] public section
namespace KuperbergQuadrilateral
open MeasureTheory Set
open scoped Pointwise
/-- Edge-midpoint theorem (Fejes Tóth / Fodor–Grundbacher Prop. 2.1): in a minimum-area proper
CCW circumscribed quadrilateral `conv{v₁, v₂, v₃, v₄}` of a planar convex body `K`, the midpoint
of edge `v₁ v₂` belongs to `K`. -/
theorem midpoint_mem_of_min_proper_quad {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {v₁ v₂ v₃ v₄ : ℝ × ℝ} (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄)
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea v₁ v₂ v₃ v₄ ≤ quadArea u₁ u₂ u₃ u₄) :
    ((1 / 2 : ℝ) • (v₁ + v₂)) ∈ K := by
  -- Step 1: Normalize via invertible orientation-preserving affine map sending v₁ ↦ (0, 0), v₂ ↦ (2, 0).
  have hv12_ne : v₂ ≠ v₁ := by
    intro h; have := hccw.1; rw [h, sub_self] at this; unfold det2 at this; simp at this
  set e₁ : ℝ × ℝ := ((v₂.1 - v₁.1) / 2, (v₂.2 - v₁.2) / 2)
  set e₂ : ℝ × ℝ := (-(v₂.2 - v₁.2), v₂.1 - v₁.1)
  have hdet_pos : 0 < det2 e₁ e₂ := by
    unfold det2; dsimp [e₁, e₂]
    have hsq : 0 < (v₂.1 - v₁.1) ^ 2 + (v₂.2 - v₁.2) ^ 2 := by
      by_contra h
      push Not at h
      have h1 : v₂.1 - v₁.1 = 0 := by nlinarith [sq_nonneg (v₂.1 - v₁.1), sq_nonneg (v₂.2 - v₁.2)]
      have h2 : v₂.2 - v₁.2 = 0 := by nlinarith [sq_nonneg (v₂.1 - v₁.1), sq_nonneg (v₂.2 - v₁.2)]
      exact hv12_ne (Prod.ext (by linarith) (by linarith))
    linarith
  let T₀ : Aff2 := ⟨v₁, e₁, e₂, hdet_pos.ne'⟩
  let T : Aff2 := T₀.inv
  -- Check images of v₁, v₂, v₃, v₄ under T
  have hTv1 : T.apply v₁ = (0, 0) := by
    change T₀.inv.apply v₁ = (0, 0)
    have : T₀.apply (0, 0) = v₁ := by unfold Aff2.apply mkLin2; dsimp [T₀]; ext <;> simp
    rw [← this, T₀.inv_apply_apply]
  have hTv2 : T.apply v₂ = (2, 0) := by
    change T₀.inv.apply v₂ = (2, 0)
    have : T₀.apply (2, 0) = v₂ := by
      unfold Aff2.apply mkLin2; dsimp [T₀, e₁]; ext <;> simp <;> ring
    rw [← this, T₀.inv_apply_apply]
  -- Helper: orientation-preserving Aff2 scales det2 by det2 T.u T.v > 0
  have hTdet_pos : 0 < det2 T.u T.v := by
    have : det2 T.u T.v = (det2 T₀.u T₀.v)⁻¹ := by
      have hd : det2 T₀.u T₀.v ≠ 0 := T₀.hdet
      unfold det2 at hd
      dsimp [T, Aff2.inv, det2]
      field_simp [hd]
    rw [this]; exact inv_pos.mpr hdet_pos
  have hT_det2 : ∀ a b c : ℝ × ℝ,
      det2 (T.apply b - T.apply a) (T.apply c - T.apply a) =
        det2 T.u T.v * det2 (b - a) (c - a) := by
    intro a b c
    unfold Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  set K' : Set (ℝ × ℝ) := T.apply '' K
  set w₃ : ℝ × ℝ := T.apply v₃
  set w₄ : ℝ × ℝ := T.apply v₄
  have hK' : IsPlanarConvexBody K' := T.body_image hK
  have hsub' : K' ⊆ convexHull ℝ ({(0, 0), (2, 0), w₃, w₄} : Set (ℝ × ℝ)) := by
    have h1 := Set.image_mono (f := T.apply) hsub
    rw [T.image_convexHull] at h1
    have himg : T.apply '' ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {(0, 0), (2, 0), w₃, w₄} := by
      ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl hTv1
        · exact Or.inr (Or.inl hTv2)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨v₁, Or.inl rfl, hTv1⟩
        · exact ⟨v₂, Or.inr (Or.inl rfl), hTv2⟩
        · exact ⟨v₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨v₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    rwa [himg] at h1
  have hccw' : IsProperCCWQuad (0, 0) (2, 0) w₃ w₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hTv1, ← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.1
    · rw [← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.2.1
    · rw [← hTv1, hT_det2]; exact mul_pos hTdet_pos hccw.2.2.1
    · rw [← hTv1, ← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.2.2.2
  have hmin' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea (0, 0) (2, 0) w₃ w₄ ≤ quadArea u₁ u₂ u₃ u₄ := by
    intro u₁ u₂ u₃ u₄ hu
    have hK_sub : K ⊆ convexHull ℝ ({T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} : Set (ℝ × ℝ)) := by
      intro x hx
      have hx' := hu ⟨x, hx, rfl⟩
      have h2 : T₀.apply (T.apply x) ∈ T₀.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
        ⟨T.apply x, hx', rfl⟩
      rw [T₀.apply_inv_apply, T₀.image_convexHull] at h2
      have himg : T₀.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
          {T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨u₁, Or.inl rfl, rfl⟩
          · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      rwa [himg] at h2
    have hle := hmin _ _ _ _ hK_sub
    have hmap1 : quadArea (0, 0) (2, 0) w₃ w₄ = |det2 T.u T.v| * quadArea v₁ v₂ v₃ v₄ := by
      rw [← hTv1, ← hTv2]; exact T.quadArea_map v₁ v₂ v₃ v₄
    have hmap2 : quadArea u₁ u₂ u₃ u₄ =
        |det2 T.u T.v| * quadArea (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄) := by
      have hq := T.quadArea_map (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄)
      have hinv : ∀ p, T.apply (T₀.apply p) = p := T₀.inv_apply_apply
      rw [hinv, hinv, hinv, hinv] at hq
      exact hq
    rw [hmap1, hmap2]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  -- Now prove (1, 0) ∈ K'; applying T₀ gives (1/2) • (v₁ + v₂) ∈ K.
  suffices hmid' : ((1 : ℝ), (0 : ℝ)) ∈ K' by
    rcases hmid' with ⟨x, hxK, hTx⟩
    have hEq : x = (1 / 2 : ℝ) • (v₁ + v₂) := by
      have h1 : x = T₀.apply (1, 0) := by rw [← hTx, T₀.apply_inv_apply]
      rw [h1]
      unfold Aff2.apply mkLin2; dsimp [T₀, e₁]; ext <;> simp <;> ring
    rwa [← hEq]
  by_contra hnotmid
  -- Since (1, 0) ∉ K' and K' is convex, K' ∩ {Y = 0} lies strictly on one side of X = 1
  have hside : (∀ z ∈ K', z.2 = 0 → z.1 < 1) ∨ (∀ z ∈ K', z.2 = 0 → 1 < z.1) := by
    by_contra h
    push Not at h
    rcases h with ⟨⟨zR, hzR, hzRy, hzRx⟩, ⟨zL, hzL, hzLy, hzLx⟩⟩
    have hL_lt : zL.1 < 1 := lt_of_le_of_ne hzLx (fun heq => hnotmid (by
      have : zL = (1, 0) := Prod.ext heq hzLy; rwa [← this]))
    have hR_gt : 1 < zR.1 := lt_of_le_of_ne hzRx (fun heq => hnotmid (by
      have : zR = (1, 0) := Prod.ext heq.symm hzRy; rwa [← this]))
    have hdiff : 0 < zR.1 - zL.1 := by linarith
    have hcomb := hK'.1 hzL hzR (div_nonneg (by linarith : 0 ≤ zR.1 - 1) hdiff.le)
      (div_nonneg (by linarith : 0 ≤ 1 - zL.1) hdiff.le)
      (by field_simp [hdiff.ne']; ring)
    have hEq : ((zR.1 - 1) / (zR.1 - zL.1)) • zL + ((1 - zL.1) / (zR.1 - zL.1)) • zR = (1, 0) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hdiff.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hzLy, hzRy]; ring
    rw [hEq] at hcomb
    exact hnotmid hcomb
  rcases hside with hL | hR
  · exact midpoint_perturbation_absurd hK' hccw' hsub' hmin' hL
  · -- Reflect X ↦ 2 - X via Aff2 sending (x, y) ↦ (2 - x, y), reversing vertex order to ((0,0),(2,0),R(w₄),R(w₃))
    let Refl : Aff2 := ⟨(2, 0), (-1, 0), (0, 1), by unfold det2; norm_num⟩
    have hRefl_apply : ∀ z : ℝ × ℝ, Refl.apply z = (2 - z.1, z.2) := fun z => by
      unfold Aff2.apply mkLin2; dsimp [Refl]
      ext
      · simp; ring
      · simp
    have hRefl_invol : ∀ z : ℝ × ℝ, Refl.apply (Refl.apply z) = z := fun z => by
      rw [hRefl_apply, hRefl_apply]; ext <;> simp
    have hRefl_det : |det2 Refl.u Refl.v| = 1 := by
      dsimp [Refl, det2]; norm_num
    have hRefl_ccw : IsProperCCWQuad (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) := by
      have hdet_r : ∀ a b c : ℝ × ℝ,
          det2 (Refl.apply b - Refl.apply a) (Refl.apply c - Refl.apply a) =
            -det2 (b - a) (c - a) := fun a b c => by
        rw [hRefl_apply, hRefl_apply, hRefl_apply]; unfold det2; simp; ring
      have h0 : Refl.apply (2, 0) = (0, 0) := by rw [hRefl_apply]; norm_num
      have h2 : Refl.apply (0, 0) = (2, 0) := by rw [hRefl_apply]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hdet_r (2, 0) (0, 0) w₄
        rw [h0, h2] at h; rw [h]
        have : -det2 ((0, 0) - (2, 0)) (w₄ - (2, 0)) =
            det2 ((0, 0) - w₄) ((2, 0) - w₄) := by unfold det2; simp; ring
        linarith [hccw'.2.2.2]
      · have h := hdet_r (0, 0) w₄ w₃
        rw [h2] at h; rw [h]
        have : -det2 (w₄ - (0, 0)) (w₃ - (0, 0)) =
            det2 (w₄ - w₃) ((0, 0) - w₃) := by unfold det2; simp; ring
        linarith [hccw'.2.2.1]
      · have h := hdet_r w₄ w₃ (2, 0)
        rw [h0] at h; rw [h]
        have : -det2 (w₃ - w₄) ((2, 0) - w₄) =
            det2 (w₃ - (2, 0)) (w₄ - (2, 0)) := by unfold det2; simp; ring
        linarith [hccw'.2.1]
      · have h := hdet_r w₃ (2, 0) (0, 0)
        rw [h0, h2] at h; rw [h]
        have : -det2 ((2, 0) - w₃) ((0, 0) - w₃) =
            det2 ((2, 0) - (0, 0)) (w₃ - (0, 0)) := by unfold det2; simp; ring
        linarith [hccw'.1]
    have hRefl_sub : Refl.apply '' K' ⊆ convexHull ℝ ({(0, 0), (2, 0), Refl.apply w₄, Refl.apply w₃} : Set (ℝ × ℝ)) := by
      have h1 := Set.image_mono (f := Refl.apply) hsub'
      rw [Refl.image_convexHull] at h1
      have himg : Refl.apply '' ({(0, 0), (2, 0), w₃, w₄} : Set (ℝ × ℝ)) =
          {(0, 0), (2, 0), Refl.apply w₄, Refl.apply w₃} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
          · right; left; rw [hRefl_apply]; norm_num
          · left; rw [hRefl_apply]; norm_num
          · right; right; right; rfl
          · right; right; left; rfl
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨(2, 0), Or.inr (Or.inl rfl), by rw [hRefl_apply]; norm_num⟩
          · exact ⟨(0, 0), Or.inl rfl, by rw [hRefl_apply]; norm_num⟩
          · exact ⟨w₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
          · exact ⟨w₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      rwa [himg] at h1
    have hRefl_min : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
        Refl.apply '' K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) ≤ quadArea u₁ u₂ u₃ u₄ := by
      intro u₁ u₂ u₃ u₄ hu
      have hK'_sub : K' ⊆ convexHull ℝ ({Refl.apply u₁, Refl.apply u₂, Refl.apply u₃, Refl.apply u₄} : Set (ℝ × ℝ)) := by
        intro x hx
        have h1 : Refl.apply (Refl.apply x) ∈ Refl.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
          ⟨Refl.apply x, hu ⟨x, hx, rfl⟩, rfl⟩
        rw [hRefl_invol, Refl.image_convexHull] at h1
        have himg : Refl.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
            {Refl.apply u₁, Refl.apply u₂, Refl.apply u₃, Refl.apply u₄} := by
          ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨u₁, Or.inl rfl, rfl⟩
            · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
            · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        rwa [himg] at h1
      have hle := hmin' _ _ _ _ hK'_sub
      have hq1 : quadArea (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) = quadArea (0, 0) (2, 0) w₃ w₄ := by
        have h0 : Refl.apply (2, 0) = (0, 0) := by rw [hRefl_apply]; norm_num
        have h2 : Refl.apply (0, 0) = (2, 0) := by rw [hRefl_apply]; norm_num
        have h := Refl.quadArea_map (2, 0) (0, 0) w₄ w₃
        rw [h0, h2, hRefl_det, one_mul] at h
        rw [h, quadArea_perm_12, quadArea_perm_34]
      have hq2 : quadArea (Refl.apply u₁) (Refl.apply u₂) (Refl.apply u₃) (Refl.apply u₄) =
          quadArea u₁ u₂ u₃ u₄ := by
        rw [Refl.quadArea_map, hRefl_det, one_mul]
      linarith
    have hRefl_left : ∀ z ∈ Refl.apply '' K', z.2 = 0 → z.1 < 1 := by
      rintro z ⟨x, hx, rfl⟩ hy
      rw [hRefl_apply] at hy ⊢
      linarith [hR x hx hy]
    exact midpoint_perturbation_absurd (Refl.body_image hK') hRefl_ccw hRefl_sub hRefl_min hRefl_left


end KuperbergQuadrilateral
