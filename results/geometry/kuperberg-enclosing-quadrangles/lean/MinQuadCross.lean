module
public import MinQuadMid

set_option autoImplicit false
@[expose] public section
namespace KuperbergQuadrilateral
open MeasureTheory Set
open scoped Pointwise
/-- Varignon parallelogram normalization and Cross Lemma for a proper CCW minimal 4-gon. -/
lemma normalized_reduction_of_proper_ccw {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {a b c d : ℝ × ℝ}
    (hccw : IsProperCCWQuad a b c d)
    (hsub_p : K ⊆ convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ)))
    (hmin_p : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea a b c d ≤ quadArea u₁ u₂ u₃ u₄) :
    ∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
      0 < scale ∧
      IsPlanarConvexBody K' ∧
      volume K' = ENNReal.ofReal scale * volume K ∧
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
      (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
      (∃ w₁ w₂ w₃ w₄ : ℝ × ℝ,
        K ⊆ convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale)) := by
  -- All four edge midpoints belong to K by cyclic application of midpoint_mem_of_min_proper_quad
  have hm1 : ((1 / 2 : ℝ) • (a + b)) ∈ K := midpoint_mem_of_min_proper_quad hK hccw hsub_p hmin_p
  have hm2 : ((1 / 2 : ℝ) • (b + c)) ∈ K := by
    have hccw2 : IsProperCCWQuad b c d a := ⟨hccw.2.1, hccw.2.2.1, hccw.2.2.2, hccw.1⟩
    have hsub2 : K ⊆ convexHull ℝ ({b, c, d, a} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea b c d a ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea b c d a = quadArea a b c d := by
        rw [quadArea_perm_34, quadArea_perm_23, quadArea_perm_12]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw2 hsub2 hmin2
  have hm3 : ((1 / 2 : ℝ) • (c + d)) ∈ K := by
    have hccw3 : IsProperCCWQuad c d a b := ⟨hccw.2.2.1, hccw.2.2.2, hccw.1, hccw.2.1⟩
    have hsub3 : K ⊆ convexHull ℝ ({c, d, a, b} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin3 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea c d a b ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea c d a b = quadArea a b c d := by
        rw [quadArea_perm_34, quadArea_perm_23, quadArea_perm_12,
            quadArea_perm_34, quadArea_perm_23, quadArea_perm_12]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw3 hsub3 hmin3
  have hm4 : ((1 / 2 : ℝ) • (d + a)) ∈ K := by
    have hccw4 : IsProperCCWQuad d a b c := ⟨hccw.2.2.2, hccw.1, hccw.2.1, hccw.2.2.1⟩
    have hsub4 : K ⊆ convexHull ℝ ({d, a, b, c} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin4 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea d a b c ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea d a b c = quadArea a b c d := by
        rw [quadArea_perm_12, quadArea_perm_23, quadArea_perm_34]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw4 hsub4 hmin4
  -- Varignon affine map T₀ sending (0, 0) ↦ center of midpoints, (1, -1) ↦ m₁, (1, 1) ↦ m₂, (-1, 1) ↦ m₃, (-1, -1) ↦ m₄!
  -- Explicitly: m₂ - m₃ = (b - d)/2 = 2•u_vec, m₂ - m₁ = (c - a)/2 = 2•v_vec!
  set center : ℝ × ℝ := ((1 / 4 : ℝ) • (a + b + c + d))
  set uVec : ℝ × ℝ := ((1 / 4 : ℝ) • (b - d))
  set vVec : ℝ × ℝ := ((1 / 4 : ℝ) • (c - a))
  have hQarea : quadArea a b c d = (det2 (b - d) (c - a)) / 2 := by
    rw [quadArea_of_ccw hccw]
    have : det2 (b - a) (c - a) + det2 (c - a) (d - a) = det2 (b - d) (c - a) := by
      unfold det2; simp; ring
    linarith
  have hdet_uv : det2 uVec vVec = quadArea a b c d / 8 := by
    rw [hQarea]; unfold det2; dsimp [uVec, vVec]; simp; ring
  have hQpos : 0 < quadArea a b c d := by
    rw [quadArea_of_ccw hccw]
    have hd134 : 0 < det2 (c - a) (d - a) := by
      have : det2 (c - a) (d - a) = det2 (d - c) (a - c) := by unfold det2; simp; ring
      linarith [hccw.2.2.1]
    linarith [hccw.1]
  have hdet_pos : 0 < det2 uVec vVec := by rw [hdet_uv]; positivity
  let T₀ : Aff2 := ⟨center, uVec, vVec, hdet_pos.ne'⟩
  let T : Aff2 := T₀.inv
  have hT0_m1 : T₀.apply (1, -1) = (1 / 2 : ℝ) • (a + b) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m2 : T₀.apply (1, 1) = (1 / 2 : ℝ) • (b + c) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m3 : T₀.apply (-1, 1) = (1 / 2 : ℝ) • (c + d) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m4 : T₀.apply (-1, -1) = (1 / 2 : ℝ) • (d + a) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hscale_eq : det2 T.u T.v = 8 / quadArea a b c d := by
    have hinv : det2 T.u T.v = (det2 T₀.u T₀.v)⁻¹ := by
      have hd : det2 T₀.u T₀.v ≠ 0 := T₀.hdet
      unfold det2 at hd
      dsimp [T, Aff2.inv, det2]
      field_simp [hd]
    rw [hinv]; change (det2 uVec vVec)⁻¹ = 8 / quadArea a b c d
    rw [hdet_uv]; field_simp [hQpos.ne']
  set scale : ℝ := 8 / quadArea a b c d
  have hscale_pos : 0 < scale := div_pos (by norm_num) hQpos
  set K' : Set (ℝ × ℝ) := T.apply '' K
  have hK' : IsPlanarConvexBody K' := T.body_image hK
  have hvolK' : volume K' = ENNReal.ofReal scale * volume K := by
    rw [T.volume_image, hscale_eq, abs_of_pos hscale_pos]
  have hbox_sub : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' := by
    rw [rect_eq_convexHull_corners (by norm_num) (by norm_num)]
    apply convexHull_min _ hK'.1
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨_, hm4, by rw [← hT0_m4]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm1, by rw [← hT0_m1]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm2, by rw [← hT0_m2]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm3, by rw [← hT0_m3]; exact T₀.inv_apply_apply _⟩
  -- Vertices of Q' = T(Q): let a' = T(a) = (s, t - 2), b' = T(b) = (2 - s, -t),
  -- c' = T(c) = (s, t + 2), d' = T(d) = (-2 - s, -t)!
  set a' := T.apply a; set b' := T.apply b; set c' := T.apply c; set d' := T.apply d
  have hT0_mid : ∀ p q : ℝ × ℝ, T₀.apply ((1 / 2 : ℝ) • (p + q)) = (1 / 2 : ℝ) • (T₀.apply p + T₀.apply q) := by
    intro p q
    unfold Aff2.apply mkLin2
    ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hmid_ab : a' + b' = (2, -2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (a' + b')) = (1 / 2 : ℝ) • (a + b) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (a' + b') = (1, -1) := by
      have := congr_arg T.apply (h1.trans hT0_m1.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  have hmid_bc : b' + c' = (2, 2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (b' + c')) = (1 / 2 : ℝ) • (b + c) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (b' + c') = (1, 1) := by
      have := congr_arg T.apply (h1.trans hT0_m2.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  have hmid_cd : c' + d' = (-2, 2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (c' + d')) = (1 / 2 : ℝ) • (c + d) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (c' + d') = (-1, 1) := by
      have := congr_arg T.apply (h1.trans hT0_m3.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  -- Express a', b', c', d' in terms of s = a'.1 and t = -b'.2!
  set s : ℝ := a'.1
  set t : ℝ := -b'.2
  have ha'_eq : a' = (s, t - 2) := by
    have hx : a'.1 = s := rfl
    have hy : a'.2 + b'.2 = -2 := congr_arg Prod.snd hmid_ab
    exact Prod.ext hx (by dsimp [t]; linarith)
  have hb'_eq : b' = (2 - s, -t) := by
    have hx : a'.1 + b'.1 = 2 := congr_arg Prod.fst hmid_ab
    exact Prod.ext (by dsimp [s]; linarith) (by dsimp [t]; ring)
  have hc'_eq : c' = (s, t + 2) := by
    have hx : b'.1 + c'.1 = 2 := congr_arg Prod.fst hmid_bc
    have hy : b'.2 + c'.2 = 2 := congr_arg Prod.snd hmid_bc
    have hbx : b'.1 = 2 - s := by rw [hb'_eq]
    exact Prod.ext (by linarith) (by dsimp [t]; linarith)
  have hd'_eq : d' = (-2 - s, -t) := by
    have hx : c'.1 + d'.1 = -2 := congr_arg Prod.fst hmid_cd
    have hy : c'.2 + d'.2 = 2 := congr_arg Prod.snd hmid_cd
    have hcx : c'.1 = s := by rw [hc'_eq]
    have hcy : c'.2 = t + 2 := by rw [hc'_eq]
    exact Prod.ext (by linarith) (by linarith)
  -- Orientation preservation gives s, t ∈ (-1, 1)!
  have hT_det2 : ∀ p q r : ℝ × ℝ,
      det2 (T.apply q - T.apply p) (T.apply r - T.apply p) =
        scale * det2 (q - p) (r - p) := by
    intro p q r
    rw [← hscale_eq]; unfold Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hs_lt : s < 1 := by
    have h1 : 0 < det2 (b' - a') (c' - a') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.1
    rw [ha'_eq, hb'_eq, hc'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have ht_gt : -1 < t := by
    have h1 : 0 < det2 (c' - b') (d' - b') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.1
    rw [hb'_eq, hc'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have hs_gt : -1 < s := by
    have h1 : 0 < det2 (d' - c') (a' - c') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.2.1
    rw [ha'_eq, hc'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have ht_lt : t < 1 := by
    have h1 : 0 < det2 (a' - d') (b' - d') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.2.2
    rw [ha'_eq, hb'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  -- Cross Lemma: every point of K' lies inside conv{a', b', c', d'} ⊆ {|x| ≤ 1} ∪ {|y| ≤ 1}.
  have hcross : ∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1 := by
    intro p hp
    have hpQ : p ∈ convexHull ℝ ({a', b', c', d'} : Set (ℝ × ℝ)) := by
      rcases hp with ⟨x, hx, rfl⟩
      have h1 : T.apply x ∈ T.apply '' convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ)) :=
        ⟨x, hsub_p hx, rfl⟩
      rw [T.image_convexHull] at h1
      have himg : T.apply '' ({a, b, c, d} : Set (ℝ × ℝ)) = {a', b', c', d'} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      rwa [himg] at h1
    rw [mem_convexHull_quad_iff] at hpQ
    rcases hpQ with ⟨w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hws, rfl⟩
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    set X : ℝ := w₁ * s + w₂ * (2 - s) + w₃ * s + w₄ * (-2 - s)
    set Y : ℝ := w₁ * (t - 2) + w₂ * (-t) + w₃ * (t + 2) + w₄ * (-t)
    have hNE : (1 + t) * (X - 1) + (1 - s) * (Y - 1) ≤ 0 := by
      have hId : (1 + t) * (X - 1) + (1 - s) * (Y - 1) =
          -(4 * (1 - s) * w₁ + 4 * (1 + t) * w₄) := by
        dsimp [X, Y]; linear_combination (2 + t - s) * hws
      rw [hId]; nlinarith
    have hNW : -(1 + t) * (X + 1) + (1 + s) * (Y - 1) ≤ 0 := by
      have hId : -(1 + t) * (X + 1) + (1 + s) * (Y - 1) =
          -(4 * (1 + s) * w₁ + 4 * (1 + t) * w₂) := by
        dsimp [X, Y]; linear_combination (2 + t + s) * hws
      rw [hId]; nlinarith
    have hSW : -(1 - t) * (X + 1) - (1 + s) * (Y + 1) ≤ 0 := by
      have hId : -(1 - t) * (X + 1) - (1 + s) * (Y + 1) =
          -(4 * (1 - t) * w₂ + 4 * (1 + s) * w₃) := by
        dsimp [X, Y]; linear_combination (2 - t + s) * hws
      rw [hId]; nlinarith
    have hSE : (1 - t) * (X - 1) - (1 - s) * (Y + 1) ≤ 0 := by
      have hId : (1 - t) * (X - 1) - (1 - s) * (Y + 1) =
          -(4 * (1 - s) * w₃ + 4 * (1 - t) * w₄) := by
        dsimp [X, Y]; linear_combination (2 - t - s) * hws
      rw [hId]; nlinarith
    by_contra h
    push Not at h
    rcases h with ⟨hX, hY⟩
    rw [lt_abs] at hX hY
    rcases hX with hXp | hXn <;> rcases hY with hYp | hYn <;> nlinarith
  -- Minimality of 8 for K'
  have hmin_K' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
      K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) → 8 ≤ quadArea u₁ u₂ u₃ u₄ := by
    intro u₁ u₂ u₃ u₄ hu
    have hK_sub : K ⊆ convexHull ℝ ({T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} : Set (ℝ × ℝ)) := by
      intro x hx
      have h1 : T₀.apply (T.apply x) ∈ T₀.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
        ⟨T.apply x, hu ⟨x, hx, rfl⟩, rfl⟩
      rw [T₀.apply_inv_apply, T₀.image_convexHull] at h1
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
      rwa [himg] at h1
    have hle := hmin_p _ _ _ _ hK_sub
    have hmap : quadArea u₁ u₂ u₃ u₄ =
        scale * quadArea (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄) := by
      have hq := T.quadArea_map (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄)
      have hinv : ∀ p, T.apply (T₀.apply p) = p := T₀.inv_apply_apply
      rw [hinv, hinv, hinv, hinv, hscale_eq, abs_of_pos hscale_pos] at hq
      exact hq
    rw [hmap]
    have h8 : scale * quadArea a b c d = 8 := by dsimp [scale]; field_simp [hQpos.ne']
    nlinarith
  have hvolQ : volume (convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale) := by
    rw [volume_quad_formula]
    congr 1; dsimp [scale]; field_simp [hQpos.ne']
  exact ⟨K', scale, hscale_pos, hK', hvolK', hbox_sub, hcross, hmin_K',
    ⟨a, b, c, d, hsub_p, hvolQ⟩⟩


end KuperbergQuadrilateral
