module
public import MinQuadCross

set_option autoImplicit false
@[expose] public section
namespace KuperbergQuadrilateral
open MeasureTheory Set
open scoped Pointwise
/-- **Master Reduction Theorem**: Every planar convex body `K ⊆ ℝ × ℝ` either admits a
circumscribed quadrilateral of area at most `volume K` (occurring when a minimum-area circumscribed
quadrilateral degenerates to a triangle), or admits an invertible affine image `K'` with
`[-1, 1]² ⊆ K'`, satisfying the Cross Lemma `∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1`, such that every
circumscribed quadrilateral of `K'` has area at least `8` and `K` admits a circumscribed
quadrilateral of area `8 / scale` (where `volume K' = ENNReal.ofReal scale * volume K`). -/
theorem normalized_reduction_or_triangle {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    (∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) ≤ volume K) ∨
    (∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
      0 < scale ∧
      IsPlanarConvexBody K' ∧
      volume K' = ENNReal.ofReal scale * volume K ∧
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
      (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
      (∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
        K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale))) := by
  rcases exists_min_circumscribed_quad hK with ⟨v₁, v₂, v₃, v₄, hsub, hmin⟩
  -- Helper: if K ⊆ conv{a, b, c} and triArea a b c ≤ quadArea for all circumscribed quads, then Left!
  have htri_case : ∀ {a b c : ℝ × ℝ},
      K ⊆ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) →
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        triArea a b c ≤ quadArea u₁ u₂ u₃ u₄) →
      ∃ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K := by
    intro a b c hsub_t hmin_t
    have ha : a ∈ K := vertex_mem_of_min_tri hK hsub_t hmin_t
    have hb : b ∈ K := by
      have h1 : K ⊆ convexHull ℝ ({b, a, c} : Set (ℝ × ℝ)) := by
        convert hsub_t using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
          triArea b a c ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
        rw [triArea_comm_12]; exact hmin_t u₁ u₂ u₃ u₄ hu
      exact vertex_mem_of_min_tri hK h1 h2
    have hc : c ∈ K := by
      have h1 : K ⊆ convexHull ℝ ({c, a, b} : Set (ℝ × ℝ)) := by
        convert hsub_t using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
          triArea c a b ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
        rw [triArea_comm_12, triArea_comm_23]; exact hmin_t u₁ u₂ u₃ u₄ hu
      exact vertex_mem_of_min_tri hK h1 h2
    have hrev : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆ K := by
      apply convexHull_min _ hK.1
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    refine ⟨a, b, c, c, ?_, ?_⟩
    · have : ({a, b, c, c} : Set (ℝ × ℝ)) = {a, b, c} := by ext z; simp
      rwa [this]
    · have : ({a, b, c, c} : Set (ℝ × ℝ)) = {a, b, c} := by ext z; simp
      rw [this]; exact measure_mono hrev
  -- Apply Cramer's-rule classification to (v₁, v₂, v₃, v₄)!
  set c₁ := -(det2 (v₃ - v₂) (v₄ - v₂))
  set c₂ := det2 (v₃ - v₁) (v₄ - v₁)
  set c₃ := det2 (v₄ - v₁) (v₂ - v₁)
  set c₄ := det2 (v₂ - v₁) (v₃ - v₁)
  have hcsum : c₁ + c₂ + c₃ + c₄ = 0 := by dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcx : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 + c₄ * v₄.1 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcy : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 + c₄ * v₄.2 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hQpos : 0 < quadArea v₁ v₂ v₃ v₄ := by
    have hvol : 0 < volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) :=
      lt_of_lt_of_le (volume_body_pos hK) (measure_mono hsub)
    rw [volume_quad_formula] at hvol
    exact ENNReal.ofReal_pos.mp hvol
  -- Helper: if one vertex lies in the convex hull of the other three, we get the Left (triangle) case!
  have hdom_tri : ∀ {a₁ a₂ a₃ a₄ : ℝ} {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {p₁, p₂, p₃, p₄} →
      quadArea v₁ v₂ v₃ v₄ = quadArea p₁ p₂ p₃ p₄ →
      a₁ + a₂ + a₃ + a₄ = 0 →
      a₁ * p₁.1 + a₂ * p₂.1 + a₃ * p₃.1 + a₄ * p₄.1 = 0 →
      a₁ * p₁.2 + a₂ * p₂.2 + a₃ * p₃.2 + a₄ * p₄.2 = 0 →
      ((0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₄ < 0) ∨ (a₁ ≤ 0 ∧ a₂ ≤ 0 ∧ a₃ ≤ 0 ∧ 0 < a₄)) →
      ∃ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K := by
    intro a₁ a₂ a₃ a₄ p₁ p₂ p₃ p₄ hset hqa hs hx hy hsign
    have hp4 : p₄ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
      rcases hsign with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have hd : 0 < -a₄ := by linarith
        have ha4ne : a₄ ≠ 0 := ne_of_lt h4
        apply mem_convexHull_triple_of_weights (w₁ := a₁ / (-a₄)) (w₂ := a₂ / (-a₄)) (w₃ := a₃ / (-a₄))
          (div_nonneg h1 hd.le) (div_nonneg h2 hd.le) (div_nonneg h3 hd.le)
          (by field_simp [ha4ne]; linarith)
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [ha4ne]; linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [ha4ne]; linarith
      · apply mem_convexHull_triple_of_weights (w₁ := (-a₁) / a₄) (w₂ := (-a₂) / a₄) (w₃ := (-a₃) / a₄)
          (div_nonneg (by linarith) h4.le) (div_nonneg (by linarith) h4.le)
          (div_nonneg (by linarith) h4.le) (by field_simp [h4.ne']; linarith)
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [h4.ne']; linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [h4.ne']; linarith
    have heq : convexHull ℝ ({p₁, p₂, p₃, p₄} : Set (ℝ × ℝ)) =
        convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
      apply Set.Subset.antisymm
      · apply convexHull_min _ (convex_convexHull ℝ _)
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hp4
      · apply convexHull_mono; intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
    have harea_eq : triArea p₁ p₂ p₃ = quadArea p₁ p₂ p₃ p₄ := by
      have hv := congr_arg volume heq
      rw [volume_quad_formula, volume_triangle] at hv
      exact ((ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (triArea_nonneg _ _ _)).mp hv).symm
    apply htri_case (a := p₁) (b := p₂) (c := p₃)
    · rw [← heq, ← hset]; exact hsub
    · intro u₁ u₂ u₃ u₄ hu; rw [harea_eq, ← hqa]; exact hmin u₁ u₂ u₃ u₄ hu
  -- Helper: from strict crossing signs (c₁, c₃ < 0 and c₂, c₄ > 0, i.e., CCW order p₁ p₂ p₃ p₄), we get Right!
  have hcross_right : ∀ {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {p₁, p₂, p₃, p₄} →
      quadArea v₁ v₂ v₃ v₄ = quadArea p₁ p₂ p₃ p₄ →
      IsProperCCWQuad p₁ p₂ p₃ p₄ →
      (∃ u₁ u₂ u₃ u₄ : ℝ × ℝ,
          K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
          volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K) ∨
      (∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
          0 < scale ∧
          IsPlanarConvexBody K' ∧
          volume K' = ENNReal.ofReal scale * volume K ∧
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
          (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
          (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
            K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
              8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
          (∃ w₁ w₂ w₃ w₄ : ℝ × ℝ,
            K ⊆ convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ)) ∧
            volume (convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ))) =
              ENNReal.ofReal (8 / scale))) := by
    intro p₁ p₂ p₃ p₄ hset hqa hccw
    right
    apply normalized_reduction_of_proper_ccw hK hccw
    · rw [← hset]; exact hsub
    · intro u₁ u₂ u₃ u₄ hu; rw [← hqa]; exact hmin u₁ u₂ u₃ u₄ hu
  -- Case split using Cramer signs
  by_cases hall0 : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0
  · exfalso
    have hq0 : quadArea v₁ v₂ v₃ v₄ = 0 := by
      unfold quadArea triArea
      have hd1 : det2 (v₃ - v₂) (v₄ - v₂) = 0 := by dsimp [c₁] at hall0; linarith [hall0.1]
      have hd2 : det2 (v₃ - v₁) (v₄ - v₁) = 0 := hall0.2.1
      have hd3 : det2 (v₂ - v₁) (v₄ - v₁) = 0 := by
        have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
        linarith [hall0.2.2.1]
      have hd4 : det2 (v₂ - v₁) (v₃ - v₁) = 0 := hall0.2.2.2
      rw [hd4, hd3, hd2, hd1]; simp
    linarith
  by_cases hd4 : (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₄ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ 0 < c₄)
  · left; exact hdom_tri (a₁ := c₁) (a₂ := c₂) (a₃ := c₃) (a₄ := c₄)
      (p₁ := v₁) (p₂ := v₂) (p₃ := v₃) (p₄ := v₄) rfl rfl hcsum hcx hcy hd4
  by_cases hd3 : (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₄ ∧ c₃ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₃)
  · left
    exact hdom_tri (a₁ := c₁) (a₂ := c₂) (a₃ := c₄) (a₄ := c₃)
      (p₁ := v₁) (p₂ := v₂) (p₃ := v₄) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_34 v₁ v₂ v₃ v₄).symm (by linarith only [hcsum]) (by linarith only [hcx])
      (by linarith only [hcy]) hd3
  by_cases hd2 : (0 ≤ c₁ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₂ < 0) ∨ (c₁ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₂)
  · left
    exact hdom_tri (a₁ := c₁) (a₂ := c₃) (a₃ := c₄) (a₄ := c₂)
      (p₁ := v₁) (p₂ := v₃) (p₃ := v₄) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34]) (by linarith only [hcsum])
      (by linarith only [hcx]) (by linarith only [hcy]) hd2
  by_cases hd1 : (0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₁ < 0) ∨ (c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₁)
  · left
    exact hdom_tri (a₁ := c₂) (a₂ := c₃) (a₃ := c₄) (a₄ := c₁)
      (p₁ := v₂) (p₂ := v₃) (p₃ := v₄) (p₄ := v₁)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_12, ← quadArea_perm_23, ← quadArea_perm_34])
      (by linarith only [hcsum]) (by linarith only [hcx]) (by linarith only [hcy]) hd1
  -- Remaining 6 strict crossing sign patterns -> each permutes directly into IsProperCCWQuad!
  have h6 : (0 < c₁ ∧ c₂ < 0 ∧ 0 < c₃ ∧ c₄ < 0) ∨
      (c₁ < 0 ∧ 0 < c₂ ∧ c₃ < 0 ∧ 0 < c₄) ∨
      (0 < c₁ ∧ 0 < c₂ ∧ c₃ < 0 ∧ c₄ < 0) ∨
      (c₁ < 0 ∧ c₂ < 0 ∧ 0 < c₃ ∧ 0 < c₄) ∨
      (0 < c₁ ∧ c₂ < 0 ∧ c₃ < 0 ∧ 0 < c₄) ∨
      (c₁ < 0 ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₄ < 0) := by
    by_contra h
    have hnot : ¬(c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0) := hall0
    -- Use explicit trichotomy via by_cases on signs (zero combinatorial blowup)
    by_cases h1p : 0 < c₁
    · by_cases h2p : 0 < c₂
      · by_cases h3p : 0 < c₃
        · exact hd4 (Or.inl ⟨h1p.le, h2p.le, h3p.le, by linarith⟩)
        · by_cases h4p : 0 < c₄
          · exact hd3 (Or.inl ⟨h1p.le, h2p.le, h4p.le, by linarith⟩)
          · by_cases h3z : c₃ = 0
            · exact hd4 (Or.inl ⟨h1p.le, h2p.le, by linarith, by linarith⟩)
            · by_cases h4z : c₄ = 0
              · exact hd3 (Or.inl ⟨h1p.le, h2p.le, by linarith, by linarith⟩)
              · exact h (Or.inr (Or.inr (Or.inl ⟨h1p, h2p, lt_of_le_of_ne (not_lt.mp h3p) h3z, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)))
      · by_cases h2z : c₂ = 0
        · by_cases h3p : 0 < c₃
          · exact hd4 (Or.inl ⟨h1p.le, by linarith, h3p.le, by linarith⟩)
          · by_cases h4p : 0 < c₄
            · exact hd3 (Or.inl ⟨h1p.le, by linarith, h4p.le, by linarith⟩)
            · exact hd1 (Or.inr ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h1p⟩)
        · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
          by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · exact hd2 (Or.inl ⟨h1p.le, h3p.le, h4p.le, h2n⟩)
            · by_cases h4z : c₄ = 0
              · exact hd2 (Or.inl ⟨h1p.le, h3p.le, by linarith, h2n⟩)
              · exact h (Or.inl ⟨h1p, h2n, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)
          · by_cases h3z : c₃ = 0
            · by_cases h4p : 0 < c₄
              · exact hd2 (Or.inl ⟨h1p.le, by linarith, h4p.le, h2n⟩)
              · exact hd1 (Or.inr ⟨h2n.le, by linarith, not_lt.mp h4p, h1p⟩)
            · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
              by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1p, h2n, h3n, h4p⟩)))))
              · exact hd1 (Or.inr ⟨h2n.le, h3n.le, not_lt.mp h4p, h1p⟩)
    · by_cases h1z : c₁ = 0
      · by_cases h2p : 0 < c₂
        · by_cases h3p : 0 < c₃
          · exact hd4 (Or.inl ⟨by linarith, h2p.le, h3p.le, by linarith⟩)
          · by_cases h4p : 0 < c₄
            · exact hd3 (Or.inl ⟨by linarith, h2p.le, h4p.le, by linarith⟩)
            · exact hd2 (Or.inr ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h2p⟩)
        · by_cases h2z : c₂ = 0
          · by_cases h3p : 0 < c₃
            · exact hd4 (Or.inl ⟨by linarith, by linarith, h3p.le, by linarith⟩)
            · by_cases h3z : c₃ = 0
              · exact hnot ⟨h1z, h2z, h3z, by linarith⟩
              · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
                exact hd4 (Or.inr ⟨by linarith, by linarith, h3n.le, by linarith⟩)
          · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
            by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact hd2 (Or.inl ⟨by linarith, h3p.le, h4p.le, h2n⟩)
              · exact hd3 (Or.inr ⟨by linarith, h2n.le, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨by linarith, h2n.le, not_lt.mp h3p, by linarith⟩)
      · have h1n : c₁ < 0 := lt_of_le_of_ne (not_lt.mp h1p) h1z
        by_cases h2p : 0 < c₂
        · by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · exact hd1 (Or.inl ⟨h2p.le, h3p.le, h4p.le, h1n⟩)
            · by_cases h4z : c₄ = 0
              · exact hd1 (Or.inl ⟨h2p.le, h3p.le, by linarith, h1n⟩)
              · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1n, h2p, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)))))
          · by_cases h3z : c₃ = 0
            · by_cases h4p : 0 < c₄
              · exact hd1 (Or.inl ⟨h2p.le, by linarith, h4p.le, h1n⟩)
              · exact hd2 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h4p, h2p⟩)
            · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
              by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inl ⟨h1n, h2p, h3n, h4p⟩))
              · exact hd2 (Or.inr ⟨h1n.le, h3n.le, not_lt.mp h4p, h2p⟩)
        · by_cases h2z : c₂ = 0
          · by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact hd1 (Or.inl ⟨by linarith, h3p.le, h4p.le, h1n⟩)
              · exact hd3 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h3p, by linarith⟩)
          · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
            by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1n, h2n, h3p, h4p⟩))))
              · exact hd3 (Or.inr ⟨h1n.le, h2n.le, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨h1n.le, h2n.le, not_lt.mp h3p, by linarith⟩)
  -- Each of the 6 crossing patterns corresponds to one CCW cyclic ordering!
  -- Note: IsProperCCWQuad p₁ p₂ p₃ p₄ ⇔ det2(p₂-p₁,p₃-p₁)>0 ∧ det2(p₃-p₂,p₄-p₂)>0 ∧ det2(p₄-p₃,p₁-p₃)>0 ∧ det2(p₁-p₄,p₂-p₄)>0
  -- For (v₁,v₂,v₃,v₄), these four are (c₄, -c₁, c₂, -c₃)! So c₁<0, c₂>0, c₃<0, c₄>0 is CCW (v₁,v₂,v₃,v₄)!
  rcases h6 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- (+, -, +, -) -> reverse to (v₁, v₄, v₃, v₂)
    apply hcross_right (p₁ := v₁) (p₂ := v₄) (p₃ := v₃) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34, ← quadArea_perm_23])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₃ - v₄) (v₂ - v₄) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₂ - v₃) (v₁ - v₃) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₁ - v₂) (v₄ - v₂) = c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
  · -- (-, +, -, +) -> already CCW (v₁, v₂, v₃, v₄)!
    apply hcross_right (p₁ := v₁) (p₂ := v₂) (p₃ := v₃) (p₄ := v₄) rfl rfl
    refine ⟨h4, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₂) (v₄ - v₂) = -c₁ := by dsimp [c₁]; ring
      linarith only [this, h1]
    · have : det2 (v₄ - v₃) (v₁ - v₃) = c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₁ - v₄) (v₂ - v₄) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
  · -- (+, +, -, -) -> CCW is (v₁, v₃, v₂, v₄)!
    apply hcross_right (p₁ := v₁) (p₂ := v₃) (p₃ := v₂) (p₄ := v₄)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_23 v₁ v₂ v₃ v₄).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₂ - v₃) (v₄ - v₃) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₄ - v₂) (v₁ - v₂) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₁ - v₄) (v₃ - v₄) = c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
  · -- (-, -, +, +) -> CCW is (v₁, v₄, v₂, v₃)!
    apply hcross_right (p₁ := v₁) (p₂ := v₄) (p₃ := v₂) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_34, ← quadArea_perm_23])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith only [this, h3]
    · have : det2 (v₂ - v₄) (v₃ - v₄) = -c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₃ - v₂) (v₁ - v₂) = c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₁ - v₃) (v₄ - v₃) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
  · -- (+, -, -, +) -> CCW is (v₁, v₂, v₄, v₃)!
    apply hcross_right (p₁ := v₁) (p₂ := v₂) (p₃ := v₄) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_34 v₁ v₂ v₃ v₄).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₄ - v₂) (v₃ - v₂) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₃ - v₄) (v₁ - v₄) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₁ - v₃) (v₂ - v₃) = c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
  · -- (-, +, +, -) -> CCW is (v₁, v₃, v₄, v₂)!
    apply hcross_right (p₁ := v₁) (p₂ := v₃) (p₃ := v₄) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith only [this, h2]
    · have : det2 (v₄ - v₃) (v₂ - v₃) = -c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₂ - v₄) (v₁ - v₄) = c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₁ - v₂) (v₃ - v₂) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]


#print axioms normalized_reduction_or_triangle

end KuperbergQuadrilateral
