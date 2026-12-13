module

public import PlanarArea

@[expose] public section

namespace KuperbergQuadrilateral
open MeasureTheory Set
/-- Universal exact Lebesgue measure of the convex hull of any four points in `ℝ × ℝ`. -/
theorem volume_quad_formula (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (quadArea v₁ v₂ v₃ v₄) := by
  set c₁ := -(det2 (v₃ - v₂) (v₄ - v₂))
  set c₂ := det2 (v₃ - v₁) (v₄ - v₁)
  set c₃ := det2 (v₄ - v₁) (v₂ - v₁)
  set c₄ := det2 (v₂ - v₁) (v₃ - v₁)
  have hcsum : c₁ + c₂ + c₃ + c₄ = 0 := by dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcx : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 + c₄ * v₄.1 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcy : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 + c₄ * v₄.2 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hmem_of_dom : ∀ {a₁ a₂ a₃ a₄ : ℝ} {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      a₁ + a₂ + a₃ + a₄ = 0 →
      a₁ * p₁.1 + a₂ * p₂.1 + a₃ * p₃.1 + a₄ * p₄.1 = 0 →
      a₁ * p₁.2 + a₂ * p₂.2 + a₃ * p₃.2 + a₄ * p₄.2 = 0 →
      ((0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₄ < 0) ∨ (a₁ ≤ 0 ∧ a₂ ≤ 0 ∧ a₃ ≤ 0 ∧ 0 < a₄)) →
      p₄ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
    intro a₁ a₂ a₃ a₄ p₁ p₂ p₃ p₄ hs hx hy hsign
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
  rcases sign_cases_four hcsum with
    ⟨h1, h2, h3, h4⟩ | hd4 | hd3 | hd2 | hd1 |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- All four determinants vanish (collinear)
    have hd1 : det2 (v₃ - v₂) (v₄ - v₂) = 0 := by dsimp [c₁] at h1; linarith
    have hd2 : det2 (v₃ - v₁) (v₄ - v₁) = 0 := h2
    have hd3 : det2 (v₂ - v₁) (v₄ - v₁) = 0 := by
      have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    have hd4 : det2 (v₂ - v₁) (v₃ - v₁) = 0 := h4
    have hq0 : quadArea v₁ v₂ v₃ v₄ = 0 := by
      unfold quadArea triArea
      rw [hd4, hd3, hd2, hd1]; simp
    rw [hq0, ENNReal.ofReal_zero]
    by_cases hv12 : v₂ = v₁
    · have hsub : convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) =
          convexHull ℝ ({v₁, v₃, v₄} : Set (ℝ × ℝ)) := by
        rw [hv12]; congr 1; ext q; simp
      rw [hsub, volume_triangle]; unfold triArea; rw [hd2]; simp
    · set a := -(v₂.2 - v₁.2)
      set b := v₂.1 - v₁.1
      set c := a * v₁.1 + b * v₁.2
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h
        apply hv12; ext <;> linarith [h.1, h.2]
      apply measure_mono_null _ (volume_line_eq_zero hab (c := c))
      have hconv : Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 = c} := by
        intro p hp q hq s t _ _ hst
        have hp' : a * p.1 + b * p.2 = c := hp
        have hq' : a * q.1 + b * q.2 = c := hq
        change a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) = c
        linear_combination s * hp' + t * hq' + c * hst
      apply convexHull_min _ hconv
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq | hq
      · rw [hq]; rfl
      · rw [hq]; change a * v₂.1 + b * v₂.2 = c; dsimp [a, b, c]; ring
      · rw [hq]; change a * v₃.1 + b * v₃.2 = c
        have : a * v₃.1 + b * v₃.2 - c = c₄ := by dsimp [a, b, c, c₄, det2]; simp; ring
        linarith
      · rw [hq]; change a * v₄.1 + b * v₄.2 = c
        have : a * v₄.1 + b * v₄.2 - c = -c₃ := by dsimp [a, b, c, c₃, det2]; simp; ring
        linarith
  · exact volume_quad_of_mem_triple (hmem_of_dom hcsum hcx hcy hd4)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₂, v₄, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_34]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd3)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₄, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₃ v₄ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd2)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₂, v₃, v₄, v₁} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₂ v₃ v₄ v₁ := by
      rw [← quadArea_perm_12, ← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd1)
  · exact volume_quad_of_crossing h1 h2 h3 h4
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₄, v₃, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₄ v₃ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34, ← quadArea_perm_23]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₃ - v₄) (v₂ - v₄)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₄, v₂, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₄ v₂ v₃ := by
      rw [← quadArea_perm_34, ← quadArea_perm_23]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₂ - v₄) (v₃ - v₄)) = c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₃ - v₁) = c₄ := rfl
      linarith
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₂, v₄} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_23]
    apply volume_quad_of_crossing
    · have : -(det2 (v₂ - v₃) (v₄ - v₃)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₄, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₃ v₄ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₄ - v₃) (v₂ - v₃)) = c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith
    · have : det2 (v₂ - v₁) (v₃ - v₁) = c₄ := rfl
      linarith
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₂, v₄, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_34]
    apply volume_quad_of_crossing
    · have : -(det2 (v₄ - v₂) (v₃ - v₂)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith


#print axioms volume_quad_formula
end KuperbergQuadrilateral
