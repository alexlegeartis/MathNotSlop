module
public import MinQuadBase

set_option autoImplicit false
@[expose] public section
namespace KuperbergQuadrilateral
open MeasureTheory Set
open scoped Pointwise

/-- Cutting off a corner of a minimal circumscribed triangle produces a strictly smaller 4-gon. -/
lemma cut_corner_of_min_tri {K : Set (ℝ × ℝ)}
    {v₁ v₂ v₃ : ℝ × ℝ} {f : StrongDual ℝ (ℝ × ℝ)} {c : ℝ}
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      triArea v₁ v₂ v₃ ≤ quadArea u₁ u₂ u₃ u₄)
    (htri_pos : 0 < triArea v₁ v₂ v₃)
    (hfK : ∀ x ∈ K, f x < c) (hfv1 : c < f v₁) (hf2 : f v₂ < c) (hf3 : f v₃ < c) : False := by
  -- Both f v₂ < c and f v₃ < c: cut off corner v₁ to obtain a strictly smaller 4-gon!
  set lam : ℝ := (f v₁ - c) / (f v₁ - f v₂)
  set mu : ℝ := (f v₁ - c) / (f v₁ - f v₃)
  have hf12 : 0 < f v₁ - f v₂ := by linarith
  have hf13 : 0 < f v₁ - f v₃ := by linarith
  have hlam_pos : 0 < lam := div_pos (by linarith) hf12
  have hlam_lt : lam < 1 := (div_lt_one hf12).mpr (by linarith)
  have hmu_pos : 0 < mu := div_pos (by linarith) hf13
  have hmu_lt : mu < 1 := (div_lt_one hf13).mpr (by linarith)
  set u₂ : ℝ × ℝ := (1 - lam) • v₁ + lam • v₂
  set u₃ : ℝ × ℝ := (1 - mu) • v₁ + mu • v₃
  have hsub_q : K ⊆ convexHull ℝ ({u₂, v₂, v₃, u₃} : Set (ℝ × ℝ)) := by
    intro x hx
    have hx' := hsub hx
    rw [convexHull_triple_eq_image] at hx'
    rcases hx' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hxeq⟩
    set w₁ : ℝ := 1 - w₂ - w₃
    have hw₁ : 0 ≤ w₁ := by linarith
    have hxcomb : x = w₁ • v₁ + w₂ • v₂ + w₃ • v₃ := by
      rw [← hxeq]; ext <;> simp [mkLin2, w₁] <;> ring
    have hfx : w₁ * f v₁ + w₂ * f v₂ + w₃ * f v₃ < c := by
      have hfx' := hfK x hx
      rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul] at hfx'
      simpa [smul_eq_mul] using hfx'
    have h1l : 0 < 1 - lam := by linarith
    have h1m : 0 < 1 - mu := by linarith
    have hc2 : 0 < c - f v₂ := by linarith
    have hc3 : 0 < c - f v₃ := by linarith
    have hSpos : 0 < w₂ * (c - f v₂) + w₃ * (c - f v₃) := by
      have : w₁ * (f v₁ - c) < w₂ * (c - f v₂) + w₃ * (c - f v₃) := by
        nlinarith [hfx]
      nlinarith [hw₁, hfv1]
    set S := w₂ * (c - f v₂) + w₃ * (c - f v₃)
    set a : ℝ := w₁ * (w₂ * (c - f v₂)) / S
    set b : ℝ := w₁ * (w₃ * (c - f v₃)) / S
    have hab : a + b = w₁ := by
      dsimp [a, b]
      field_simp [hSpos.ne']
      dsimp [S]
    have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hw₁ (mul_nonneg hw₂ hc2.le)) hSpos.le
    have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg hw₁ (mul_nonneg hw₃ hc3.le)) hSpos.le
    have h1l_eq : 1 - lam = (c - f v₂) / (f v₁ - f v₂) := by
      dsimp [lam]; field_simp [hf12.ne']; ring
    have h1m_eq : 1 - mu = (c - f v₃) / (f v₁ - f v₃) := by
      dsimp [mu]; field_simp [hf13.ne']; ring
    have hlam_ratio : lam / (1 - lam) = (f v₁ - c) / (c - f v₂) := by
      rw [h1l_eq]; dsimp [lam]; field_simp [hf12.ne', hc2.ne']
    have hmu_ratio : mu / (1 - mu) = (f v₁ - c) / (c - f v₃) := by
      rw [h1m_eq]; dsimp [mu]; field_simp [hf13.ne', hc3.ne']
    have hwa : a * (lam / (1 - lam)) ≤ w₂ := by
      rw [hlam_ratio]
      have h1 : a * ((f v₁ - c) / (c - f v₂)) = w₂ * (w₁ * (f v₁ - c) / S) := by
        dsimp [a]; field_simp [hSpos.ne', hc2.ne']
      rw [h1]
      have hfrac : w₁ * (f v₁ - c) / S ≤ 1 := by
        rw [div_le_one hSpos]; dsimp [S]; nlinarith [hfx]
      nlinarith
    have hwb : b * (mu / (1 - mu)) ≤ w₃ := by
      rw [hmu_ratio]
      have h1 : b * ((f v₁ - c) / (c - f v₃)) = w₃ * (w₁ * (f v₁ - c) / S) := by
        dsimp [b]; field_simp [hSpos.ne', hc3.ne']
      rw [h1]
      have hfrac : w₁ * (f v₁ - c) / S ≤ 1 := by
        rw [div_le_one hSpos]; dsimp [S]; nlinarith [hfx]
      nlinarith
    rw [mem_convexHull_quad_iff]
    refine ⟨a / (1 - lam), w₂ - a * (lam / (1 - lam)), w₃ - b * (mu / (1 - mu)), b / (1 - mu),
      div_nonneg ha_nn h1l.le, by linarith, by linarith, div_nonneg hb_nn h1m.le, ?_, ?_⟩
    · have : a / (1 - lam) - a * (lam / (1 - lam)) = a := by field_simp [h1l.ne']
      have : b / (1 - mu) - b * (mu / (1 - mu)) = b := by field_simp [h1m.ne']
      linarith
    · rw [hxcomb]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, u₂, u₃]
        have h1 : a / (1 - lam) * ((1 - lam) * v₁.1 + lam * v₂.1) - a * (lam / (1 - lam)) * v₂.1 =
            a * v₁.1 := by field_simp [h1l.ne']; ring
        have h2 : b / (1 - mu) * ((1 - mu) * v₁.1 + mu * v₃.1) - b * (mu / (1 - mu)) * v₃.1 =
            b * v₁.1 := by field_simp [h1m.ne']; ring
        have h3 : (a + b) * v₁.1 = w₁ * v₁.1 := by rw [hab]
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u₂, u₃]
        have h1 : a / (1 - lam) * ((1 - lam) * v₁.2 + lam * v₂.2) - a * (lam / (1 - lam)) * v₂.2 =
            a * v₁.2 := by field_simp [h1l.ne']; ring
        have h2 : b / (1 - mu) * ((1 - mu) * v₁.2 + mu * v₃.2) - b * (mu / (1 - mu)) * v₃.2 =
            b * v₁.2 := by field_simp [h1m.ne']; ring
        have h3 : (a + b) * v₁.2 = w₁ * v₁.2 := by rw [hab]
        linarith
  -- Compute quadArea u₂ v₂ v₃ u₃ = (1 - lam * mu) * triArea v₁ v₂ v₃ < triArea v₁ v₂ v₃
  have hq_area : quadArea u₂ v₂ v₃ u₃ = (1 - lam * mu) * triArea v₁ v₂ v₃ := by
    set D := det2 (v₂ - v₁) (v₃ - v₁)
    have hd1 : det2 (v₂ - u₂) (v₃ - u₂) = (1 - lam) * D := by
      unfold D det2
      simp only [u₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd2 : det2 (v₂ - u₂) (u₃ - u₂) = (1 - lam) * mu * D := by
      unfold D det2
      simp only [u₂, u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd3 : det2 (v₃ - u₂) (u₃ - u₂) = (1 - mu) * lam * D := by
      unfold D det2
      simp only [u₂, u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd4 : det2 (v₃ - v₂) (u₃ - v₂) = (1 - mu) * D := by
      unfold D det2
      simp only [u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h1l_pos : 0 < 1 - lam := by linarith [hlam_lt]
    have h1m_pos : 0 < 1 - mu := by linarith [hmu_lt]
    unfold quadArea triArea
    rw [hd1, hd2, hd3, hd4]
    simp only [abs_mul, abs_of_pos h1l_pos, abs_of_pos h1m_pos,
      abs_of_pos hlam_pos, abs_of_pos hmu_pos]
    dsimp [D]; ring
  have hlt : quadArea u₂ v₂ v₃ u₃ < triArea v₁ v₂ v₃ := by
    rw [hq_area]
    have hpos : 0 < lam * mu := mul_pos hlam_pos hmu_pos
    exact mul_lt_of_lt_one_left htri_pos (by linarith only [hpos])
  exact not_le_of_gt hlt (hmin u₂ v₂ v₃ u₃ hsub_q)


lemma vertex_mem_of_min_tri {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {v₁ v₂ v₃ : ℝ × ℝ}
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      triArea v₁ v₂ v₃ ≤ quadArea u₁ u₂ u₃ u₄) :
    v₁ ∈ K := by
  by_contra hv1
  have htri_pos : 0 < triArea v₁ v₂ v₃ := by
    have hvol : 0 < volume (convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ))) :=
      lt_of_lt_of_le (volume_body_pos hK) (measure_mono hsub)
    rw [volume_triangle] at hvol
    exact ENNReal.ofReal_pos.mp hvol
  -- Separate v₁ from the compact convex set K
  rcases geometric_hahn_banach_closed_point hK.1 hK.2.1.isClosed hv1 with ⟨f, c, hfK, hfv1⟩
  have hne : K.Nonempty := hK.2.2.mono interior_subset
  rcases hne with ⟨x₀, hx₀⟩
  -- At least one of v₂, v₃ must satisfy f < c
  have hnotboth : ¬(c ≤ f v₂ ∧ c ≤ f v₃) := by
    rintro ⟨hf2, hf3⟩
    have hx₀' := hsub hx₀
    rw [convexHull_triple_eq_image] at hx₀'
    rcases hx₀' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hx₀eq⟩
    have hlin : f x₀ = (1 - w₂ - w₃) * f v₁ + w₂ * f v₂ + w₃ * f v₃ := by
      have hxcomb : x₀ = (1 - w₂ - w₃) • v₁ + w₂ • v₂ + w₃ • v₃ := by
        rw [← hx₀eq]; ext <;> simp [mkLin2] <;> ring
      rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul]
      simp [smul_eq_mul]
    have hge : c ≤ f x₀ := by nlinarith [hfv1, hf2, hf3]
    linarith [hfK x₀ hx₀]
  -- Helper: cut off two vertices (f v₁ > c, f v₂ ≥ c, f v₃ < c) -> smaller triangle!
  have hcut_two : ∀ {a b d : ℝ × ℝ},
      K ⊆ convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) →
      triArea a b d = triArea v₁ v₂ v₃ →
      c < f a → c ≤ f b → f d < c → False := by
    intro a b d hsub' harea' hfa hfb hfd
    set lam1 : ℝ := (f a - c) / (f a - f d)
    set lam2 : ℝ := (f b - c) / (f b - f d)
    have hfad : 0 < f a - f d := by linarith
    have hfbd : 0 < f b - f d := by linarith
    have hlam1_pos : 0 < lam1 := div_pos (by linarith) hfad
    have hlam1_lt : lam1 < 1 := (div_lt_one hfad).mpr (by linarith)
    have hlam2_nn : 0 ≤ lam2 := div_nonneg (by linarith) hfbd.le
    have hlam2_lt : lam2 < 1 := (div_lt_one hfbd).mpr (by linarith)
    set u₁ : ℝ × ℝ := (1 - lam1) • a + lam1 • d
    set u₂ : ℝ × ℝ := (1 - lam2) • b + lam2 • d
    have hsub_u : K ⊆ convexHull ℝ ({u₁, u₂, d, d} : Set (ℝ × ℝ)) := by
      intro x hx
      have hx' := hsub' hx
      rw [convexHull_triple_eq_image] at hx'
      rcases hx' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hxeq⟩
      set w₁ : ℝ := 1 - w₂ - w₃
      have hw₁ : 0 ≤ w₁ := by linarith
      have hxcomb : x = w₁ • a + w₂ • b + w₃ • d := by
        rw [← hxeq]; ext <;> simp [mkLin2, w₁] <;> ring
      have hfx : w₁ * f a + w₂ * f b + w₃ * f d < c := by
        have hfx' := hfK x hx
        rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul] at hfx'
        simpa [smul_eq_mul] using hfx'
      have h1l1 : 0 < 1 - lam1 := by linarith
      have h1l2 : 0 < 1 - lam2 := by linarith
      set α₁ : ℝ := w₁ / (1 - lam1)
      set α₂ : ℝ := w₂ / (1 - lam2)
      set α₃ : ℝ := 1 - α₁ - α₂
      have hα₁ : 0 ≤ α₁ := div_nonneg hw₁ h1l1.le
      have hα₂ : 0 ≤ α₂ := div_nonneg hw₂ h1l2.le
      have h1l1_eq : 1 - lam1 = (c - f d) / (f a - f d) := by
        dsimp [lam1]; field_simp [hfad.ne']; ring
      have h1l2_eq : 1 - lam2 = (c - f d) / (f b - f d) := by
        dsimp [lam2]; field_simp [hfbd.ne']; ring
      have hα₃ : 0 ≤ α₃ := by
        have hcfd : 0 < c - f d := by linarith
        have hEq : α₃ = (c - (w₁ * f a + w₂ * f b + w₃ * f d)) / (c - f d) := by
          dsimp [α₃, α₁, α₂]
          rw [h1l1_eq, h1l2_eq]
          field_simp [hcfd.ne', hfad.ne', hfbd.ne']
          dsimp [w₁]; ring
        rw [hEq]
        exact div_nonneg (by linarith) hcfd.le
      rw [mem_convexHull_quad_iff]
      refine ⟨α₁, α₂, α₃, 0, hα₁, hα₂, hα₃, le_rfl, by dsimp [α₃]; ring, ?_⟩
      have hcomb_eq : x = α₁ • u₁ + α₂ • u₂ + α₃ • d := by
        rw [hxcomb]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, u₁, u₂]
          dsimp [α₃, α₁, α₂]; field_simp [h1l1.ne', h1l2.ne']; dsimp [w₁]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u₁, u₂]
          dsimp [α₃, α₁, α₂]; field_simp [h1l1.ne', h1l2.ne']; dsimp [w₁]; ring
      simpa using hcomb_eq
    have hq_area : quadArea u₁ u₂ d d = (1 - lam1) * (1 - lam2) * triArea a b d := by
      have hvol : volume (convexHull ℝ ({u₁, u₂, d, d} : Set (ℝ × ℝ))) =
          volume (convexHull ℝ ({u₁, u₂, d} : Set (ℝ × ℝ))) := by
        congr 1; ext z; simp
      rw [volume_quad_formula, volume_triangle] at hvol
      have hqa : quadArea u₁ u₂ d d = triArea u₁ u₂ d :=
        (ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (triArea_nonneg _ _ _)).mp hvol
      rw [hqa]
      unfold triArea det2
      have hdet_eq : ((u₂.1 - u₁.1) * (d.2 - u₁.2) - (u₂.2 - u₁.2) * (d.1 - u₁.1)) =
          (1 - lam1) * (1 - lam2) * ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) := by
        simp only [u₁, u₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      simp only [Prod.fst_sub, Prod.snd_sub, hdet_eq, abs_mul,
        abs_of_pos (by linarith : 0 < 1 - lam1), abs_of_pos (by linarith : 0 < 1 - lam2)]
      ring
    have hlt : quadArea u₁ u₂ d d < triArea v₁ v₂ v₃ := by
      rw [hq_area, harea']
      have hprod_lt : (1 - lam1) * (1 - lam2) < 1 := by nlinarith
      nlinarith
    linarith [hmin u₁ u₂ d d hsub_u]
  by_cases hf2 : c ≤ f v₂
  · have hf3 : f v₃ < c := by by_contra h; exact hnotboth ⟨hf2, not_lt.mp h⟩
    exact hcut_two hsub rfl hfv1 hf2 hf3
  · push Not at hf2
    by_cases hf3 : c ≤ f v₃
    · have hperm : convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)) =
          convexHull ℝ ({v₁, v₃, v₂} : Set (ℝ × ℝ)) := by
        congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hcut_two (hperm ▸ hsub) (triArea_comm_23 v₁ v₂ v₃) hfv1 hf3 hf2
    · push Not at hf3
      exact cut_corner_of_min_tri hsub hmin htri_pos hfK hfv1 hf2 hf3

/-- A proper CCW convex quadrilateral has all four oriented corner determinants positive. -/
def IsProperCCWQuad (v₁ v₂ v₃ v₄ : ℝ × ℝ) : Prop :=
  0 < det2 (v₂ - v₁) (v₃ - v₁) ∧
  0 < det2 (v₃ - v₂) (v₄ - v₂) ∧
  0 < det2 (v₄ - v₃) (v₁ - v₃) ∧
  0 < det2 (v₁ - v₄) (v₂ - v₄)

/-- Any point of `ℝ × ℝ` satisfying the four CCW inward edge inequalities of a proper CCW
quadrilateral lies in its convex hull. -/
lemma mem_convexHull_of_ccw_halfplanes {v₁ v₂ v₃ v₄ z : ℝ × ℝ}
    (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄)
    (h12 : 0 ≤ det2 (v₂ - v₁) (z - v₁))
    (h23 : 0 ≤ det2 (v₃ - v₂) (z - v₂))
    (h34 : 0 ≤ det2 (v₄ - v₃) (z - v₃))
    (h41 : 0 ≤ det2 (v₁ - v₄) (z - v₄)) :
    z ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := by
  -- Split along diagonal v₁ v₃
  by_cases hdiag : 0 ≤ det2 (v₃ - v₁) (z - v₁)
  · -- z lies in triangle (v₁, v₃, v₄) (which is CCW since det2(v₃ - v₁, v₄ - v₁) = det2(v₄-v₃, v₁-v₃) > 0)
    have hD : 0 < det2 (v₃ - v₁) (v₄ - v₁) := by
      have : det2 (v₃ - v₁) (v₄ - v₁) = det2 (v₄ - v₃) (v₁ - v₃) := by unfold det2; simp; ring
      linarith [hccw.2.2.1]
    set D := det2 (v₃ - v₁) (v₄ - v₁)
    set w₃ := det2 (z - v₁) (v₄ - v₁) / D
    set w₄ := det2 (v₃ - v₁) (z - v₁) / D
    set w₁ := 1 - w₃ - w₄
    have hw₃ : 0 ≤ w₃ := by
      apply div_nonneg _ hD.le
      have : det2 (z - v₁) (v₄ - v₁) = det2 (v₁ - v₄) (z - v₄) := by unfold det2; simp; ring
      linarith
    have hw₄ : 0 ≤ w₄ := div_nonneg hdiag hD.le
    have hw₁ : 0 ≤ w₁ := by
      have : w₁ = det2 (v₄ - v₃) (z - v₃) / D := by
        apply mul_right_cancel₀ hD.ne'
        dsimp only [w₁, w₃, w₄]
        rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne',
          div_mul_cancel₀ _ hD.ne']
        dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact div_nonneg h34 hD.le
    rw [mem_convexHull_quad_iff]
    refine ⟨w₁, 0, w₃, w₄, hw₁, le_rfl, hw₃, hw₄, by dsimp [w₁]; ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₃, w₄]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₃, w₄]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  · -- z lies in triangle (v₁, v₂, v₃)
    push Not at hdiag
    have hD : 0 < det2 (v₂ - v₁) (v₃ - v₁) := hccw.1
    set D := det2 (v₂ - v₁) (v₃ - v₁)
    set w₂ := det2 (z - v₁) (v₃ - v₁) / D
    set w₃ := det2 (v₂ - v₁) (z - v₁) / D
    set w₁ := 1 - w₂ - w₃
    have hw₂ : 0 ≤ w₂ := by
      apply div_nonneg _ hD.le
      have : det2 (z - v₁) (v₃ - v₁) = -det2 (v₃ - v₁) (z - v₁) := by unfold det2; ring
      linarith
    have hw₃ : 0 ≤ w₃ := div_nonneg h12 hD.le
    have hw₁ : 0 ≤ w₁ := by
      have : w₁ = det2 (v₃ - v₂) (z - v₂) / D := by
        apply mul_right_cancel₀ hD.ne'
        dsimp only [w₁, w₂, w₃]
        rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne',
          div_mul_cancel₀ _ hD.ne']
        dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact div_nonneg h23 hD.le
    rw [mem_convexHull_quad_iff]
    refine ⟨w₁, w₂, w₃, 0, hw₁, hw₂, hw₃, le_rfl, by dsimp [w₁]; ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₂, w₃]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₂, w₃]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- Exact area of a proper CCW quadrilateral: sum of its two diagonal triangles. -/
lemma quadArea_of_ccw {v₁ v₂ v₃ v₄ : ℝ × ℝ} (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄) :
    quadArea v₁ v₂ v₃ v₄ = (det2 (v₂ - v₁) (v₃ - v₁) + det2 (v₃ - v₁) (v₄ - v₁)) / 2 := by
  have hd123 : 0 < det2 (v₂ - v₁) (v₃ - v₁) := hccw.1
  have hd234 : 0 < det2 (v₃ - v₂) (v₄ - v₂) := hccw.2.1
  have hd134 : 0 < det2 (v₃ - v₁) (v₄ - v₁) := by
    have : det2 (v₃ - v₁) (v₄ - v₁) = det2 (v₄ - v₃) (v₁ - v₃) := by unfold det2; simp; ring
    linarith [hccw.2.2.1]
  have hd124 : 0 < det2 (v₂ - v₁) (v₄ - v₁) := by
    have : det2 (v₂ - v₁) (v₄ - v₁) = det2 (v₁ - v₄) (v₂ - v₄) := by unfold det2; simp; ring
    linarith [hccw.2.2.2]
  have hsum : det2 (v₂ - v₁) (v₃ - v₁) + det2 (v₃ - v₁) (v₄ - v₁) =
      det2 (v₂ - v₁) (v₄ - v₁) + det2 (v₃ - v₂) (v₄ - v₂) := by
    unfold det2; simp; ring
  unfold quadArea triArea
  rw [abs_of_pos hd123, abs_of_pos hd124, abs_of_pos hd134, abs_of_pos hd234]
  linarith


end KuperbergQuadrilateral
