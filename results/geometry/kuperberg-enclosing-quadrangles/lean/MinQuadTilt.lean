module
public import MinQuadTri

set_option autoImplicit false
@[expose] public section
namespace KuperbergQuadrilateral
open MeasureTheory Set
open scoped Pointwise
/-- Algebraic area difference when tilting the base `[(0,0), (2,0)]` along `Y = δ (X - p)`. -/
lemma tilt_area_diff {a b p δ y₁ y₂ : ℝ} {q₃ q₄ : ℝ × ℝ}
    (h1da_ne : 1 - δ * a ≠ 0) (h1db_ne : 1 - δ * b ≠ 0)
    (hy1_eq : (1 - δ * a) * y₁ = -(δ * p)) (hy2_eq : (1 - δ * b) * y₂ = δ * (2 - p))
    (hq3x : q₃.1 = 2 + b * q₃.2) (hq4x : q₄.1 = a * q₄.2)
    (hccw_u : IsProperCCWQuad (a * y₁, y₁) (2 + b * y₂, y₂) q₃ q₄)
    (hccw'' : IsProperCCWQuad (0, 0) (2, 0) q₃ q₄) :
    quadArea (a * y₁, y₁) (2 + b * y₂, y₂) q₃ q₄ - quadArea (0, 0) (2, 0) q₃ q₄ =
      (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) := by
  have hne : 2 * ((1 - δ * a) * (1 - δ * b)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (mul_ne_zero h1da_ne h1db_ne)
  apply mul_right_cancel₀ hne
  rw [quadArea_of_ccw hccw_u, quadArea_of_ccw hccw'']
  have hL : ((det2 ((2 + b * y₂, y₂) - (a * y₁, y₁)) (q₃ - (a * y₁, y₁)) +
        det2 (q₃ - (a * y₁, y₁)) (q₄ - (a * y₁, y₁))) / 2 -
      (det2 ((2, 0) - (0, 0)) (q₃ - (0, 0)) + det2 (q₃ - (0, 0)) (q₄ - (0, 0))) / 2) *
      (2 * ((1 - δ * a) * (1 - δ * b))) =
      ((-2 * y₁ - 2 * y₂ + (a - b) * y₁ * y₂)) * ((1 - δ * a) * (1 - δ * b)) := by
    unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hq3x, hq4x]; ring
  have hR : (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
      (2 * ((1 - δ * a) * (1 - δ * b))) =
      δ * (p ^ 2 * (1 - δ * b) - (2 - p) ^ 2 * (1 - δ * a)) := by
    have h1 : p ^ 2 / (1 - δ * a) * ((1 - δ * a) * (1 - δ * b)) = p ^ 2 * (1 - δ * b) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1da_ne]
    have h2 : (2 - p) ^ 2 / (1 - δ * b) * ((1 - δ * a) * (1 - δ * b)) = (2 - p) ^ 2 * (1 - δ * a) := by
      rw [mul_comm (1 - δ * a), ← mul_assoc, div_mul_cancel₀ _ h1db_ne]
    calc (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
          (2 * ((1 - δ * a) * (1 - δ * b)))
        = δ * ((p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
            ((1 - δ * a) * (1 - δ * b))) := by ring
      _ = δ * (p ^ 2 * (1 - δ * b) - (2 - p) ^ 2 * (1 - δ * a)) := by rw [sub_mul, h1, h2]
  rw [hL, hR]
  linear_combination (-2 * (1 - δ * b)) * hy1_eq + (-2 * (1 - δ * a)) * hy2_eq +
    (a - b) * (y₂ * (1 - δ * b) * hy1_eq + (-(δ * p)) * hy2_eq)

/-- Core perturbation lemma: if `K'' ⊆ conv{(0,0),(2,0),q₃,q₄}` is minimal and `K'' ∩ {Y=0}`
lies strictly to the left of `(1, 0)`, tilting the base yields a strictly smaller 4-gon. -/
lemma midpoint_perturbation_absurd {K'' : Set (ℝ × ℝ)} {q₃ q₄ : ℝ × ℝ}
    (hK'' : IsPlanarConvexBody K'')
    (hccw'' : IsProperCCWQuad (0, 0) (2, 0) q₃ q₄)
    (hsub'' : K'' ⊆ convexHull ℝ ({(0, 0), (2, 0), q₃, q₄} : Set (ℝ × ℝ)))
    (hmin'' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K'' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea (0, 0) (2, 0) q₃ q₄ ≤ quadArea u₁ u₂ u₃ u₄)
    (hleft : ∀ z ∈ K'', z.2 = 0 → z.1 < 1) : False := by
  have hq3y : 0 < q₃.2 := by
    have := hccw''.1; unfold det2 at this; simp at this; linarith
  have hq4y : 0 < q₄.2 := by
    have := hccw''.2.2.2; unfold det2 at this; simp at this; linarith
  -- Every point of K'' has Y ≥ 0 and satisfies the three remaining edge half-plane inequalities
  have hK''_y : ∀ z ∈ K'', 0 ≤ z.2 := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, _, rfl⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hK''_e23 : ∀ z ∈ K'', 0 ≤ det2 (q₃ - (2, 0)) (z - (2, 0)) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h1 : 0 < det2 (q₃ - (2, 0)) ((0, 0) - (2, 0)) := by
      have : det2 (q₃ - (2, 0)) ((0, 0) - (2, 0)) = det2 ((2, 0) - (0, 0)) (q₃ - (0, 0)) := by
        unfold det2; simp; ring
      linarith [hccw''.1]
    have h4 : 0 < det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := hccw''.2.1
    have hlin' : det2 (q₃ - (2, 0)) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - (2, 0)) =
        c1 * (2 * q₃.2) + c4 * det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -(2 * q₃.2) * hcs
    rw [hlin']; nlinarith
  have hK''_e34 : ∀ z ∈ K'', 0 ≤ det2 (q₄ - q₃) (z - q₃) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h1 : 0 < det2 (q₄ - q₃) ((0, 0) - q₃) := hccw''.2.2.1
    have h2 : 0 < det2 (q₄ - q₃) ((2, 0) - q₃) := by
      have : det2 (q₄ - q₃) ((2, 0) - q₃) = det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := by
        unfold det2; simp; ring
      linarith [hccw''.2.1]
    have hlin : det2 (q₄ - q₃) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - q₃) =
        c1 * det2 (q₄ - q₃) ((0, 0) - q₃) + c2 * det2 (q₄ - q₃) ((2, 0) - q₃) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -(q₄.2 * q₃.1 - q₄.1 * q₃.2) * hcs
    rw [hlin]; nlinarith
  have hK''_e41 : ∀ z ∈ K'', 0 ≤ det2 ((0, 0) - q₄) (z - q₄) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h2 : 0 < det2 ((0, 0) - q₄) ((2, 0) - q₄) := hccw''.2.2.2
    have h3 : 0 < det2 ((0, 0) - q₄) (q₃ - q₄) := by
      have : det2 ((0, 0) - q₄) (q₃ - q₄) = det2 (q₄ - q₃) ((0, 0) - q₃) := by
        unfold det2; simp; ring
      linarith [hccw''.2.2.1]
    have hlin : det2 ((0, 0) - q₄) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - q₄) =
        c2 * det2 ((0, 0) - q₄) ((2, 0) - q₄) + c3 * det2 ((0, 0) - q₄) (q₃ - q₄) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]; nlinarith
  -- Find p ∈ (0, 1) strictly to the right of K'' ∩ {Y = 0}
  have hex_p : ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ z ∈ K'', z.2 = 0 → z.1 < p := by
    let S₀ : Set (ℝ × ℝ) := K'' ∩ {z : ℝ × ℝ | z.2 = 0}
    by_cases hS : S₀.Nonempty
    · have hScomp : IsCompact S₀ :=
        hK''.2.1.inter_right (isClosed_eq continuous_snd continuous_const)
      rcases hScomp.exists_isMaxOn hS continuous_fst.continuousOn with ⟨zmax, hzmax, hmax⟩
      have hzm_lt : zmax.1 < 1 := hleft zmax hzmax.1 hzmax.2
      refine ⟨max (1 / 2) ((zmax.1 + 1) / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), ?_⟩
      intro z hz hy
      have hle : z.1 ≤ zmax.1 := hmax ⟨hz, hy⟩
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro z hz hy; exfalso; exact hS ⟨z, hz, hy⟩
  rcases hex_p with ⟨p, hp0, hp1, hp_sep⟩
  -- Find η > 0 such that ∀ z ∈ K'', p ≤ z.1 → η ≤ z.2
  have hex_eta : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K'', p ≤ z.1 → η ≤ z.2 := by
    let C := K'' ∩ {z : ℝ × ℝ | p ≤ z.1}
    by_cases hC : C.Nonempty
    · have hCcomp : IsCompact C :=
        hK''.2.1.inter_right (isClosed_le continuous_const continuous_fst)
      rcases hCcomp.exists_isMinOn hC continuous_snd.continuousOn with ⟨zmin, hzmin, hmin_y⟩
      have hpos : 0 < zmin.2 := by
        rcases (hK''_y zmin hzmin.1).eq_or_lt with h0 | hlt
        · have hpz : p ≤ zmin.1 := hzmin.2
          exfalso; linarith [hp_sep zmin hzmin.1 h0.symm, hpz]
        · exact hlt
      exact ⟨zmin.2, hpos, fun z hz hpx => hmin_y ⟨hz, hpx⟩⟩
    · exact ⟨1, one_pos, fun z hz hpx => (hC ⟨z, hz, hpx⟩).elim⟩
  rcases hex_eta with ⟨η, hη, hη_lb⟩
  -- Find upper bound Mx on X over K''
  set Mx : ℝ := max 2 (max q₃.1 q₄.1)
  have hK''_x : ∀ z ∈ K'', z.1 ≤ Mx := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h0 : (0 : ℝ) ≤ Mx := le_trans (by norm_num) (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ Mx := le_max_left _ _
    have h3 : q₃.1 ≤ Mx := le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : q₄.1 ≤ Mx := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
  -- Edge slopes: v₄ v₁ has equation X = a * Y; v₂ v₃ has equation X = 2 + b * Y
  obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, a * q₄.2 = q₄.1 := ⟨q₄.1 / q₄.2, div_mul_cancel₀ _ hq4y.ne'⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : ℝ, b * q₃.2 = q₃.1 - 2 := ⟨(q₃.1 - 2) / q₃.2, div_mul_cancel₀ _ hq3y.ne'⟩
  have hgap_pos : 0 < (2 - p) ^ 2 - p ^ 2 := by nlinarith
  set Mslope : ℝ := |a| + |b| + 1
  have hMslope_pos : 0 < Mslope := by positivity
  -- Choose δ > 0 small enough for all four conditions simultaneously (kept opaque for fast algebra)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      δ * (Mx - p + 1) ≤ η ∧
      1 / 2 ≤ 1 - δ * a ∧
      1 / 2 ≤ 1 - δ * b ∧
      δ * (2 - p) / (1 - δ * b) < q₃.2 ∧
      p ^ 2 / (1 - δ * a) < (2 - p) ^ 2 / (1 - δ * b) := by
    let δ : ℝ := min (min (η / (Mx - p + 1)) (1 / (2 * Mslope)))
                     (min (q₃.2 / (2 * (2 - p) + 1))
                          (((2 - p) ^ 2 - p ^ 2) / (4 * Mslope * ((2 - p) ^ 2 + p ^ 2))))
    have hMx_pos : 0 < Mx - p + 1 := by
      have : (2 : ℝ) ≤ Mx := le_max_left _ _; linarith
    have hδ_pos : 0 < δ := by
      apply lt_min
      · apply lt_min (div_pos hη hMx_pos) (div_pos one_pos (by positivity))
      · apply lt_min (div_pos hq3y (by linarith)) (div_pos hgap_pos (by positivity))
    have hδ_eta : δ * (Mx - p + 1) ≤ η :=
      (le_div_iff₀ hMx_pos).mp (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_slope : δ * Mslope ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * Mslope) := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Mslope)).mp h1
      linarith
    have h1da_pos : 1 / 2 ≤ 1 - δ * a := by
      have : δ * |a| ≤ δ * Mslope := mul_le_mul_of_nonneg_left (by dsimp [Mslope]; linarith [abs_nonneg b]) hδ_pos.le
      have ha_le : δ * a ≤ δ * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hδ_pos.le
      linarith
    have h1db_pos : 1 / 2 ≤ 1 - δ * b := by
      have : δ * |b| ≤ δ * Mslope := mul_le_mul_of_nonneg_left (by dsimp [Mslope]; linarith [abs_nonneg a]) hδ_pos.le
      have hb_le : δ * b ≤ δ * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hδ_pos.le
      linarith
    have hδ_q3 : δ * (2 - p) / (1 - δ * b) < q₃.2 := by
      have h1 : δ ≤ q₃.2 / (2 * (2 - p) + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ * (2 * (2 - p) + 1) ≤ q₃.2 := (le_div_iff₀ (by linarith)).mp h1
      rw [div_lt_iff₀ (by linarith : 0 < 1 - δ * b)]
      nlinarith
    have hδ_area : p ^ 2 / (1 - δ * a) < (2 - p) ^ 2 / (1 - δ * b) := by
      have h1 : δ ≤ ((2 - p) ^ 2 - p ^ 2) / (4 * Mslope * ((2 - p) ^ 2 + p ^ 2)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ * (4 * Mslope * ((2 - p) ^ 2 + p ^ 2)) ≤ (2 - p) ^ 2 - p ^ 2 :=
        (le_div_iff₀ (by positivity)).mp h1
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have ha_le : a ≤ Mslope := (le_abs_self a).trans (by dsimp [Mslope]; linarith [abs_nonneg b])
      have hb_le : -b ≤ Mslope := by
        have := neg_le_abs b; dsimp [Mslope]; linarith [abs_nonneg a]
      have hbound : δ * (a * (2 - p) ^ 2 - b * p ^ 2) ≤ δ * Mslope * ((2 - p) ^ 2 + p ^ 2) := by
        have : a * (2 - p) ^ 2 - b * p ^ 2 ≤ Mslope * ((2 - p) ^ 2 + p ^ 2) := by
          nlinarith [sq_nonneg (2 - p), sq_nonneg p]
        nlinarith
      nlinarith
    exact ⟨δ, hδ_pos, hδ_eta, h1da_pos, h1db_pos, hδ_q3, hδ_area⟩
  rcases hex_δ with ⟨δ, hδ_pos, hδ_eta, h1da_pos, h1db_pos, hδ_q3, hδ_area⟩
  have h1da_ne : 1 - δ * a ≠ 0 := by linarith
  have h1db_ne : 1 - δ * b ≠ 0 := by linarith
  -- Define the perturbed vertices u₁, u₂ on the extended lines v₄ v₁ and v₂ v₃ (opaque via obtain!)
  obtain ⟨y₁, hy1_def⟩ : ∃ y₁ : ℝ, y₁ = -(δ * p) / (1 - δ * a) := ⟨_, rfl⟩
  obtain ⟨y₂, hy2_def⟩ : ∃ y₂ : ℝ, y₂ = δ * (2 - p) / (1 - δ * b) := ⟨_, rfl⟩
  have hy1_eq : (1 - δ * a) * y₁ = -(δ * p) := by rw [hy1_def, mul_div_cancel₀ _ h1da_ne]
  have hy2_eq : (1 - δ * b) * y₂ = δ * (2 - p) := by rw [hy2_def, mul_div_cancel₀ _ h1db_ne]
  let u₁ : ℝ × ℝ := (a * y₁, y₁)
  let u₂ : ℝ × ℝ := (2 + b * y₂, y₂)
  have hy1_neg : y₁ < 0 := by rw [hy1_def]; exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have hy2_pos : 0 < y₂ := by rw [hy2_def]; exact div_pos (by nlinarith) (by linarith)
  have hy2_lt : y₂ < q₃.2 := by rw [hy2_def]; exact hδ_q3
  -- Note u₁ and u₂ both lie on the tilted line Y = δ * (X - p)
  have hu1_line : y₁ = δ * (u₁.1 - p) := by
    change y₁ = δ * (a * y₁ - p); linarith [hy1_eq]
  have hu2_line : y₂ = δ * (u₂.1 - p) := by
    change y₂ = δ * (2 + b * y₂ - p); linarith [hy2_eq]
  have hu21_x : 0 < u₂.1 - u₁.1 := by
    have h1 : 0 < (2 - p) / (1 - δ * b) := div_pos (by linarith) (by linarith)
    have h2 : 0 < p / (1 - δ * a) := div_pos hp0 (by linarith)
    have hEq : (u₂.1 - u₁.1) * ((1 - δ * a) * (1 - δ * b)) =
        ((2 - p) / (1 - δ * b) + p / (1 - δ * a)) * ((1 - δ * a) * (1 - δ * b)) := by
      have hmul1 : (2 - p) / (1 - δ * b) * ((1 - δ * a) * (1 - δ * b)) = (2 - p) * (1 - δ * a) := by
        rw [mul_comm (1 - δ * a), ← mul_assoc, div_mul_cancel₀ _ h1db_ne]
      have hmul2 : p / (1 - δ * a) * ((1 - δ * a) * (1 - δ * b)) = p * (1 - δ * b) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1da_ne]
      rw [add_mul, hmul1, hmul2]
      change (2 + b * y₂ - a * y₁) * ((1 - δ * a) * (1 - δ * b)) = _
      linear_combination b * (1 - δ * a) * hy2_eq - a * (1 - δ * b) * hy1_eq
    have hne : (1 - δ * a) * (1 - δ * b) ≠ 0 := mul_ne_zero h1da_ne h1db_ne
    have hEq' : u₂.1 - u₁.1 = (2 - p) / (1 - δ * b) + p / (1 - δ * a) := mul_right_cancel₀ hne hEq
    rw [hEq']
    exact add_pos h1 h2
  -- Prove K'' satisfies the tilted half-plane Y ≥ δ * (X - p)
  have hK''_tilt : ∀ z ∈ K'', δ * (z.1 - p) ≤ z.2 := by
    intro z hz
    by_cases hpx : p ≤ z.1
    · have h1 : η ≤ z.2 := hη_lb z hz hpx
      have h2 : z.1 - p ≤ Mx - p + 1 := by linarith only [hK''_x z hz]
      exact (mul_le_mul_of_nonneg_left h2 hδ_pos.le).trans (hδ_eta.trans h1)
    · push Not at hpx
      have : δ * (z.1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (by linarith)
      linarith [hK''_y z hz]
  have hq3x : q₃.1 = 2 + b * q₃.2 := by linarith [hb_eq]
  have hq4x : q₄.1 = a * q₄.2 := ha_eq.symm
  -- Show (u₁, u₂, q₃, q₄) is a proper CCW quad!
  have hccw_u : IsProperCCWQuad u₁ u₂ q₃ q₄ := by
    have hdet_e12 : ∀ z : ℝ × ℝ, det2 (u₂ - u₁) (z - u₁) =
        (u₂.1 - u₁.1) * (z.2 - δ * (z.1 - p)) := by
      intro z
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      have hu1y : u₁.2 = y₁ := rfl
      have hu2y : u₂.2 = y₂ := rfl
      rw [hu1y, hu2y, hu1_line, hu2_line]; ring
    have hdet_e23 : ∀ z : ℝ × ℝ, det2 (q₃ - u₂) (z - u₂) =
        ((q₃.2 - y₂) / q₃.2) * det2 (q₃ - (2, 0)) (z - (2, 0)) := by
      intro z
      apply mul_right_cancel₀ hq3y.ne'
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [mul_right_comm, div_mul_cancel₀ _ hq3y.ne', hq3x]
      change ((2 + b * q₃.2 - (2 + b * y₂)) * (z.2 - y₂) - (q₃.2 - y₂) * (z.1 - (2 + b * y₂))) * q₃.2 = _
      ring
    have hdet_e41 : ∀ z : ℝ × ℝ, det2 (u₁ - q₄) (z - q₄) =
        ((q₄.2 - y₁) / q₄.2) * det2 ((0, 0) - q₄) (z - q₄) := by
      intro z
      apply mul_right_cancel₀ hq4y.ne'
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [mul_right_comm, div_mul_cancel₀ _ hq4y.ne', hq4x]
      change ((a * y₁ - a * q₄.2) * (z.2 - q₄.2) - (y₁ - q₄.2) * (z.1 - a * q₄.2)) * q₄.2 = _
      ring
    have hq3_above : 0 < q₃.2 - δ * (q₃.1 - p) := by
      have : q₃.2 - δ * (q₃.1 - p) = (1 - δ * b) * (q₃.2 - y₂) := by
        rw [hq3x]; linear_combination hy2_eq
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have hdet34_u1 : det2 (q₄ - q₃) (u₁ - q₃) = (1 - y₁ / q₄.2) * det2 (q₄ - q₃) ((0, 0) - q₃) := by
      apply mul_right_cancel₀ hq4y.ne'
      have h1y : (1 - y₁ / q₄.2) * q₄.2 = q₄.2 - y₁ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq4y.ne']
      rw [mul_right_comm, h1y]
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hq4x]
      change ((a * q₄.2 - q₃.1) * (y₁ - q₃.2) - (q₄.2 - q₃.2) * (a * y₁ - q₃.1)) * q₄.2 = _
      ring
    have hdet41_u2 : det2 ((0, 0) - q₄) (u₂ - q₄) =
        (1 - y₂ / q₃.2) * det2 ((0, 0) - q₄) ((2, 0) - q₄) +
        (y₂ / q₃.2) * det2 ((0, 0) - q₄) (q₃ - q₄) := by
      apply mul_right_cancel₀ hq3y.ne'
      have h1y : (1 - y₂ / q₃.2) * q₃.2 = q₃.2 - y₂ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq3y.ne']
      rw [add_mul, mul_right_comm, mul_right_comm (y₂ / q₃.2), h1y, div_mul_cancel₀ _ hq3y.ne']
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hq3x]
      change ((0 - q₄.1) * (y₂ - q₄.2) - (0 - q₄.2) * (2 + b * y₂ - q₄.1)) * q₃.2 = _
      ring
    have h41_q3 : 0 < det2 ((0, 0) - q₄) (q₃ - q₄) := by
      have : det2 ((0, 0) - q₄) (q₃ - q₄) = det2 (q₄ - q₃) ((0, 0) - q₃) := by
        unfold det2; simp; ring
      linarith [hccw''.2.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdet_e12]; exact mul_pos hu21_x hq3_above
    · rw [hdet_e23]; exact mul_pos (div_pos (by linarith) hq3y) hccw''.2.1
    · rw [hdet34_u1]; exact mul_pos (by have : y₁ / q₄.2 < 0 := div_neg_of_neg_of_pos hy1_neg hq4y; linarith) hccw''.2.2.1
    · rw [hdet_e41, hdet41_u2]
      have hf : 0 < (q₄.2 - y₁) / q₄.2 := div_pos (by linarith) hq4y
      have hs : 0 < (1 - y₂ / q₃.2) * det2 ((0, 0) - q₄) ((2, 0) - q₄) +
          (y₂ / q₃.2) * det2 ((0, 0) - q₄) (q₃ - q₄) := by
        have h1 : 0 < 1 - y₂ / q₃.2 := by
          have : y₂ / q₃.2 < 1 := (div_lt_one hq3y).mpr hy2_lt; linarith
        have h2 : 0 < y₂ / q₃.2 := div_pos hy2_pos hq3y
        nlinarith [hccw''.2.2.2]
      exact mul_pos hf hs
  -- Show K'' ⊆ convexHull {u₁, u₂, q₃, q₄}
  have hsub_u : K'' ⊆ convexHull ℝ ({u₁, u₂, q₃, q₄} : Set (ℝ × ℝ)) := by
    intro z hz
    apply mem_convexHull_of_ccw_halfplanes hccw_u
    · have : det2 (u₂ - u₁) (z - u₁) = (u₂.1 - u₁.1) * (z.2 - δ * (z.1 - p)) := by
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        have hu1y : u₁.2 = y₁ := rfl
        have hu2y : u₂.2 = y₂ := rfl
        rw [hu1y, hu2y, hu1_line, hu2_line]; ring
      rw [this]; exact mul_nonneg hu21_x.le (by linarith [hK''_tilt z hz])
    · have : det2 (q₃ - u₂) (z - u₂) = ((q₃.2 - y₂) / q₃.2) * det2 (q₃ - (2, 0)) (z - (2, 0)) := by
        apply mul_right_cancel₀ hq3y.ne'
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [mul_right_comm, div_mul_cancel₀ _ hq3y.ne', hq3x]
        change ((2 + b * q₃.2 - (2 + b * y₂)) * (z.2 - y₂) - (q₃.2 - y₂) * (z.1 - (2 + b * y₂))) * q₃.2 = _
        ring
      rw [this]; exact mul_nonneg (div_nonneg (by linarith) hq3y.le) (hK''_e23 z hz)
    · exact hK''_e34 z hz
    · have : det2 (u₁ - q₄) (z - q₄) = ((q₄.2 - y₁) / q₄.2) * det2 ((0, 0) - q₄) (z - q₄) := by
        apply mul_right_cancel₀ hq4y.ne'
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [mul_right_comm, div_mul_cancel₀ _ hq4y.ne', hq4x]
        change ((a * y₁ - a * q₄.2) * (z.2 - q₄.2) - (y₁ - q₄.2) * (z.1 - a * q₄.2)) * q₄.2 = _
        ring
      rw [this]; exact mul_nonneg (div_nonneg (by linarith) hq4y.le) (hK''_e41 z hz)
  -- Compute exact area difference: quadArea u₁ u₂ q₃ q₄ - quadArea (0,0) (2,0) q₃ q₄
  -- = (δ / 2) * (p^2 / (1 - δ a) - (2 - p)^2 / (1 - δ b)) < 0!
  have harea_diff : quadArea u₁ u₂ q₃ q₄ - quadArea (0, 0) (2, 0) q₃ q₄ =
      (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) :=
    tilt_area_diff h1da_ne h1db_ne hy1_eq hy2_eq hq3x hq4x hccw_u hccw''
  have hlt : quadArea u₁ u₂ q₃ q₄ < quadArea (0, 0) (2, 0) q₃ q₄ := by
    have hneg : (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hδ_area)
    linarith only [harea_diff, hneg]
  exact not_le_of_gt hlt (hmin'' u₁ u₂ q₃ q₄ hsub_u)


end KuperbergQuadrilateral
