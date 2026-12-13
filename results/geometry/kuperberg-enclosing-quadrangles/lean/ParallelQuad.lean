import PlanarArea
import Tilts

/- Rectangle membership follows Toru Tanaka, MinQuadReduction.lean, MIT. -/
namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

/-- A closed axis-aligned rectangle equals the convex hull of its four corners. -/
lemma osp_rect_eq_convexHull_corners {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) =
      convexHull ℝ ({(a₁, a₂), (b₁, a₂), (b₁, b₂), (a₁, b₂)} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · intro p ⟨hp1, hp2⟩
    rw [mem_convexHull_quad_iff]
    set s : ℝ := if b₁ = a₁ then 0 else (p.1 - a₁) / (b₁ - a₁)
    set t : ℝ := if b₂ = a₂ then 0 else (p.2 - a₂) / (b₂ - a₂)
    have hs0 : 0 ≤ s := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp1.1]) (by linarith [hp1.1, hp1.2])
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₁ (Ne.symm h)))]; linarith [hp1.2]
    have ht0 : 0 ≤ t := by
      dsimp [t]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp2.1]) (by linarith [hp2.1, hp2.2])
    have ht1 : t ≤ 1 := by
      dsimp [t]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₂ (Ne.symm h)))]; linarith [hp2.2]
    have hpx : (1 - s) * a₁ + s * b₁ = p.1 := by
      dsimp [s]; split_ifs with h
      · linarith [hp1.1, hp1.2]
      · have hne : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    have hpy : (1 - t) * a₂ + t * b₂ = p.2 := by
      dsimp [t]; split_ifs with h
      · linarith [hp2.1, hp2.2]
      · have hne : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    refine ⟨(1 - s) * (1 - t), s * (1 - t), s * t, (1 - s) * t,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)

theorem parallelogram_of_four_supports {K : Set (ℝ × ℝ)} {s a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d)
    (hu : ∀ p ∈ K, a≤p.1+s*p.2 ∧ p.1+s*p.2≤b)
    (hv : ∀ p ∈ K, c≤p.2-s*p.1 ∧ p.2-s*p.1≤d) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ, K⊆convexHull ℝ ({v₁,v₂,v₃,v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁,v₂,v₃,v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal ((b-a)*(d-c)/(1+s^2)) := by
  let den : ℝ := 1+s^2
  have hd : 0<den := by dsimp [den]; positivity
  let u : ℝ × ℝ := (1/den,s/den)
  let v : ℝ × ℝ := (-s/den,1/den)
  let f := mkLin2 u v
  let C := (Icc a b ×ˢ Icc c d)
  let Q : Set (ℝ × ℝ) := {f (a,c), f (b,c), f (b,d), f (a,d)}
  have hcorners : f '' ({(a,c),(b,c),(b,d),(a,d)} : Set (ℝ × ℝ)) = Q := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simp only [Q,mem_insert_iff,mem_singleton_iff] at hw ⊢
      rcases hw with rfl|rfl|rfl|rfl <;> simp
    · intro hz
      simp only [Q,mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ⟨(a,c),by simp,rfl⟩
      · exact ⟨(b,c),by simp,rfl⟩
      · exact ⟨(b,d),by simp,rfl⟩
      · exact ⟨(a,d),by simp,rfl⟩
  have himg : f '' C = convexHull ℝ Q := by
    change f '' (Icc a b ×ˢ Icc c d) = convexHull ℝ Q
    rw [osp_rect_eq_convexHull_corners hab hcd,LinearMap.image_convexHull,hcorners]
  refine ⟨f (a,c),f (b,c),f (b,d),f (a,d),?_,?_⟩
  · intro p hp
    change p∈convexHull ℝ Q
    rw [←himg]
    refine ⟨(p.1+s*p.2,p.2-s*p.1),⟨hu p hp,hv p hp⟩,?_⟩
    ext <;> simp [f,mkLin2_apply,u,v] <;> field_simp [hd.ne'] <;> dsimp [den] <;> ring
  · change volume (convexHull ℝ Q) = _
    rw [←himg]
    have hed : det2 u v=1/den := by
      simp only [u,v,det2]
      field_simp [hd.ne']
      dsimp [den]
      ring
    change volume (mkLin2 u v '' C) = _
    rw [volume_image_mkLin2,hed,abs_of_pos (one_div_pos.mpr hd)]
    dsimp [C]
    rw [volume_rect hab,←ENNReal.ofReal_mul (one_div_nonneg.mpr hd.le)]
    congr 1
    dsimp [den]
    ring
#print axioms parallelogram_of_four_supports
end OSP.Kuperberg
