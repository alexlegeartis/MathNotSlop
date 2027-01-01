import Radial
import Invariant
open Set
open scoped BigOperators
namespace Borsuk8

noncomputable def scaleMat (r : ℝ) (A : Mat) : Mat := fun i j => (r : ℂ)*A i j

theorem sq_scaleMat (r : ℝ) (A B : Mat) : sq (scaleMat r A) (scaleMat r B) = r^2*sq A B := by
  simp only [sq,scaleMat,← mul_sub,Complex.normSq_mul,Complex.normSq_ofReal,Fin.sum_univ_three]
  ring

theorem scaleMat_cont (r : ℝ) : Continuous (scaleMat r) := by
  unfold scaleMat
  fun_prop

theorem scaleMat_inv {r : ℝ} (hr : r ≠ 0) (A : Mat) : scaleMat r (scaleMat r⁻¹ A) = A := by
  funext i j
  simp only [scaleMat,Complex.ofReal_inv]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  rw [← mul_assoc,mul_inv_cancel₀ hr',one_mul]

theorem near_in_scaled_K (spectral : SpectralTheorem) (ext : ExtendUnit)
    {S : Set Mat} (hSV : S ⊆ V) (hXS : X ⊆ S) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hD : sqBound S (2+Δ)) :
    S ⊆ scaleMat (1+3*Δ/4) '' K := by
  intro A hA
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A (hSV hA)
  let r : ℝ := 1+3*Δ/4
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hrp : 0 < r := by linarith
  have hF : F a ≤ 4/3+Δ := by
    have e := hD _ hA _ (hXS (point_in_X (frame_unit hu 2)))
    rw [sp_point_min ext ha hu] at e
    linarith
  have hri : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hri0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hrp.le
  have hscale : F (scale r⁻¹ a) ≤ r⁻¹*F a := by
    rw [F_scale,F]
    have h := mul_nonneg (mul_nonneg hri0 (sub_nonneg.mpr hri)) (energy_nonneg a)
    nlinarith
  have hfinal : F (scale r⁻¹ a) ≤ 4/3 := by
    have hh := mul_le_mul_of_nonneg_left hF hri0
    have e : r⁻¹*(4/3+Δ) = 4/3 := by
      field_simp [hrp.ne']
      dsimp [r]
      ring
    rw [e] at hh
    exact hscale.trans hh
  refine ⟨sp (scale r⁻¹ a) U,(K_criterion ext (sorted_scale ha hri0) hu).mpr
    ⟨sorted_scale ha hri0,hfinal⟩,?_⟩
  have e : sp (scale r⁻¹ a) U = scaleMat r⁻¹ (sp a U) := sp_scale _ _ _
  rw [e,scaleMat_inv hrp.ne']

theorem near_nine (spectral : SpectralTheorem) (ext : ExtendUnit)
    (caps : PriorCaps) (overlap : CapOverlap) {S : Set Mat}
    (hSV : S ⊆ V) (hXS : X ⊆ S) {d : ℝ} (hd : SqDiameter S d)
    (hdmax : d ≤ 2+1/10000) : SmallCover S 9 d := by
  obtain ⟨A,hA,B,hB,hAB⟩ : ∃ A ∈ X, ∃ B ∈ X, sq A B = 2 := by
    obtain ⟨U,hu⟩ := frame_ex ext
    refine ⟨point (U 0),point_in_X (frame_unit hu 0),point (U 1),point_in_X (frame_unit hu 1),?_⟩
    rw [point_dist ext (frame_unit hu 0) (frame_unit hu 1),ov_frame hu]
    norm_num
  have hdmin : 2 ≤ d := by rw [← hAB]; exact hd.1 A (hXS hA) B (hXS hB)
  let Δ := d-2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; linarith
  have hΔmax : Δ ≤ 1/10000 := by dsimp [Δ]; linarith
  let r := 1+3*Δ/4
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hrmax : r ≤ 1+3/40000 := by dsimp [r]; linarith
  have hscaled : S ⊆ scaleMat r '' K := by
    apply near_in_scaled_K spectral ext hSV hXS hΔ
    have e : 2+Δ=d := by dsimp [Δ]; ring
    rw [e]; exact hd.1
  obtain ⟨C,hC,hb⟩ := K_gap_cover spectral ext caps overlap
  refine ⟨fun i => scaleMat r '' C i,?_ ,?_⟩
  · intro Y hY
    obtain ⟨Z,hZ,rfl⟩ := hscaled hY
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hC hZ)
    exact mem_iUnion.mpr ⟨i,⟨Z,hi,rfl⟩⟩
  · intro i
    refine ⟨r^2*(2-1/3200),?_ ,?_⟩
    · have h0 : r^2 ≤ (1+3/40000 : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrmax) (show 0≤1+3/40000+r by linarith)]
      have h := mul_le_mul_of_nonneg_right h0 (by norm_num : (0:ℝ)≤2-1/3200)
      have hnum : (1+3/40000:ℝ)^2*(2-1/3200) < 2 := by norm_num
      exact lt_of_lt_of_le (h.trans_lt hnum) hdmin
    · rintro P ⟨Y,hY,rfl⟩ Q ⟨Z,hZ,rfl⟩
      rw [sq_scaleMat]
      exact mul_le_mul_of_nonneg_left ((hb i).2.2 Y hY Z hZ) (_root_.sq_nonneg _)

end Borsuk8
