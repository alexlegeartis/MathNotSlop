import Body

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

-- Normalization changes a nearby vector by at most twice its distance from
-- the original sphere point. This elementary estimate handles both the
-- open-belt face comparison and the endpoint density argument.
theorem normalize_close (w : E n) (hw : w ≠ 0) (u : S n) :
    dist (normalize w hw) u ≤ 2 * ‖w-(u : E n)‖ := by
  have H : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm : ‖((normalize w hw : S n) : E n)-w‖ = |1-‖w‖| := by
    rw [coe_normalize]
    have heq : ‖w‖⁻¹ • w - w = (‖w‖⁻¹ - 1) • w := by rw [sub_smul,one_smul]
    rw [heq,norm_smul,Real.norm_eq_abs]
    calc
      |‖w‖⁻¹ - 1| * ‖w‖ = |‖w‖⁻¹ - 1| * |‖w‖| := by rw [abs_of_pos H]
      _ = |(‖w‖⁻¹-1)*‖w‖| := (abs_mul _ _).symm
      _ = |1-‖w‖| := by congr 1; field_simp
  have hbound : |1-‖w‖| ≤ ‖w-(u : E n)‖ := by
    simpa [abs_sub_comm] using abs_norm_sub_norm_le w (u : E n)
  change ‖((normalize w hw : S n) : E n)-(u : E n)‖ ≤ _
  calc
    _ = ‖(((normalize w hw : S n) : E n)-w)+(w-(u : E n))‖ := by abel_nf
    _ ≤ ‖((normalize w hw : S n) : E n)-w‖ + ‖w-(u : E n)‖ := norm_add_le _ _
    _ ≤ _ := by rw [hnorm]; linarith

theorem inner_normalize_mul (p w : E n) (hw : w ≠ 0) :
    ‖w‖ * ⟪p,((normalize w hw : S n) : E n)⟫ = ⟪p,w⟫ := by
  rw [coe_normalize,real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul]

-- If support functions agree on an open neighborhood then their entire
-- exposed support faces agree there, even without differentiability.
theorem face_subset_of_local_eq {h k : F n} (hk : IsSupport k) {U : Set (S n)}
    (hU : IsOpen U) (he : ∀ u ∈ U, h u = k u) {u : S n} (hu : u ∈ U) : Face h u ⊆ Face k u := by
  intro p hp
  obtain ⟨hpW,hpu⟩ := hp
  have hku : ⟪p,(u : E n)⟫ = k u := hpu.trans (he u hu)
  refine ⟨?_,hku⟩
  intro v
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU u hu
  let t : ℝ := min (r/4) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htr : 2*t < r := by have H := min_le_left (r/4) (1/2 : ℝ); change t ≤ r/4 at H; linarith
  have htt : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let w : E n := (u : E n)+ t • (v : E n)
  have hd : ‖w-(u : E n)‖ = t := by
    have H : w-(u : E n) = t • (v : E n) := by dsimp [w]; abel
    rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos ht,norm_s,mul_one]
  have hw : w ≠ 0 := by intro h0; rw [h0,zero_sub,norm_neg,norm_s] at hd; linarith
  let z := normalize w hw
  have hz : z ∈ U := hball (by change dist z u < r; have H := normalize_close w hw u; rw [hd] at H; linarith)
  obtain ⟨q,hqz,hqall⟩ := hk z
  have h0 := mul_le_mul_of_nonneg_left (hpW z) (norm_nonneg w)
  rw [he z hz,inner_normalize_mul p w hw,← hqz,inner_normalize_mul q w hw] at h0
  change ⟪p,(u : E n)+t • (v : E n)⟫ ≤ ⟪q,(u : E n)+t • (v : E n)⟫ at h0
  simp only [inner_add_right,real_inner_smul_right,hku] at h0
  have h1 := hqall u
  have h2 := mul_le_mul_of_nonneg_left (hqall v) ht.le
  have h3 : t * ⟪p,(v : E n)⟫ ≤ t * k v := by linarith
  exact le_of_mul_le_mul_left h3 ht

theorem face_eq_of_local_eq {h k : F n} (hh : IsSupport h) (hk : IsSupport k)
    {U : Set (S n)} (hU : IsOpen U) (he : ∀ u ∈ U, h u = k u)
    {u : S n} (hu : u ∈ U) : Face h u = Face k u :=
  Subset.antisymm (face_subset_of_local_eq hk hU he hu)
    (face_subset_of_local_eq hh hU (fun v hv => (he v hv).symm) hu)

-- Conversely, coincident exposed faces of bodies with support maxima imply
-- support equality. Thus the original geometric statement is not weakened.
theorem support_eq_of_face_eq {h k : F n} (hh : IsSupport h) {u : S n}
    (he : Face h u = Face k u) : h u = k u := by
  obtain ⟨p,hp,hall⟩ := hh u
  have hmem : p ∈ Face k u := he ▸ (show p ∈ Face h u from ⟨hall,hp⟩)
  exact hp.symm.trans hmem.2

end RZ
