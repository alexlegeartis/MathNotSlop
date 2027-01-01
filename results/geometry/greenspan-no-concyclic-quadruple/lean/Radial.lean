import Origin
open Filter Topology
namespace Greenspan
noncomputable section
abbrev Time := Set.Icc (0:ℝ) 1
def dir (w : ℂ) : ℂ := ‖w‖⁻¹ • w
def k (b : ℝ) (w : ℂ) : ℝ := den b (dir w)/a b
def scale (b : ℝ) (s : Time) (w : ℂ) : ℝ := 1-s.val+s.val*k b w
def R (b : ℝ) (s : Time) (w : ℂ) : ℂ := scale b s w • w
def Ri (b : ℝ) (s : Time) (w : ℂ) : ℂ := (scale b s w)⁻¹ • w
def height (b : ℝ) (w : ℂ) : ℝ := (b/a b)*‖w‖*(dir w^2).im
lemma dir_norm {w : ℂ} (hw : w≠0) : ‖dir w‖=1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
lemma dir_norm_le (w : ℂ) : ‖dir w‖≤1 := by
  rcases eq_or_ne w 0 with rfl|hw
  · simp [dir]
  · rw [dir_norm hw]
lemma dir_smul {r : ℝ} (hr : 0<r) (w : ℂ) : dir (r • w)=dir w := by
  by_cases hw : w=0
  · simp [hw]
  rw [dir,dir,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul]
  congr 1
  field_simp [hr.ne',norm_ne_zero_iff.mpr hw]
lemma dir_unit {z : ℂ} (hz : ‖z‖=1) : dir z=z := by simp [dir,hz]
lemma dir_sq_norm (w : ℂ) : ‖dir w^2‖≤1 := by
  rw [norm_pow]
  nlinarith [dir_norm_le w, norm_nonneg (dir w)]
lemma k_bounds {b : ℝ} (hb : 0<b) (hb1 : b<1) (w : ℂ) :
    (1-b)/a b ≤ k b w ∧ k b w ≤ (1+b)/a b := by
  have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans (dir_sq_norm w))
  unfold k den
  constructor
  · apply (div_le_div_iff_of_pos_right (apos hb hb1)).2
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hh.2)]
  · apply (div_le_div_iff_of_pos_right (apos hb hb1)).2
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hh.1)]
lemma scale_bounds {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (w : ℂ) :
    min 1 ((1-b)/a b) ≤ scale b s w ∧ scale b s w ≤ max 1 ((1+b)/a b) := by
  have hk := k_bounds hb hb1 w
  have hs : 0≤s.val := s.property.1
  have hs1 : 0≤1-s.val := sub_nonneg.mpr s.property.2
  unfold scale
  constructor
  · have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((1-b)/a b)) hs1
    have J := mul_le_mul_of_nonneg_left ((min_le_right (1:ℝ) ((1-b)/a b)).trans hk.1) hs
    linarith
  · have H := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ((1+b)/a b)) hs1
    have J := mul_le_mul_of_nonneg_left (hk.2.trans (le_max_right (1:ℝ) ((1+b)/a b))) hs
    linarith
lemma scale_pos {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (w : ℂ) :
    0 < scale b s w :=
  (lt_min one_pos (div_pos (by linarith) (apos hb hb1))).trans_le (scale_bounds hb hb1 s w).1
lemma scale_smul (b : ℝ) (s : Time) {r : ℝ} (hr : 0<r) (w : ℂ) :
    scale b s (r • w) = scale b s w := by unfold scale k; rw [dir_smul hr]
lemma R_Ri {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (w : ℂ) :
    R b s (Ri b s w)=w := by
  unfold R Ri
  rw [scale_smul b s (inv_pos.mpr (scale_pos hb hb1 s w)),smul_smul,
    mul_inv_cancel₀ (scale_pos hb hb1 s w).ne',one_smul]
lemma Ri_R {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (w : ℂ) :
    Ri b s (R b s w)=w := by
  unfold R Ri
  rw [scale_smul b s (scale_pos hb hb1 s w),smul_smul,
    inv_mul_cancel₀ (scale_pos hb hb1 s w).ne',one_smul]
lemma dir_cont {w : ℂ} (hw : w ≠ 0) : ContinuousAt dir w := by
  unfold dir
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw)).smul continuousAt_id
lemma scale_cont {b : ℝ} {q : Time × ℂ} (hw : q.2 ≠ 0) :
    ContinuousAt (fun q : Time × ℂ => scale b q.1 q.2) q := by
  have ht : ContinuousAt (fun q : Time × ℂ => q.1.val) q :=
    continuous_subtype_val.continuousAt.comp continuousAt_fst
  have hdir : ContinuousAt (fun q : Time × ℂ => dir q.2) q :=
    (dir_cont hw).comp continuousAt_snd
  have hd : ContinuousAt (fun q : Time × ℂ => (dir q.2^2).re) q :=
    Complex.continuous_re.continuousAt.comp (hdir.pow 2)
  unfold scale k den
  exact (continuousAt_const.sub ht).add (ht.mul ((continuousAt_const.sub
    (continuousAt_const.mul hd)).div_const _))
lemma R_cont {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    Continuous (fun q : Time × ℂ => R b q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hw : q.2=0
  · apply origin_bound (r:=fun q : Time × ℂ => ‖q.2‖) (max 1 ((1+b)/a b))
    · exact continuousAt_snd.norm
    · simp [hw]
    · intro p
      rw [R,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos hb hb1 p.1 p.2)]
      exact mul_le_mul_of_nonneg_right (scale_bounds hb hb1 p.1 p.2).2 (norm_nonneg _)
  · unfold R
    exact (scale_cont hw).smul continuousAt_snd
lemma Ri_cont {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    Continuous (fun q : Time × ℂ => Ri b q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hw : q.2=0
  · apply origin_bound (r:=fun q : Time × ℂ => ‖q.2‖) ((min 1 ((1-b)/a b))⁻¹)
    · exact continuousAt_snd.norm
    · simp [hw]
    · intro p
      have hh := inv_scale_bound p.1.property.1 p.1.property.2
        (div_pos (by linarith : 0<1-b) (apos hb hb1)) (k_bounds hb hb1 p.2).1
      rw [Ri,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _)
  · unfold Ri
    exact ((scale_cont hw).inv₀ (scale_pos hb hb1 q.1 q.2).ne').smul continuousAt_snd
lemma height_cont {b : ℝ} (hb : 0<b) (hb1 : b<1) : Continuous (height b) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w=0
  · apply origin_bound (r:=fun w : ℂ => ‖w‖) (b/a b)
    · exact continuous_norm.continuousAt
    · simp [hw]
    · intro q
      have hh := (Complex.abs_im_le_norm (dir q^2)).trans (dir_sq_norm q)
      have hp : 0≤b/a b := (div_pos hb (apos hb hb1)).le
      rw [height,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hp,abs_norm]
      simpa using mul_le_mul_of_nonneg_left hh (mul_nonneg hp (norm_nonneg q))
  · unfold height
    exact (continuousAt_const.mul continuous_norm.continuousAt).mul
      (Complex.continuous_im.continuousAt.comp ((dir_cont hw).pow 2))
end
end Greenspan
