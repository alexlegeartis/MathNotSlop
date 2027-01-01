import Distance
import Kernel
import Spread
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Metric Filter Topology
open scoped ContDiff
namespace BM
noncomputable section

def logWindow (τ : ℝ) : ℝ := Real.log (1+τ)
lemma logWindow_pos {τ : ℝ} (hτ : 0<τ) : 0<logWindow τ :=
  Real.log_pos (by linarith)

lemma exp_window {τ v : ℝ} (hτ : 0<τ) (hv : |v|≤logWindow τ) :
    (1+τ)⁻¹≤Real.exp (-v) ∧ Real.exp (-v)≤1+τ := by
  have hp : 0<1+τ := by linarith
  have hU := Real.exp_le_exp.mpr (show -v≤logWindow τ by linarith [(abs_le.mp hv).1])
  have hL := Real.exp_le_exp.mpr (show -logWindow τ≤-v by linarith [(abs_le.mp hv).2])
  unfold logWindow at hU hL
  rw [Real.exp_log hp] at hU
  rw [Real.exp_neg,Real.exp_log hp] at hL
  exact ⟨hL,hU⟩

/-- Bounded clipped distance in logarithmic coordinates, for all real logs. -/
def logProfile (M : Set ℝ) (u : ℝ) : ℝ := clipped M (Real.exp u)
lemma logProfile_cont (M : Set ℝ) : Continuous (logProfile M) :=
  (clipped_cont M).comp Real.continuous_exp
lemma logProfile_translate {M : Set ℝ} (hM : Monoid01 M) {q : ℝ}
    (hq : q∈M) (hp : 0<q) (u : ℝ) :
    logProfile M (u+Real.log q)≤logProfile M u := by
  unfold logProfile
  rw [Real.exp_add,Real.exp_log hp,mul_comm]
  exact clipped_scale hM hq _

def smoothDist (M : Set ℝ) (τ u : ℝ) : ℝ := avg (logWindow τ) (logProfile M) u

lemma smoothDist_cd (M : Set ℝ) {τ : ℝ} (hτ : 0<τ) :
    ContDiff ℝ ∞ (smoothDist M τ) := avg_cd (logWindow_pos hτ) (logProfile_cont M)
lemma smoothDist_scale {M : Set ℝ} (hM : Monoid01 M) {τ q r : ℝ}
    (hτ : 0<τ) (hq : q∈M) (hp : 0<q) (hr : 0<r) :
    smoothDist M τ (Real.log (q*r))≤smoothDist M τ (Real.log r) := by
  rw [Real.log_mul hp.ne' hr.ne',add_comm]
  exact avg_translate (logWindow_pos hτ) (logProfile_cont M) (logProfile_translate hM hq hp) _

/-- Exact error estimate at all r in (0,1], sufficient for zero-set and separation. -/
lemma smoothDist_window {M : Set ℝ} {τ r : ℝ} (hτ : 0<τ) (hr : 0<r) (hr1 : r≤1) :
    clipped M r-τ≤smoothDist M τ (Real.log r) ∧
      smoothDist M τ (Real.log r)≤clipped M r+τ := by
  have H (v : ℝ) (hv : |v|≤logWindow τ) :
      |logProfile M (Real.log r-v)-clipped M r|≤τ := by
    unfold logProfile
    apply SchurSupport.smooth_window _ hr hr1 hτ hv
    intro x y
    simpa [Real.dist_eq] using (clipped_lip M).dist_le_mul x y
  refine ⟨avg_lower (logWindow_pos hτ) (logProfile_cont M) ?_,
          avg_upper (logWindow_pos hτ) (logProfile_cont M) ?_⟩
  · intro v hv
    linarith [(abs_le.mp (H v hv)).1]
  · intro v hv
    linarith [(abs_le.mp (H v hv)).2]

lemma smoothDist_near_zero {M : Set ℝ} (h0 : (0:ℝ)∈M) {τ r : ℝ}
    (hτ : 0<τ) (hr : 0<r) (hr' : r≤τ/(1+τ)) :
    smoothDist M τ (Real.log r)≤τ := by
  apply avg_upper (logWindow_pos hτ) (logProfile_cont M)
  intro v hv
  unfold logProfile
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hr]
  have H := clipped_le_dist (r:=r*Real.exp (-v)) h0
  rw [sub_zero,abs_of_nonneg (by positivity)] at H
  refine H.trans ?_
  calc
    _ ≤ r*(1+τ) := mul_le_mul_of_nonneg_left (exp_window hτ hv).2 hr.le
    _ ≤ τ := (le_div_iff₀ (by linarith : 0<1+τ)).1 hr'

lemma smoothDist_large {M : Set ℝ} (hM : Monoid01 M) {τ r : ℝ}
    (hτ : 0<τ) (hr' : 2*(1+τ)≤r) :
    smoothDist M τ (Real.log r)=1 := by
  have h1 : 0<1+τ := by linarith
  have hr : 0<r := (mul_pos (by norm_num) h1).trans_le hr'
  have H (v : ℝ) (hv : |v|≤logWindow τ) : logProfile M (Real.log r-v)=1 := by
    unfold logProfile
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hr]
    apply clipped_large hM
    calc
      _ = (2*(1+τ))*(1+τ)⁻¹ := by field_simp [h1.ne'] <;> ring
      _ ≤ r*(1+τ)⁻¹ := mul_le_mul_of_nonneg_right hr' (inv_nonneg.mpr h1.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_window hτ hv).1 hr.le
  exact le_antisymm (avg_upper (logWindow_pos hτ) (logProfile_cont M) (fun v hv=>(H v hv).le))
    (avg_lower (logWindow_pos hτ) (logProfile_cont M) (fun v hv=>(H v hv).ge))

/-- Each component is zero in a neighborhood of the origin and constant in both tails. -/
def piece (M : Set ℝ) (τ x : ℝ) : ℝ :=
  if x=0 then 0 else Real.smoothTransition (smoothDist M τ (Real.log |x|)-τ)

lemma piece_bounds (M : Set ℝ) (τ x : ℝ) : piece M τ x∈Icc (0:ℝ) 1 := by
  unfold piece
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma piece_even (M : Set ℝ) (τ x : ℝ) : piece M τ (-x)=piece M τ x := by
  simp [piece,abs_neg]

lemma piece_zero_near {M : Set ℝ} (h0 : (0:ℝ)∈M) {τ x : ℝ}
    (hτ : 0<τ) (hx : |x|≤τ/(1+τ)) : piece M τ x=0 := by
  unfold piece
  split_ifs with h
  · rfl
  · apply Real.smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr (smoothDist_near_zero h0 hτ (abs_pos.mpr h) hx)
lemma piece_const_tail {M : Set ℝ} (hM : Monoid01 M) {τ x : ℝ}
    (hτ : 0<τ) (hx : 2*(1+τ)≤|x|) :
    piece M τ x=Real.smoothTransition (1-τ) := by
  have hn : x≠0 := by
    intro h; rw [h,abs_zero] at hx; linarith
  unfold piece
  rw [if_neg hn,smoothDist_large hM hτ hx]

lemma abs_cd_away {x : ℝ} (hx : x≠0) : ContDiffAt ℝ ∞ (fun y : ℝ=>|y|) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have H : ContDiffAt ℝ ∞ (fun y : ℝ => -y) x := contDiff_neg.contDiffAt
    apply H.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact abs_of_neg hy
  · have H : ContDiffAt ℝ ∞ (fun y : ℝ => y) x := contDiff_id.contDiffAt
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact abs_of_pos hy

lemma piece_cd {M : Set ℝ} (h0 : (0:ℝ)∈M) {τ : ℝ} (hτ : 0<τ) :
    ContDiff ℝ ∞ (piece M τ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    have H : 0<τ/(1+τ) := div_pos hτ (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) H] with y hy
    change dist y 0<τ/(1+τ) at hy
    exact piece_zero_near h0 hτ (by simpa [Real.dist_eq] using hy.le)
  · have H : ContDiffAt ℝ ∞ (fun y : ℝ => smoothDist M τ (Real.log |y|)-τ) x :=
      ((smoothDist_cd M hτ).contDiffAt.comp x ((abs_cd_away hx).log (abs_ne_zero.mpr hx))).sub contDiffAt_const
    have H' := Real.smoothTransition.contDiffAt.comp x H
    apply H'.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [piece,hy]

lemma piece_member {M : Set ℝ} (hM : Monoid01 M) {τ q : ℝ} (hτ : 0<τ) (hq : q∈M) :
    piece M τ q=0 := by
  by_cases hz : q=0
  · simp [piece,hz]
  unfold piece
  rw [if_neg hz,abs_of_nonneg (hM.subset hq).1]
  apply Real.smoothTransition.zero_of_nonpos
  have H := (smoothDist_window (M:=M) hτ (lt_of_le_of_ne (hM.subset hq).1 (Ne.symm hz)) (hM.subset hq).2).2
  rw [clipped_zero hq,zero_add] at H
  exact sub_nonpos.mpr H

lemma piece_detect {M : Set ℝ} (h0 : (0:ℝ)∈M) {τ q : ℝ} (hτ : 0<τ)
    (hq : q∈Icc (0:ℝ) 1) (hn : q∉M) (hgap : 2*τ<clipped M q) :
    0<piece M τ q := by
  have hz : q≠0 := fun h=>hn (h.symm ▸ h0)
  rw [piece,if_neg hz,abs_of_nonneg hq.1]
  apply Real.smoothTransition.pos_of_pos
  have H := (smoothDist_window (M:=M) hτ (lt_of_le_of_ne hq.1 (Ne.symm hz)) hq.2).1
  linarith

lemma piece_scale {M : Set ℝ} (hM : Monoid01 M) {τ q r : ℝ}
    (hτ : 0<τ) (hq : q∈M) (hr : 0≤r) :
    piece M τ (q*r)≤piece M τ r := by
  by_cases h : q=0
  · rw [h,zero_mul,show piece M τ 0=0 by simp [piece]]
    exact (piece_bounds M τ r).1
  by_cases h' : r=0
  · rw [h',mul_zero]
  have qp : 0<q := lt_of_le_of_ne (hM.subset hq).1 (Ne.symm h)
  have rp : 0<r := lt_of_le_of_ne hr (Ne.symm h')
  have hp : 0<q*r := mul_pos qp rp
  unfold piece
  rw [if_neg hp.ne',if_neg rp.ne',abs_of_pos hp,abs_of_pos rp]
  apply Real.smoothTransition.monotone
  exact sub_le_sub_right (smoothDist_scale hM hτ hq qp rp) _
end
end BM
