/-
Duerinckx--Ley--Swan (2012), mixture question. Formalization of
MathNotSlop note duerinckx-ley-swan-mixture-mle at b8686af6b61832360890a8defcd80aa909639fab.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Set Filter
open scoped Topology BigOperators ENNReal

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def score (x : ℝ) : ℝ := 2*x/(1+x^2)
def ell (x : ℝ) : ℝ := - Real.log (1+x^2)
def ratio (x t : ℝ) : ℝ := (1+x^2)/(1+(x-t)^2)
lemma sqden_pos (x : ℝ) : 0 < 1+x^2 := by positivity
lemma ratio_pos (x t : ℝ) : 0 < ratio x t := by unfold ratio; positivity
lemma score_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ score x := by unfold score; positivity
lemma score_pos {x : ℝ} (h : 0 < x) : 0 < score x := by unfold score; positivity
lemma score_neg (x : ℝ) : score (-x) = -score x := by unfold score; ring
lemma score_zero : score 0 = 0 := by norm_num [score]
lemma score_bounds (x : ℝ) : -1 ≤ score x ∧ score x ≤ 1 := by
  unfold score
  constructor
  · rw [le_div_iff₀ (sqden_pos x)]
    nlinarith [sq_nonneg (x+1)]
  · rw [div_le_iff₀ (sqden_pos x)]
    nlinarith [sq_nonneg (x-1)]
lemma ell_even (x : ℝ) : ell (-x) = ell x := by unfold ell; ring_nf
lemma hasDerivAt_ell (x : ℝ) : HasDerivAt ell (-score x) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by exact ((hasDerivAt_const x (1:ℝ)).add hp).congr_deriv (zero_add _)
  exact (hd.log (sqden_pos x).ne').neg
lemma hasDerivAt_score (x : ℝ) :
    HasDerivAt score ((2-2*x^2)/(1+x^2)^2) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by exact ((hasDerivAt_const x (1:ℝ)).add hp).congr_deriv (zero_add _)
  have hn : HasDerivAt (fun y : ℝ => 2*y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  apply (hn.div hd (sqden_pos x).ne').congr_deriv
  congr 1; ring
lemma score_deriv_lower (x : ℝ) : -(1/4:ℝ) ≤ (2-2*x^2)/(1+x^2)^2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2-3)]
lemma ell_taylor (x t : ℝ) : ell (x-t)-ell x ≤ score x*t+t^2/8 := by
  let F : ℝ → ℝ := fun y => y^2/8 - ell y
  let F' : ℝ → ℝ := fun y => y/4 + score y
  have dF (y : ℝ) : HasDerivAt F (F' y) y := by
    have hp : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
    apply ((hp.div_const 8).sub (hasDerivAt_ell y)).congr_deriv
    dsimp [F']; ring
  have dF' (y : ℝ) : HasDerivAt F' (1/4+(2-2*y^2)/(1+y^2)^2) y := by
    have H := (((hasDerivAt_id y).div_const 4).add (hasDerivAt_score y))
    exact H
  have cv : ConvexOn ℝ univ F := by
    apply convexOn_univ_of_deriv2_nonneg
    · exact fun y => (dF y).differentiableAt
    · have h : deriv F = F' := funext fun y => (dF y).deriv
      rw [h]; exact fun y => (dF' y).differentiableAt
    · intro y
      change 0 ≤ deriv (deriv F) y
      have h : deriv F = F' := funext fun z => (dF z).deriv
      rw [h, (dF' y).deriv]
      linarith [score_deriv_lower y]
  have tang : F x + F' x * ((x-t)-x) ≤ F (x-t) := by
    rcases lt_trichotomy x (x-t) with h|h|h
    · have H := cv.deriv_le_slope (mem_univ x) (mem_univ (x-t)) h ((dF x).differentiableAt)
      rw [(dF x).deriv, slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at H
      linarith
    · rw [← h]; ring_nf; rfl
    · have H := cv.slope_le_deriv (mem_univ (x-t)) (mem_univ x) h ((dF x).differentiableAt)
      rw [(dF x).deriv, slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at H
      linarith
  dsimp [F,F'] at tang
  linarith
lemma small_shift (x y z t : ℝ) (hb : score x+score y+score z=0)
    (ht : t ≠ 0) (ht2 : t^2 ≤ 4) :
    ell (x-t)+ell (y-t)+ell (z-t)+2*ell (-t) <
    ell x+ell y+ell z+2*ell 0 := by
  have hlog : t^2/5 ≤ Real.log (1+t^2) := by
    have h := Real.one_sub_inv_le_log_of_pos (sqden_pos t)
    have h2 : t^2/5 ≤ 1 - (1+t^2)⁻¹ := by
      have h' : t^2/5 ≤ t^2/(1+t^2) := by
        apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<5) (sqden_pos t)).2
        nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 4-t^2 by linarith)]
      have e : 1 - (1+t^2)⁻¹ = t^2/(1+t^2) := by field_simp [ne_of_gt (sqden_pos t)]; ring
      rwa [e]
    exact h2.trans h
  have hx := ell_taylor x t
  have hy := ell_taylor y t
  have hz := ell_taylor z t
  have hb' : (score x+score y+score z)*t=0 := by rw [hb, zero_mul]
  have hp := sq_pos_of_ne_zero ht
  change _ < _
  rw [ell_even]
  have h0 : ell 0 = 0 := by norm_num [ell]
  rw [h0]
  have hE : ell t = -Real.log (1+t^2) := rfl
  rw [hE]
  nlinarith
lemma ratio_upper (x t : ℝ) : ratio x t ≤ t^2+2 := by
  unfold ratio
  rw [div_le_iff₀ (sqden_pos (x-t))]
  nlinarith [sq_nonneg (t*(x-t)-1), sq_nonneg (x-t)]
lemma ratio_nonpos {x t : ℝ} (hx : x ≤ 0) (ht : 0 ≤ t) : ratio x t ≤ 1 := by
  unfold ratio
  rw [div_le_iff₀ (sqden_pos (x-t))]
  nlinarith [mul_nonneg (neg_nonneg.mpr hx) ht, sq_nonneg t]
lemma ratio_band {x t : ℝ} (ht : 2 ≤ t) (h : 1+t^2 < ratio x t) :
    t < x ∧ x < t+2/t := by
  have hp : 0 < t := by linarith
  unfold ratio at h
  rw [lt_div_iff₀ (sqden_pos (x-t))] at h
  have hw : 0 < (x-t)*(2*t-t^2*(x-t)) := by nlinarith
  rcases mul_pos_iff.mp hw with hh|hh
  · refine ⟨by linarith [hh.1], ?_⟩
    suffices H : x-t < 2/t by linarith
    rw [lt_div_iff₀ hp]
    have h1 : t*(2-t*(x-t)) > 0 := by nlinarith [hh.2]
    have := (mul_pos_iff.mp h1).resolve_right (fun k => by linarith [k.1])
    nlinarith [this.2]
  · nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.mpr (le_of_lt hh.1))]
lemma score_in_band {x t : ℝ} (ht : 2 ≤ t) (h1 : t < x) (h2 : x < t+2/t) :
    1/t < score x := by
  have hp : 0 < t := by linarith
  have h2' : x < 3*t/2 := by
    have H : 2/t ≤ t/2 := by
      rw [div_le_iff₀ hp]; nlinarith
    linarith
  unfold score
  rw [div_lt_div_iff₀ hp (sqden_pos x)]
  have hh : 0 ≤ (x-t)*(2*t-x) := by apply mul_nonneg <;> linarith
  have hh2 : 0 ≤ t*(3*t/2-x) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma score_large {w t : ℝ} (ht : 2 ≤ t) (hw : 2*t ≤ w) :
    score w ≤ 1/t := by
  have hp : 0 < t := by linarith
  unfold score
  rw [div_le_div_iff₀ (sqden_pos w) hp]
  nlinarith [mul_nonneg (show 0 ≤ w by linarith) (show 0 ≤ w-2*t by linarith)]
lemma ratio_negative_small {w t : ℝ} (ht : 2 ≤ t) (hw0 : 0 ≤ w) (hw : w ≤ 2*t) :
    ratio (-w) t < 1/2 := by
  unfold ratio
  rw [div_lt_iff₀ (sqden_pos (-w-t))]
  nlinarith [mul_nonneg hw0 (show 0 ≤ 2*t-w by linarith)]
lemma far_one_pos {x y z t : ℝ} (ht : 2 ≤ t) (hy : y ≤ 0) (hz : z ≤ 0) :
    ratio x t * ratio y t * ratio z t < (1+t^2)^2 := by
  have h0 : 0 ≤ t := by linarith
  calc
    _ ≤ (t^2+2)*1*1 := by
      gcongr <;> first | exact (ratio_pos _ _).le | exact ratio_upper _ _ | exact ratio_nonpos hy h0 | exact ratio_nonpos hz h0
    _ < _ := by nlinarith [sq_nonneg (t^2), show 4 ≤ t^2 by nlinarith]
lemma far_two_pos {x y z t : ℝ} (ht : 2 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z < 0) (hb : score x+score y+score z=0) :
    ratio x t * ratio y t * ratio z t < (1+t^2)^2 := by
  have h0 : 0 ≤ t := by linarith
  have hneg : ratio z t < 1 := by
    unfold ratio
    rw [div_lt_iff₀ (sqden_pos (z-t))]
    nlinarith [mul_neg_of_neg_of_pos hz (show 0 < t by linarith)]
  by_cases hx' : ratio x t ≤ 1+t^2
  · by_cases hy' : ratio y t ≤ 1+t^2
    · calc
        _ ≤ (1+t^2)*(1+t^2)*ratio z t := by gcongr <;> exact (ratio_pos _ _).le
        _ < _ := by nlinarith [mul_pos (show 0 < (1+t^2)^2 by positivity) (show 0 < 1-ratio z t by linarith)]
    · have hband := ratio_band ht (lt_of_not_ge hy')
      have hsc := score_in_band ht hband.1 hband.2
      have hsz : 1/t < score (-z) := by
        rw [score_neg]; linarith [score_nonneg hx]
      have hzn : -z < 2*t := by by_contra! h; linarith [score_large ht h]
      have hr := ratio_negative_small ht (show 0 ≤ -z by linarith) hzn.le
      rw [neg_neg] at hr
      have hcap : ratio x t * ratio y t * ratio z t ≤ (t^2+2)*(t^2+2)*(1/2) := by
        gcongr <;> first | exact (ratio_pos _ _).le | exact ratio_upper _ _ | exact hr.le
      apply lt_of_le_of_lt hcap
      nlinarith [show 4 ≤ t^2 by nlinarith, sq_nonneg (t^2)]
  · have hband := ratio_band ht (lt_of_not_ge hx')
    have hsc := score_in_band ht hband.1 hband.2
    have hsz : 1/t < score (-z) := by
      rw [score_neg]; linarith [score_nonneg hy]
    have hzn : -z < 2*t := by by_contra! h; linarith [score_large ht h]
    have hr := ratio_negative_small ht (show 0 ≤ -z by linarith) hzn.le
    rw [neg_neg] at hr
    have hcap : ratio x t * ratio y t * ratio z t ≤ (t^2+2)*(t^2+2)*(1/2) := by
      gcongr <;> first | exact (ratio_pos _ _).le | exact ratio_upper _ _ | exact hr.le
    apply lt_of_le_of_lt hcap
    nlinarith [show 4 ≤ t^2 by nlinarith, sq_nonneg (t^2)]
lemma far_pos (x y z t : ℝ) (ht : 2 ≤ t) (hb : score x+score y+score z=0) :
    ratio x t * ratio y t * ratio z t < (1+t^2)^2 := by
  rcases le_or_gt x 0 with hx|hx <;> rcases le_or_gt y 0 with hy|hy <;> rcases le_or_gt z 0 with hz|hz
  · exact far_one_pos ht hy hz
  · simpa [mul_assoc, mul_left_comm, mul_comm] using far_one_pos (x:=z) ht hx hy
  · simpa [mul_assoc, mul_left_comm, mul_comm] using far_one_pos (x:=y) ht hx hz
  · have hh : x < 0 := by
      by_contra! h
      linarith [score_nonneg h, score_pos hy, score_pos hz]
    have H := far_two_pos ht hy.le hz.le hh (by linarith [hb])
    simpa [mul_assoc, mul_comm, mul_left_comm] using H
  · exact far_one_pos ht hy hz
  · have hh : y < 0 := by by_contra! h; linarith [score_pos hx, score_nonneg h, score_pos hz]
    have H := far_two_pos ht hx.le hz.le hh (by linarith [hb])
    simpa [mul_assoc, mul_comm, mul_left_comm] using H
  · have hh : z < 0 := by by_contra! h; linarith [score_pos hx, score_pos hy, score_nonneg h]
    exact far_two_pos ht hx.le hy.le hh hb
  · linarith [score_pos hx, score_pos hy, score_pos hz]
lemma log_ratio (x t : ℝ) : Real.log (ratio x t) = ell (x-t) - ell x := by
  unfold ratio ell
  rw [Real.log_div (sqden_pos x).ne' (sqden_pos (x-t)).ne']
  ring
lemma far_shift (x y z t : ℝ) (ht : 2 ≤ t) (hb : score x+score y+score z=0) :
    ell (x-t)+ell (y-t)+ell (z-t)+2*ell (-t) <
    ell x+ell y+ell z+2*ell 0 := by
  have h := Real.log_lt_log (show 0 < ratio x t * ratio y t * ratio z t from mul_pos (mul_pos (ratio_pos x t) (ratio_pos y t)) (ratio_pos z t)) (far_pos x y z t ht hb)
  rw [Real.log_mul (mul_ne_zero (ratio_pos x t).ne' (ratio_pos y t).ne') (ratio_pos z t).ne',
      Real.log_mul (ratio_pos x t).ne' (ratio_pos y t).ne', pow_two,
      Real.log_mul (sqden_pos t).ne' (sqden_pos t).ne',
      log_ratio, log_ratio, log_ratio] at h
  rw [ell_even]
  have h0 : ell 0 = 0 := by norm_num [ell]
  rw [h0]; unfold ell at *; linarith

theorem student_balanced_unique (x y z : ℝ) (hb : score x+score y+score z=0)
    (t : ℝ) (ht : t ≠ 0) :
    ell (x-t)+ell (y-t)+ell (z-t)+2*ell (-t) <
    ell x+ell y+ell z+2*ell 0 := by
  by_cases hs : t^2 ≤ 4
  · exact small_shift x y z t hb ht hs
  · rcases le_or_gt 0 t with hp|hn
    · exact far_shift x y z t (by nlinarith) hb
    · have hb' : score (-x)+score (-y)+score (-z)=0 := by simp only [score_neg]; linarith
      have hh := far_shift (-x) (-y) (-z) (-t) (by nlinarith) hb'
      have h1 : -x - -t = -(x-t) := by ring
      have h2 : -y - -t = -(y-t) := by ring
      have h3 : -z - -t = -(z-t) := by ring
      rw [h1,h2,h3,ell_even (x-t),ell_even (y-t),ell_even (z-t),ell_even x,ell_even y,ell_even z] at hh
      simpa only [neg_neg,ell_even t] using hh

#print axioms student_balanced_unique
/-- Common global maximizers of all five-point log likelihoods. -/
def CommonFive (F G : ℝ → ℝ) : Prop :=
  ∀ x y z u v : ℝ, ∃ t : ℝ, ∀ s : ℝ,
    (F (x-s)+F (y-s)+F (z-s)+F (u-s)+F (v-s) ≤
     F (x-t)+F (y-t)+F (z-t)+F (u-t)+F (v-t)) ∧
    (G (x-s)+G (y-s)+G (z-s)+G (u-s)+G (v-s) ≤
     G (x-t)+G (y-t)+G (z-t)+G (u-t)+G (v-t))

lemma score_inv (r : ℝ) (hr : |r| ≤ 1) :
    score (r / (1 + Real.sqrt (1-r^2))) = r := by
  have hr' : r^2 ≤ 1 := by
    have hh := abs_le.mp hr
    nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1+r by linarith)]
  let s := Real.sqrt (1-r^2)
  have hs : s^2 = 1-r^2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 0 < 1+s := by linarith
  unfold score
  change 2*(r/(1+s))/(1+(r/(1+s))^2)=r
  rw [div_eq_iff (sqden_pos (r/(1+s))).ne']
  field_simp [hs1.ne']
  nlinarith [congrArg (fun x : ℝ => r*x) hs]
lemma continuous_score_inv : Continuous (fun r : ℝ => r/(1+Real.sqrt (1-r^2))) := by
  apply Continuous.div continuous_id (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))
  intro r
  have h := Real.sqrt_nonneg (1-r^2)
  change 1+Real.sqrt (1-r^2) ≠ 0
  exact ne_of_gt (by linarith)

lemma stationary_padded {G : ℝ → ℝ} (hd : Differentiable ℝ G)
    (hcommon : CommonFive ell G) (x y z : ℝ) (hb : score x+score y+score z=0) :
    deriv G x+deriv G y+deriv G z+2*deriv G 0=0 := by
  obtain ⟨t, ht⟩ := hcommon x y z 0 0
  have ht0 : t = 0 := by
    by_contra ht0
    have hh := student_balanced_unique x y z hb t ht0
    have hh' := (ht 0).1
    simp only [sub_zero, zero_sub] at hh'
    linarith
  subst t
  let V : ℝ → ℝ := fun s => G (x-s)+G (y-s)+G (z-s)+G (0-s)+G (0-s)
  have hm : IsLocalMax V 0 := Filter.Eventually.of_forall (fun s => (ht s).2)
  have dshift (a : ℝ) : HasDerivAt (fun s => G (a-s)) (-deriv G a) 0 := by
    have h : HasDerivAt G (deriv G a) (a-0) := by simpa using (hd a).hasDerivAt
    have h' := (hasDerivAt_const (0:ℝ) a).sub (hasDerivAt_id (0:ℝ))
    have h'' : HasDerivAt (fun s => G (a-s)) (deriv G a * (0-1)) 0 := by
      exact h.comp 0 h'
    exact h''.congr_deriv (by ring)
  have hD : HasDerivAt V (-deriv G x + -deriv G y + -deriv G z + -deriv G 0 + -deriv G 0) 0 :=
    ((((dshift x).add (dshift y)).add (dshift z)).add (dshift 0)).add (dshift 0)
  have h := hm.deriv_eq_zero
  rw [hD.deriv] at h
  linarith

/-- A continuous additivity law on [-1,1] forces linearity. -/
lemma continuous_local_additive {H : ℝ → ℝ} (hc : Continuous H)
    (hadd : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |a+b| ≤ 1 → H (a+b)=H a+H b) :
    ∀ a, |a| ≤ 1 → H a = H 1 * a := by
  have h0 : H 0 = 0 := by have h := hadd 0 0 (by norm_num) (by norm_num) (by norm_num); norm_num at h; linarith
  have hneg (a : ℝ) (ha : |a| ≤ 1) : H (-a) = -H a := by
    have h := hadd a (-a) ha (by simpa using ha) (by simp)
    rw [add_neg_cancel, h0] at h; linarith
  let D : ℝ → ℝ := fun a => H a-H 1*a
  have hD : Continuous D := hc.sub (continuous_const.mul continuous_id)
  have Dadd (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a+b| ≤ 1) :
      D (a+b)=D a+D b := by dsimp [D]; rw [hadd a b ha hb hab]; ring
  have D1 : D 1=0 := by simp [D]
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (hD.abs.continuousOn : ContinuousOn (fun a => |D a|) (Icc 0 1))
  have hl (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : |D a| ≤ |D r| := hmax ha
  have hm2 (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/2) : 2*|D a| ≤ |D r| := by
    have ha' : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : a+a ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have e := Dadd a a ha' ha' (abs_le.mpr ⟨by linarith, h2.2⟩)
    have h := hl (a+a) h2
    rw [e, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    exact h
  have hzero : |D r|=0 := by
    by_cases h : r ≤ 1/2
    · linarith [hm2 r hr.1 h, abs_nonneg (D r)]
    · have h1 : |1-r|≤1 := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : |r|≤1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
      have he := Dadd r (1-r) h2 h1 (by rw [show r+(1-r)=1 by ring]; norm_num)
      rw [show r+(1-r)=1 by ring, D1] at he
      have he' : D (1-r) = -D r := by linarith
      have H := hm2 (1-r) (by linarith [hr.2]) (by linarith)
      rw [he', abs_neg] at H
      linarith [abs_nonneg (D r)]
  intro a ha
  have nonneg_case (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) : H b = H 1*b := by
    have h := hl b ⟨hb,hb'⟩
    rw [hzero] at h
    have he : D b = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    dsimp [D] at he; linarith
  by_cases hap : 0 ≤ a
  · exact nonneg_case a hap (abs_le.mp ha).2
  · have H := nonneg_case (-a) (by linarith) (by linarith [(abs_le.mp ha).1])
    rw [hneg a ha] at H; linarith

theorem student_log_affine (G : ℝ → ℝ) (hd : Differentiable ℝ G) (hc : Continuous (deriv G))
    (hcommon : CommonFive ell G) : ∃ c A : ℝ, ∀ x, G x = A + c * ell x := by
  have h0 := stationary_padded hd hcommon 0 0 0 (by simp [score])
  have hg0 : deriv G 0=0 := by linarith
  have hb (x y z : ℝ) (h : score x+score y+score z=0) :
      deriv G x+deriv G y+deriv G z=0 := by
    have := stationary_padded hd hcommon x y z h; linarith
  have odd (x : ℝ) : deriv G (-x) = -deriv G x := by
    have H := hb x (-x) 0 (by simp [score_neg, score_zero])
    linarith
  have fiber (x y : ℝ) (h : score x = score y) : deriv G x=deriv G y := by
    have hh := hb x (-y) 0 (by rw [score_neg, score_zero, h]; ring)
    rw [odd y, hg0] at hh; linarith
  let inv : ℝ → ℝ := fun r => r/(1+Real.sqrt (1-r^2))
  let H : ℝ → ℝ := fun r => deriv G (inv r)
  have hH : Continuous H := hc.comp continuous_score_inv
  have hfib (x : ℝ) : H (score x) = deriv G x := by
    exact fiber (inv (score x)) x (score_inv _ (abs_le.mpr (score_bounds x)))
  have hadd (a b : ℝ) (ha : |a|≤1) (hb' : |b|≤1) (hab : |a+b|≤1) :
      H (a+b)=H a+H b := by
    have h1 := hb (inv a) (inv b) (-inv (a+b))
      (by rw [score_inv a ha, score_inv b hb', score_neg, score_inv (a+b) hab]; ring)
    rw [odd] at h1
    exact (by dsimp [H]; linarith)
  have linear := continuous_local_additive hH hadd
  have hderiv (x : ℝ) : deriv G x = H 1 * score x := by
    rw [← hfib x]
    exact linear _ (abs_le.mpr (score_bounds x))
  let K : ℝ → ℝ := fun x => G x - (-H 1)*ell x
  have hK (x : ℝ) : HasDerivAt K 0 x := by
    have hh := (hd x).hasDerivAt.sub ((hasDerivAt_ell x).const_mul (-H 1))
    have h : deriv G x - (-H 1)*(-score x)=0 := by rw [hderiv]; ring
    rw [h] at hh
    exact hh
  have hom := is_const_of_deriv_eq_zero (fun x => (hK x).differentiableAt)
    (fun x => (hK x).deriv)
  refine ⟨-H 1, G 0, ?_⟩
  intro x
  have e := hom 0 x
  dsimp [K] at e
  have h0 : ell 0=0 := by norm_num [ell]
  rw [h0,mul_zero,sub_zero] at e
  linarith

#print axioms student_log_affine

end
end DLS
