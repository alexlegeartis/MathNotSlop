import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open Set
namespace PairSampling

-- Cumulative hazard as a function of squared rate z, not the rate itself.
def loss (t z:ℝ) : ℝ := t*Real.sqrt z-Real.log (1+t*Real.sqrt z)
def lossSlope (t z:ℝ) : ℝ := t^2/(2*(1+t*Real.sqrt z))
@[simp] lemma loss_zero (t:ℝ) : loss t 0=0 := by simp [loss]
lemma loss_nonneg {t z:ℝ} (ht:0≤t) : 0≤loss t z:=by
  unfold loss
  have h := Real.log_le_sub_one_of_pos (show 0<1+t*Real.sqrt z by positivity)
  linarith
lemma loss_continuous (t:ℝ) (ht:0≤t) : Continuous (loss t) := by
  unfold loss
  have h1:Continuous (fun z:ℝ=>t*Real.sqrt z):=continuous_const.mul Real.continuous_sqrt
  exact h1.sub ((continuous_const.add h1).log (fun z=>by
    change (1+t*Real.sqrt z)≠0; positivity))
lemma loss_deriv {t z:ℝ} (ht:0≤t) (hz:0<z) : HasDerivAt (loss t) (lossSlope t z) z := by
  have h1 := (Real.hasDerivAt_sqrt hz.ne').const_mul t
  have h2 := (h1.const_add 1).log (show (1+t*Real.sqrt z)≠0 by positivity)
  have H := h1.sub h2
  have he : lossSlope t z=t*(1/(2*Real.sqrt z))-t*(1/(2*Real.sqrt z))/(1+t*Real.sqrt z) := by
    unfold lossSlope
    have hs:0<Real.sqrt z:=Real.sqrt_pos.mpr hz
    have hp:0<1+t*Real.sqrt z:=by positivity
    field_simp [hs.ne',hp.ne'] <;> ring
  rw [he]
  exact H
lemma slope_strict_anti {t z w:ℝ} (ht:0<t) (hz:0≤z) (hzw:z<w) : lossSlope t w<lossSlope t z := by
  unfold lossSlope
  have hs : Real.sqrt z<Real.sqrt w:= (Real.sqrt_lt_sqrt_iff hz).mpr hzw
  apply div_lt_div_of_pos_left (sq_pos_of_pos ht) (by positivity)
  linarith [mul_lt_mul_of_pos_left hs ht]
lemma loss_strictConcave {t:ℝ} (ht:0<t) : StrictConcaveOn ℝ (Ici 0) (loss t) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (loss_continuous t ht.le).continuousOn
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(loss_deriv ht.le hx).deriv,(loss_deriv ht.le hy).deriv]
  exact slope_strict_anti ht hx.le hxy
lemma loss_tangent_strict {t u z:ℝ} (ht:0<t) (hu:0<u) (hz:0≤z) (hne:z≠u) :
    loss t z < loss t u+lossSlope t u*(z-u) := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope (loss t) h (loss_continuous t ht.le).continuousOn
      (fun x hx=>(loss_deriv ht.le (hz.trans_lt hx.1)).differentiableAt.differentiableWithinAt)
    rw [(loss_deriv ht.le (hz.trans_lt hc.1)).deriv] at he
    have H:=slope_strict_anti ht (hz.trans hc.1.le) hc.2
    rw [he] at H
    have H' := (lt_div_iff₀ (sub_pos.mpr h)).mp H
    linarith
  · obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope (loss t) h (loss_continuous t ht.le).continuousOn
      (fun x hx=>(loss_deriv ht.le (hu.trans hx.1)).differentiableAt.differentiableWithinAt)
    rw [(loss_deriv ht.le (hu.trans hc.1)).deriv] at he
    have H:=slope_strict_anti ht hu.le hc.1
    rw [he] at H
    have H' := (div_lt_iff₀ (sub_pos.mpr h)).mp H
    linarith
lemma loss_tangent {t u z:ℝ} (ht:0<t) (hu:0<u) (hz:0≤z) :
    loss t z≤loss t u+lossSlope t u*(z-u) := by
  by_cases h:z=u
  · subst z; simp
  · exact (loss_tangent_strict ht hu hz h).le
lemma loss_chord_strict {t b z:ℝ} (ht:0<t) (hz:0<z) (hzB:z<b) :
    (z/b)*loss t b<loss t z := by
  have hb:0<b:=hz.trans hzB
  have h0:0∈Ici (0:ℝ):=by simp
  have hb':b∈Ici (0:ℝ):=hb.le
  have hw:0<z/b:=by positivity
  have hw1:z/b<1:=(div_lt_one hb).mpr hzB
  have H:=(loss_strictConcave ht).2 h0 hb' (by linarith : (0:ℝ)≠b) (sub_pos.mpr hw1) hw (by ring : 1-z/b+z/b=1)
  simp only [smul_eq_mul,loss_zero,mul_zero,zero_add] at H
  have he:z/b*b=z:=by field_simp
  rwa [he] at H
lemma loss_chord {t b z:ℝ} (ht:0<t) (hb:0<b) (hz:0≤z) (hzb:z≤b) :
    (z/b)*loss t b≤loss t z := by
  rcases hz.eq_or_lt with h0|h0
  · subst z; simp
  rcases hzb.eq_or_lt with he|hlt
  · subst z; simp [hb.ne']
  · exact (loss_chord_strict ht h0 hlt).le
lemma loss_dust_strict {t z:ℝ} (ht:0<t) (hz:0<z) : loss t z<t^2*z/2 := by
  obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope (loss t) hz (loss_continuous t ht.le).continuousOn
    (fun x hx=>(loss_deriv ht.le hx.1).differentiableAt.differentiableWithinAt)
  rw [(loss_deriv ht.le hc.1).deriv,loss_zero,sub_zero,sub_zero] at he
  have H:=slope_strict_anti ht (le_refl 0) hc.1
  rw [he] at H
  simp [lossSlope] at H
  have H' := (div_lt_iff₀ hz).mp H
  linarith
lemma loss_dust {t z:ℝ} (ht:0<t) (hz:0≤z) : loss t z≤t^2*z/2 := by
  rcases hz.eq_or_lt with h|h
  · subst z; simp
  · exact (loss_dust_strict ht h).le
end PairSampling
