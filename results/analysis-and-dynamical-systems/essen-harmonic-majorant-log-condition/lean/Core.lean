import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace Essen

def Good (p C:ℝ) : Prop := 1<p ∧ 1<C ∧ 8*Real.pi*p+4  ≤  Real.log C
def half : Set ℂ := {w|0<w.re}
def closedHalf : Set ℂ := {w|0 ≤ w.re}
def disk : Set ℂ := Metric.ball 0 1

def L (C:ℝ) (w:ℂ) : ℂ := Complex.log ((C:ℂ)+w)
def A (p C:ℝ) (w:ℂ) : ℂ := Complex.exp (-(p:ℂ)*Complex.log (L C w))
def G (p C:ℝ) (w:ℂ) : ℂ := w*A p C w
def cayley (z:ℂ) : ℂ := (1+z)/(1-z)
def inverseCayley (w:ℂ) : ℂ := (w-1)/(w+1)
def F (p C:ℝ) (z:ℂ) : ℂ := I*(G p C (cayley z)-G p C 1)
def boundary (p C:ℝ) (t:ℝ) : ℂ := I*(G p C ((t:ℂ)*I)-G p C 1)
def XR (p C:ℝ) (R:ℝ) : ℂ := I*(G p C (R:ℂ)-G p C 1)
def D (p C:ℝ) : Set ℂ := F p C '' disk

lemma good_choice {p:ℝ} (hp:1<p) : Good p (Real.exp (8*Real.pi*p+4)) := by
  refine ⟨hp,?_,?_⟩
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  · rw [Real.log_exp]

lemma logC_pos {p C:ℝ} (h:Good p C) : 0<Real.log C := Real.log_pos h.2.1
lemma C_pos {p C:ℝ} (h:Good p C) : 0<C := by linarith [h.2.1]
lemma p_pos {p C:ℝ} (h:Good p C) : 0<p := by linarith [h.1]

lemma shifted_re {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    0<((C:ℂ)+w).re := by simp [Complex.add_re]; exact (C_pos h).trans_le (by linarith)

lemma shifted_ne {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    (C:ℂ)+w≠0 := by
  intro he; have hh:=shifted_re h hw
  rw [he] at hh; simpa using hh

lemma norm_shift_ge {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖w‖ ≤ ‖(C:ℂ)+w‖ := by
  have h1 : ‖w‖^2  ≤  ‖(C:ℂ)+w‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    nlinarith [mul_nonneg (C_pos h).le hw]
  by_contra! hbad
  nlinarith [norm_nonneg w,norm_nonneg ((C:ℂ)+w)]

lemma norm_shift_C {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) : C ≤ ‖(C:ℂ)+w‖ :=
  (show C ≤ ((C:ℂ)+w).re by simpa using hw).trans (Complex.re_le_norm _)

lemma L_re_ge {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    Real.log C ≤ (L C w).re := by
  unfold L
  rw [Complex.log_re]
  exact Real.log_le_log (C_pos h) (norm_shift_C h hw)

lemma L_pos {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    0<(L C w).re := (logC_pos h).trans_le (L_re_ge h hw)
lemma L_ne {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) : L C w≠0 := by
  intro he; have hh:=L_pos h hw; rw [he] at hh; simpa using hh
lemma L_norm_pos {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    0<‖L C w‖ := norm_pos_iff.mpr (L_ne h hw)
lemma L_norm_ge {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    Real.log C ≤ ‖L C w‖ := (L_re_ge h hw).trans (Complex.re_le_norm _)

lemma L_im_bound {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    |(L C w).im| ≤ Real.pi/2 := by
  unfold L
  rw [Complex.log_im]
  exact Complex.abs_arg_le_pi_div_two_iff.mpr (shifted_re h hw).le

/-- Quantitative small phase: Jordan's inequality is sufficient and avoids
a choice of arctangent formula. The bound is stronger than required. -/
lemma phase_bound {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    |p*(L C w).arg| ≤ 1/8 := by
  let l:=L C w
  have hlp:0<‖l‖:=L_norm_pos h hw
  have harg:|l.arg| ≤ Real.pi/2:=Complex.abs_arg_le_pi_div_two_iff.mpr (L_pos h hw).le
  have hs:=Real.mul_abs_le_abs_sin harg
  rw [Complex.sin_arg,abs_div,abs_of_pos hlp] at hs
  have hmul:= (le_div_iff₀ hlp).mp hs
  have hlen:8*Real.pi*p ≤ ‖l‖:=by
    have h1:=L_norm_ge h hw
    linarith [h.2.2]
  have hnon:0 ≤ 2/Real.pi*|l.arg|:=by positivity
  have hh:2/Real.pi*|l.arg| *(8*Real.pi*p) ≤ Real.pi/2 :=
    (mul_le_mul_of_nonneg_left hlen hnon).trans (hmul.trans (L_im_bound h hw))
  have he:2/Real.pi*|l.arg| *(8*Real.pi*p)=16*(p*|l.arg|):=by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [he] at hh
  rw [abs_mul,abs_of_pos (p_pos h)]
  change p*|l.arg| ≤ _
  linarith [Real.pi_lt_four]

lemma A_ne (p C:ℝ) (w:ℂ) : A p C w≠0 := Complex.exp_ne_zero _
lemma A_norm_pos (p C:ℝ) (w:ℂ) : 0<‖A p C w‖:=norm_pos_iff.mpr (A_ne p C w)

lemma A_norm {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖A p C w‖=1/‖L C w‖^p := by
  unfold A
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.log_re]
  rw [Real.rpow_def_of_pos (L_norm_pos h hw)]
  rw [one_div,←Real.exp_neg]
  congr 1
  ring

lemma A_re {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    (A p C w).re=‖A p C w‖*Real.cos (p*(L C w).arg) := by
  unfold A
  rw [Complex.exp_re,Complex.norm_exp]
  congr 1
  rw [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,add_zero,Complex.log_im,neg_mul,Real.cos_neg]

lemma A_re_lower {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    (3/4:ℝ)*‖A p C w‖ ≤ (A p C w).re := by
  rw [A_re h hw]
  have hp:=phase_bound h hw
  have hsq:(p*(L C w).arg)^2 ≤ (1/8:ℝ)^2:=by
    rw [←sq_abs (p*(L C w).arg)]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hc: (3/4:ℝ) ≤ Real.cos (p*(L C w).arg):=by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=p*(L C w).arg)]
  rw [mul_comm (3/4:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

lemma G_norm {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖G p C w‖=‖w‖/‖L C w‖^p := by
  unfold G
  rw [norm_mul,A_norm h hw]
  ring

lemma G_cpow {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    G p C w=w/(L C w)^(p:ℂ) := by
  unfold G A
  rw [div_eq_mul_inv,←Complex.cpow_neg,Complex.cpow_def_of_ne_zero (L_ne h hw)]
  simp [mul_comm]

def corr (p C:ℝ) (w:ℂ) : ℂ := (p:ℂ)*w/(((C:ℂ)+w)*L C w)
def GP (p C:ℝ) (w:ℂ) : ℂ := A p C w*(1-corr p C w)

lemma corr_norm_bound {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖corr p C w‖ ≤ 1/4 := by
  unfold corr
  rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p_pos h)]
  have hlp:=L_norm_pos h hw
  have hzp:0<‖(C:ℂ)+w‖:=norm_pos_iff.mpr (shifted_ne h hw)
  apply (div_le_iff₀ (mul_pos hzp hlp)).mpr
  have hlen:4*p ≤ ‖L C w‖:=by
    have hp:=p_pos h
    have h1:=L_norm_ge h hw
    have hpi:1<Real.pi:=by linarith [Real.pi_gt_three]
    nlinarith [h.2.2,mul_nonneg hp.le (sub_nonneg.mpr hpi.le)]
  have hh:=mul_le_mul_of_nonneg_left (norm_shift_ge h hw) (p_pos h).le
  have hh2:=mul_le_mul_of_nonneg_left hlen hzp.le
  nlinarith

lemma GP_re_pos {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    0<(GP p C w).re := by
  unfold GP
  rw [mul_sub,mul_one,Complex.sub_re]
  have h1:=A_re_lower h hw
  have h2: (A p C w*corr p C w).re ≤ (1/4:ℝ)*‖A p C w‖:=by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,mul_comm (1/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (corr_norm_bound h hw) (norm_nonneg _)
  linarith [A_norm_pos p C w]

lemma G_hasDeriv {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    HasDerivAt (G p C) (GP p C w) w := by
  have h1:HasDerivAt (fun z:ℂ=>(C:ℂ)+z) 1 w:=by simpa using (hasDerivAt_id w).const_add (C:ℂ)
  have hz:((C:ℂ)+w)∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (shifted_re h hw))
  have hl: L C w∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (L_pos h hw))
  have h2:HasDerivAt (L C) (((C:ℂ)+w)⁻¹) w:=by
    unfold L
    simpa [div_eq_mul_inv] using h1.clog hz
  have h3:= (h2.clog hl).const_mul (-(p:ℂ))
  have h4:=h3.cexp
  have h5:HasDerivAt (G p C) _ w:=(hasDerivAt_id w).mul h4
  convert h5 using 1
  unfold GP corr A
  simp only [id_eq]
  field_simp [shifted_ne h hw,L_ne h hw] <;> ring

lemma G_continuousOn {p C:ℝ} (h:Good p C) : ContinuousOn (G p C) closedHalf :=
  fun w hw=>(G_hasDeriv h hw).continuousAt.continuousWithinAt

lemma GReal {p C:ℝ} (h:Good p C) {r:ℝ} (hr:0 ≤ r) :
    G p C (r:ℂ)=((r/(Real.log (C+r))^p:ℝ):ℂ) := by
  have hp:0<C+r:=by linarith [C_pos h]
  have hl:0<Real.log (C+r):=Real.log_pos (by linarith [h.2.1])
  unfold G A L
  rw [←Complex.ofReal_add,←Complex.ofReal_log hp.le,←Complex.ofReal_log hl.le]
  rw [←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp,←Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos hl,div_eq_mul_inv,←Real.exp_neg]
  congr 1
  ring

lemma G_one_im {p C:ℝ} (h:Good p C) : (G p C 1).im=0 := by
  have hg:=GReal h (r:=1) (by norm_num)
  simpa using congrArg Complex.im hg

#print axioms G_hasDeriv
#print axioms GP_re_pos
#print axioms G_cpow
end Essen
