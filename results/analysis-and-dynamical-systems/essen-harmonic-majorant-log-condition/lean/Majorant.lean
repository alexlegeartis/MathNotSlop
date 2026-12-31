import Conformal
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.MeanValue
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter InnerProductSpace
open scoped Topology
namespace Essen

lemma A_norm_any {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) (q:ℝ) :
    ‖A q C w‖=1/‖L C w‖^q := by
  unfold A
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.log_re]
  rw [Real.rpow_def_of_pos (L_norm_pos h hw),one_div,←Real.exp_neg]
  congr 1
  ring

lemma A_re_any (q C:ℝ) (w:ℂ) : (A q C w).re=‖A q C w‖*Real.cos (q*(L C w).arg) := by
  unfold A
  rw [Complex.exp_re,Complex.norm_exp]
  congr 1
  rw [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,add_zero,Complex.log_im,neg_mul,Real.cos_neg]

lemma A_im_any (q C:ℝ) (w:ℂ) : (A q C w).im= -‖A q C w‖*Real.sin (q*(L C w).arg) := by
  unfold A
  rw [Complex.exp_im,Complex.norm_exp,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,add_zero,Complex.log_im,
    neg_mul]
  rw [show -q*(L C w).arg= -(q*(L C w).arg) by ring,Real.sin_neg]
  ring

lemma L_norm_one {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) : 1 ≤ ‖L C w‖ := by
  have h1:=L_norm_ge h hw
  have h2:0 ≤ 8*Real.pi*p:=by positivity [p_pos h]
  linarith [h.2.2]

lemma phase_q_bound {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    |(p-1)*(L C w).arg| ≤ 1/8 := by
  have hq:0 ≤ p-1:=by linarith [h.1]
  have hp:=phase_bound h hw
  rw [abs_mul,abs_of_nonneg hq]
  rw [abs_mul,abs_of_pos (p_pos h)] at hp
  exact (mul_le_mul_of_nonneg_right (by linarith : p-1 ≤ p) (abs_nonneg _)).trans hp

lemma cos_q_lower {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    (1/2:ℝ) ≤ Real.cos ((p-1)*(L C w).arg) := by
  have hs:((p-1)*(L C w).arg)^2 ≤ (1/8:ℝ)^2:=by
    rw [←sq_abs ((p-1)*(L C w).arg)]
    exact pow_le_pow_left₀ (abs_nonneg _) (phase_q_bound h hw) _
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=(p-1)*(L C w).arg)]

lemma arg_L_sign (C:ℝ) (w:ℂ) : 0 ≤ (L C w).arg ↔ 0 ≤ w.im := by
  rw [Complex.arg_nonneg_iff,L,Complex.log_im,Complex.arg_nonneg_iff,Complex.add_im,Complex.ofReal_im,zero_add]

lemma qSin_sign {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    w.im*Real.sin ((p-1)*(L C w).arg)=|w.im| *|Real.sin ((p-1)*(L C w).arg)| := by
  have hq:0 ≤ p-1:=by linarith [h.1]
  have ha:=phase_q_bound h hw
  by_cases ht:0 ≤ w.im
  · have hphi:0 ≤ (L C w).arg:=(arg_L_sign C w).mpr ht
    have hs:0 ≤ Real.sin ((p-1)*(L C w).arg):=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hq hphi) (by
        have hh: (p-1)*(L C w).arg ≤ 1/8:= (le_abs_self _).trans ha
        linarith [Real.pi_gt_three])
    simp [abs_of_nonneg ht,abs_of_nonneg hs]
  · have hphi:(L C w).arg<0:=lt_of_not_ge (fun hphi=>ht ((arg_L_sign C w).mp hphi))
    have hs:Real.sin ((p-1)*(L C w).arg) ≤ 0:=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos hq hphi.le) (by
        have hh:-(1/8:ℝ) ≤ (p-1)*(L C w).arg:=(neg_le_neg ha).trans (neg_abs_le _)
        linarith [Real.pi_gt_three])
    rw [abs_of_neg (lt_of_not_ge ht),abs_of_nonpos hs]
    ring

lemma Gq_re_formula {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    (G (p-1) C w).re =
      ‖A (p-1) C w‖*(w.re*Real.cos ((p-1)*(L C w).arg)+
      |w.im| * |Real.sin ((p-1)*(L C w).arg)|) := by
  unfold G
  rw [Complex.mul_re,A_re_any,A_im_any,←qSin_sign h hw]
  ring

lemma Gq_re_nonneg {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    0 ≤ (G (p-1) C w).re := by
  rw [Gq_re_formula h hw]
  positivity [cos_q_lower h hw,hw]

lemma Gq_re_first {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    w.re*‖A (p-1) C w‖/2 ≤ (G (p-1) C w).re := by
  rw [Gq_re_formula h hw]
  have hc:=mul_le_mul_of_nonneg_left (cos_q_lower h hw) hw
  have hh:=mul_le_mul_of_nonneg_left hc (norm_nonneg (A (p-1) C w))
  have ht:0 ≤ ‖A (p-1) C w‖*(|w.im| *|Real.sin ((p-1)*(L C w).arg)|):=by positivity
  linarith [show ‖A (p-1) C w‖*(w.re*Real.cos ((p-1)*(L C w).arg)+
      |w.im| *|Real.sin ((p-1)*(L C w).arg)|)
    =‖A (p-1) C w‖*(w.re*Real.cos ((p-1)*(L C w).arg))+
      ‖A (p-1) C w‖*(|w.im| *|Real.sin ((p-1)*(L C w).arg)|) by ring]

/-- When the imaginary part dominates, arg(C+w) has a definite
nonzero magnitude. This is precisely the angular gain of a logarithm
needed for the positive real majorant. -/
lemma shifted_arg_lower {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re)
    (ht:C+w.re ≤ |w.im|) : (1/2:ℝ) ≤ |((C:ℂ)+w).arg| := by
  have hnorm:‖(C:ℂ)+w‖ ≤ 2*|w.im| :=by
    have h1:=Complex.norm_le_abs_re_add_abs_im ((C:ℂ)+w)
    rw [Complex.add_re,Complex.ofReal_re,abs_of_pos (by linarith [C_pos h]),
      Complex.add_im,Complex.ofReal_im,zero_add] at h1
    linarith
  have hpos:0<‖(C:ℂ)+w‖:=norm_pos_iff.mpr (shifted_ne h hw)
  have hh: (1/2:ℝ) ≤ |Real.sin ((C:ℂ)+w).arg| :=by
    rw [Complex.sin_arg,abs_div,abs_of_pos hpos,Complex.add_im,Complex.ofReal_im,zero_add]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  exact hh.trans Real.abs_sin_le_abs

lemma sin_q_lower_im {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re)
    (ht:C+w.re ≤ |w.im|) :
    (p-1)/(Real.pi*‖L C w‖) ≤ |Real.sin ((p-1)*(L C w).arg)| := by
  have hL:=L_norm_pos h hw
  have hphi: (1/2:ℝ)/‖L C w‖ ≤ |(L C w).arg| :=by
    calc
      _  ≤  |(L C w).im|/‖L C w‖:=div_le_div_of_nonneg_right (by
        unfold L; rw [Complex.log_im]; exact shifted_arg_lower h hw ht) hL.le
      _ = |Real.sin (L C w).arg| :=by rw [Complex.sin_arg,abs_div,abs_of_pos hL]
      _  ≤  _ := Real.abs_sin_le_abs
  have hq:0 ≤ p-1:=by linarith [h.1]
  have hqphi:|(p-1)*(L C w).arg| ≤ Real.pi/2:=
    (phase_q_bound h hw).trans (by linarith [Real.pi_gt_three])
  have hsin:=Real.mul_abs_le_abs_sin hqphi
  rw [abs_mul,abs_of_nonneg hq] at hsin
  have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphi hq)
    (by positivity:0 ≤ 2/Real.pi)
  calc
    _ = 2/Real.pi*((p-1)*((1/2:ℝ)/‖L C w‖)) :=by ring
    _  ≤  _ := hh.trans hsin

lemma G_norm_bridge {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖G p C w‖=‖w‖*‖A (p-1) C w‖/‖L C w‖ := by
  rw [G_norm h hw,A_norm_any h hw]
  rw [show p=(p-1)+1 by ring,Real.rpow_add (L_norm_pos h hw),Real.rpow_one]
  ring

def majorConst (p:ℝ):ℝ := 6+2*Real.pi/(p-1)

lemma majorConst_pos {p:ℝ} (hp:1<p) : 0<majorConst p := by unfold majorConst; positivity

theorem half_majorant_bound {p C:ℝ} (h:Good p C) {w:ℂ} (hw:0 ≤ w.re) :
    ‖G p C w‖ ≤ majorConst p*(G (p-1) C w).re+3*C := by
  have hq:0<p-1:=sub_pos.mpr h.1
  have hL:=L_norm_pos h hw
  have hnorm:‖w‖ ≤ w.re+|w.im| :=by simpa [abs_of_nonneg hw] using Complex.norm_le_abs_re_add_abs_im w
  have hGR:=Gq_re_nonneg h hw
  have hAnon:0 ≤ ‖A (p-1) C w‖:=norm_nonneg _
  have hK1:6 ≤ majorConst p:=by unfold majorConst; linarith [div_pos (show 0<2*Real.pi by positivity) hq]
  have hK2:2*Real.pi/(p-1) ≤ majorConst p:=by unfold majorConst; linarith
  by_cases ht:C+w.re ≤ |w.im|
  · have hwn:‖w‖ ≤ 2*|w.im| :=by linarith [C_pos h]
    have hsin:=sin_q_lower_im h hw ht
    have hterm:|w.im| *((p-1)/(Real.pi*‖L C w‖)) ≤ 
        |w.im| *|Real.sin ((p-1)*(L C w).arg)| :=mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
    have hmain:‖A (p-1) C w‖*(|w.im| *((p-1)/(Real.pi*‖L C w‖))) ≤ 
        (G (p-1) C w).re:=by
      rw [Gq_re_formula h hw]
      apply mul_le_mul_of_nonneg_left _ hAnon
      have hr:0 ≤ w.re*Real.cos ((p-1)*(L C w).arg):=mul_nonneg hw (by linarith [cos_q_lower h hw])
      linarith
    have hmain2:=mul_le_mul_of_nonneg_left hmain (show 0 ≤ 2*Real.pi/(p-1) by positivity)
    have he: (2*Real.pi/(p-1))*(‖A (p-1) C w‖*(|w.im| *((p-1)/(Real.pi*‖L C w‖))))
       = (2*|w.im|)*‖A (p-1) C w‖/‖L C w‖:=by
      field_simp [hq.ne',Real.pi_ne_zero,hL.ne'] <;> ring
    rw [he] at hmain2
    rw [G_norm_bridge h hw]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwn hAnon) hL.le).trans
      (hmain2.trans (mul_le_mul_of_nonneg_right hK2 hGR))).trans (by linarith [C_pos h])
  · have ht':|w.im|<C+w.re:=lt_of_not_ge ht
    by_cases hu:C ≤ w.re
    · have hwn:‖w‖ ≤ 3*w.re:=by linarith
      have hg:‖G p C w‖ ≤ ‖w‖*‖A (p-1) C w‖:=by
        rw [G_norm_bridge h hw]
        exact div_le_self (mul_nonneg (norm_nonneg _) hAnon) (L_norm_one h hw)
      have hh:=mul_le_mul_of_nonneg_right hwn hAnon
      have hfirst:=Gq_re_first h hw
      have hr:‖G p C w‖ ≤ 6*(G (p-1) C w).re:=by
        have hh2:=hg.trans hh
        linarith
      exact (hr.trans (mul_le_mul_of_nonneg_right hK1 hGR)).trans (by linarith [C_pos h])
    · have hu':w.re<C:=lt_of_not_ge hu
      have hwn:‖w‖ ≤ 3*C:=by linarith
      have hg:‖G p C w‖ ≤ ‖w‖:=by
        rw [G_norm h hw]
        exact div_le_self (norm_nonneg _) (Real.one_le_rpow (L_norm_one h hw) (p_pos h).le)
      exact (hg.trans hwn).trans (by linarith [mul_nonneg (majorConst_pos h.1).le hGR])

lemma Gq_holomorphicAt {p C:ℝ} (h:Good p C) (q:ℝ) {w:ℂ} (hw:0 ≤ w.re) :
    DifferentiableAt ℂ (G q C) w := by
  have hz:((C:ℂ)+w)∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (shifted_re h hw))
  have hl:L C w∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (L_pos h hw))
  have h1:HasDerivAt (fun z:ℂ=>(C:ℂ)+z) 1 w:=by simpa using (hasDerivAt_id w).const_add (C:ℂ)
  have h2:HasDerivAt (L C) (((C:ℂ)+w)⁻¹) w:=by
    unfold L; simpa [div_eq_mul_inv] using h1.clog hz
  have h3:= ((h2.clog hl).const_mul (-(q:ℂ))).cexp
  exact ((hasDerivAt_id w).mul h3).differentiableAt

def MajHol (p C:ℝ) (z:ℂ):ℂ :=
  (majorConst p:ℂ)*G (p-1) C (cayley z)+(3*C+‖G p C 1‖:ℝ)
def MajDisk (p C:ℝ) (z:ℂ):ℝ := (MajHol p C z).re
lemma MajDisk_formula (p C:ℝ) (z:ℂ) :
    MajDisk p C z=majorConst p*(G (p-1) C (cayley z)).re+3*C+‖G p C 1‖ := by
  simp [MajDisk,MajHol,Complex.add_re,Complex.mul_re]
  ring

theorem F_norm_majorized {p C:ℝ} (h:Good p C) {z:ℂ} (hz:z∈disk) :
    ‖F p C z‖ ≤ MajDisk p C z := by
  unfold F
  rw [norm_mul,Complex.norm_I,one_mul,MajDisk_formula]
  have hh:=half_majorant_bound h (show 0 ≤ (cayley z).re from (cayley_half hz).le)
  exact (norm_sub_le _ _).trans (by linarith)

lemma MajHol_diff {p C:ℝ} (h:Good p C) : DifferentiableOn ℂ (MajHol p C) disk := by
  intro z hz
  have hc:0 ≤ (cayley z).re:=(cayley_half hz).le
  have hh: DifferentiableAt ℂ (fun w=>G (p-1) C (cayley w)) z :=
    (Gq_holomorphicAt h (p-1) hc).comp z (cayley_hasDeriv hz).differentiableAt
  unfold MajHol
  exact ((hh.const_mul (majorConst p:ℂ)).add_const ((3*C+‖G p C 1‖:ℝ):ℂ)).differentiableWithinAt

theorem MajDisk_harmonic {p C:ℝ} (h:Good p C) : HarmonicOnNhd (MajDisk p C) disk := by
  have ha := (MajHol_diff h).analyticOnNhd (show IsOpen disk from Metric.isOpen_ball)
  exact fun z hz=>(ha z hz).harmonicAt_re

/-- Standard Hardy H1 in the normalized radial circle-average formulation. -/
def H1 (f:ℂ→ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ ∃ M:ℝ,∀ r:ℝ,0 < r → r < 1 → circleAverage (fun z=>‖f z‖) 0 r ≤ M

theorem F_H1 {p C:ℝ} (h:Good p C) : H1 (F p C) := by
  refine ⟨F_holomorphic h,MajDisk p C 0,?_⟩
  intro r hr hr1
  have hsub:Metric.closedBall (0:ℂ) |r|⊆disk:=by
    rw [abs_of_pos hr]
    exact Metric.closedBall_subset_ball hr1
  have hh: HarmonicOnNhd (MajDisk p C) (Metric.closedBall 0 |r|):=
    (MajDisk_harmonic h).mono hsub
  have hmean:=hh.circleAverage_eq
  rw [←hmean]
  apply circleAverage_mono
  · exact ((F_continuousOn h).norm.mono (Metric.sphere_subset_closedBall.trans hsub)).circleIntegrable'
  · exact (hh.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
  · intro z hz
    exact F_norm_majorized h (hsub (Metric.sphere_subset_closedBall hz))

#print axioms half_majorant_bound
#print axioms F_H1
end Essen
