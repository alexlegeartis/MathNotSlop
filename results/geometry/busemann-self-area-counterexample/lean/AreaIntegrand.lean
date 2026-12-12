import Zonal
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace BusemannCertificate
open Set intervalIntegral

noncomputable def normalSquare (x : ℝ) : ℝ :=
  (value R x * x - (1-x^2)*value R₁ x)^2/value U x

noncomputable def sect (x : ℝ) : ℝ :=
  ((List.range 7).map (fun j => (coeff j : ℝ) * (1-normalSquare x)^j)).sum

noncomputable def areaF (x : ℝ) : ℝ :=
  value R x * Real.sqrt (value U x) / sect x

lemma qx_value (x : ℝ) : value QX x = 1-x^2 := by
  rw [QX,value_sub,value_pow,value_X]
  simp [value,castList,eval]

lemma G_value (x : ℝ) : value G x = (1-x^2)*value R₁ x^2 := by
  simp [G,qx_value]

lemma U_value (x : ℝ) : value U x = value R x ^ 2 + value G x := by simp [U]

lemma W_value (x : ℝ) : value W x = (1-x^2)*(value R x + x*value R₁ x)^2 := by
  simp [W,RZ,qx_value]

lemma Ung (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ value G x := by
  rw [G_value]
  apply mul_nonneg _ (sq_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1+x)]

lemma Upos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < value U x := by
  have hp := (onUnit x hx.1 hx.2).1
  rw [U_value]
  nlinarith [Ung x hx, sq_pos_of_pos hp]

lemma section_id (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    sect x = value Den x / value U x^6 := by
  have hU := (Upos x hx).ne'
  have H := normal_identity (value R x) (value R₁ x) x
  have e : 1 - normalSquare x = value W x / value U x := by
    unfold normalSquare
    field_simp
    rw [U_value,G_value,W_value]
    exact H
  rw [sect,e,denominator_form x hU]

lemma section_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < sect x := by
  rw [section_id x hx]
  exact div_pos (onUnit x hx.1 hx.2).2.2.2 (pow_pos (Upos x hx) _)

lemma root_upper (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    value R x * Real.sqrt (value U x) ≤ value R x^2 + value G x / 2 := by
  have hr := (onUnit x hx.1 hx.2).1
  have hg := Ung x hx
  have hu := Upos x hx
  have hs : (value R x * Real.sqrt (value U x))^2 = value R x^2 * value U x := by
    rw [mul_pow,Real.sq_sqrt hu.le]
  have H : (value R x * Real.sqrt (value U x))^2 ≤
      (value R x^2+value G x/2)^2 := by
    rw [hs,U_value]
    nlinarith [sq_nonneg (value G x)]
  exact (sq_le_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _))
    (by positivity)).mp H

lemma area_point_le (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    areaF x ≤ fupper x := by
  have hD := section_pos x hx
  have hu := (Upos x hx).ne'
  have hd := (onUnit x hx.1 hx.2).2.2.2.ne'
  calc
    areaF x ≤ (value R x^2 + value G x/2) / sect x :=
      div_le_div_of_nonneg_right (root_upper x hx) hD.le
    _ = fupper x := by
      rw [section_id x hx]
      unfold fupper Num
      simp only [value_mul,value_pow,value_add,value_scal]
      push_cast
      field_simp

theorem normalized_radial_area_lt :
    (∫ x in (0:ℝ)..1, areaF x) < 9997/10000 := by
  have C (p : QPoly) : Continuous (value p) := eval_continuous (castList p)
  have hc : ContinuousOn sect (Icc (0:ℝ) 1) := by
    apply ContinuousOn.congr ((C Den).continuousOn.div ((C U).pow 6).continuousOn ?_)
      (fun x hx => section_id x hx)
    intro x hx
    exact (pow_pos (Upos x hx) 6).ne'
  have hA : ContinuousOn areaF (Icc (0:ℝ) 1) :=
    ((C R).continuousOn.mul (Real.continuous_sqrt.comp (C U)).continuousOn).div hc
      (fun x hx => (section_pos x hx).ne')
  have hF : ContinuousOn fupper (Icc (0:ℝ) 1) :=
    (C Num).continuousOn.div (C Den).continuousOn (fun x hx => ((onUnit x hx.1 hx.2).2.2.2).ne')
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have Aint : IntervalIntegrable areaF MeasureTheory.volume 0 1 := (by simpa [uIcc_of_le h01] using hA :
      ContinuousOn areaF (uIcc (0:ℝ) 1)).intervalIntegrable
  have Fint : IntervalIntegrable fupper MeasureTheory.volume 0 1 := (by simpa [uIcc_of_le h01] using hF :
      ContinuousOn fupper (uIcc (0:ℝ) 1)).intervalIntegrable
  exact (integral_mono_on h01 Aint Fint (fun x hx => area_point_le x hx)).trans_lt upper_integral

end BusemannCertificate
#print axioms BusemannCertificate.normalized_radial_area_lt
