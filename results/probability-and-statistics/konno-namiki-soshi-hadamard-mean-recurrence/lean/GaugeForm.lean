import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import RealCoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Basic
import Walk
open scoped ComplexConjugate
namespace KNS
lemma phases (a b c d : ℂ) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ha : ‖a‖=r) (hb : ‖b‖=s) (hd : ‖d‖=r)
    (h : conj a*c+conj b*d=0) :
    ∃ u v w : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ ‖w‖=1 ∧
      a=u*r ∧ b=u*w*s ∧ c=v*conj w*s ∧ d= -(v*r) := by
  let u := a/(r:ℂ)
  let v := -d/(r:ℂ)
  let w := b/(u*s)
  have hu : ‖u‖=1 := by simp [u,norm_div,ha,abs_of_pos hr,hr.ne']
  have hv : ‖v‖=1 := by simp [v,norm_div,hd,abs_of_pos hr,hr.ne']
  have hw : ‖w‖=1 := by simp [w,norm_div,norm_mul,hb,hu,abs_of_pos hs,hs.ne']
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have ea : a=u*r := (div_mul_cancel₀ _ hr').symm
  have ed : d= -(v*r) := by unfold v; rw [div_mul_cancel₀ _ hr',neg_neg]
  have eb : b=u*w*s := by unfold w; field_simp
  refine ⟨u,v,w,hu,hv,hw,ea,eb,?_,ed⟩
  have hane : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact hr.ne')
  apply mul_left_cancel₀ (show conj a ≠ 0 by simpa using hane)
  rw [eq_neg_of_add_eq_zero_left h,ea,eb,ed]
  simp only [map_mul,Complex.conj_ofReal]
  ring
end KNS
open Matrix
open scoped Matrix
namespace KNS
noncomputable def gd (u v : ℂ) : Mat := !![u,0;0,v]
lemma gauge_norms (C : Coin) :
    ‖C.C 0 0‖^2+‖C.C 0 1‖^2=1 ∧ ‖C.C 1 1‖=‖C.C 0 0‖ ∧ ‖C.C 1 0‖=‖C.C 0 1‖ := by
  have R (i : Fin 2) : ‖C.C i 0‖^2+‖C.C i 1‖^2=1 := by
    have h := congrArg (fun M : Mat => M i i) C.right
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      ← starRingEnd_apply,Complex.mul_conj,Matrix.one_apply_eq] at h
    exact_mod_cast (by simpa only [Complex.normSq_eq_norm_sq] using h :
      ((‖C.C i 0‖^2 : ℝ):ℂ) + ((‖C.C i 1‖^2 : ℝ):ℂ) = 1)
  have L : ‖C.C 0 0‖^2+‖C.C 1 0‖^2=1 := by
    have h := congrArg (fun M : Mat => M 0 0) C.left
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    rw [mul_comm (star _),mul_comm (star _)] at h
    simp only [← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  exact ⟨R 0,by nlinarith [R 1,norm_nonneg (C.C 1 1),norm_nonneg (C.C 0 0)],
    by nlinarith [R 0,norm_nonneg (C.C 1 0),norm_nonneg (C.C 0 1)]⟩
lemma gauge_form (C : Coin) (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (er : r=‖C.C 0 0‖) (es : s=Real.sqrt (1-r^2)) (h : r^2+s^2=1) :
    ∃ u v w : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ ‖w‖=1 ∧
      C.C = gd u v * gd w 1 * (realCoin r s h).C * (gd w 1)ᴴ := by
  obtain ⟨h1,h2,_⟩ := gauge_norms C
  have eb : ‖C.C 0 1‖=s := by rw [es,er,show 1-‖C.C 0 0‖^2=‖C.C 0 1‖^2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]
  have cross : conj (C.C 0 0)*C.C 1 0 + conj (C.C 0 1)*C.C 1 1 = 0 := by
    have hh := congrArg (fun M : Mat => M 1 0) C.right
    simpa [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply,
      mul_comm] using hh
  obtain ⟨u,v,w,hu,hv,hw,ea,eb',ec,ed⟩ :=
    phases _ _ _ _ r s hr hs er.symm eb (h2.trans er.symm) cross
  have hw' : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gd,realCoin,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      ea,eb',ec,ed,← starRingEnd_apply] <;>
    first | ring1 | linear_combination -(u*(r:ℂ))*hw'
end KNS
