import MatrixBase
import Mathlib.Tactic
namespace StringIP
open Matrix
lemma A_raw : (A:Raw) = mat 5 0 0 8 := by
  rfl
lemma A_pow1 : (A:Raw)^1 = mat 5 0 0 8 := by
  rw [pow_one,A_raw]
lemma A_pow2 : (A:Raw)^2 = mat 12 0 0 12 := by
  rw [pow_succ,A_pow1,A_raw,mat_mul]
  decide
lemma A_order : orderOf (proj A) = 2 := by
  refine (orderOf_eq_iff (by decide : 0<2)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,A_pow2]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [A_pow1]; decide)
lemma C_raw : (C:Raw) = mat 0 12 1 0 := by
  rfl
lemma C_pow1 : (C:Raw)^1 = mat 0 12 1 0 := by
  rw [pow_one,C_raw]
lemma C_pow2 : (C:Raw)^2 = mat 12 0 0 12 := by
  rw [pow_succ,C_pow1,C_raw,mat_mul]
  decide
lemma C_order : orderOf (proj C) = 2 := by
  refine (orderOf_eq_iff (by decide : 0<2)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,C_pow2]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [C_pow1]; decide)
lemma Bp_raw : (Bp:Raw) = mat 3 2 8 10 := by
  rfl
lemma Bp_pow1 : (Bp:Raw)^1 = mat 3 2 8 10 := by
  rw [pow_one,Bp_raw]
lemma Bp_pow2 : (Bp:Raw)^2 = mat 12 0 0 12 := by
  rw [pow_succ,Bp_pow1,Bp_raw,mat_mul]
  decide
lemma Bp_order : orderOf (proj Bp) = 2 := by
  refine (orderOf_eq_iff (by decide : 0<2)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Bp_pow2]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Bp_pow1]; decide)
lemma Bm_raw : (Bm:Raw) = mat 4 1 9 9 := by
  rfl
lemma Bm_pow1 : (Bm:Raw)^1 = mat 4 1 9 9 := by
  rw [pow_one,Bm_raw]
lemma Bm_pow2 : (Bm:Raw)^2 = mat 12 0 0 12 := by
  rw [pow_succ,Bm_pow1,Bm_raw,mat_mul]
  decide
lemma Bm_order : orderOf (proj Bm) = 2 := by
  refine (orderOf_eq_iff (by decide : 0<2)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Bm_pow2]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Bm_pow1]; decide)
def Xp : SL := A * Bp
lemma Xp_raw : (Xp:Raw) = mat 2 10 12 2 := by
  change (mat 5 0 0 8) * (mat 3 2 8 10) = mat 2 10 12 2
  simp only [mat_mul]
  decide
lemma Xp_pow1 : (Xp:Raw)^1 = mat 2 10 12 2 := by
  rw [pow_one,Xp_raw]
lemma Xp_pow2 : (Xp:Raw)^2 = mat 7 1 9 7 := by
  rw [pow_succ,Xp_pow1,Xp_raw,mat_mul]
  decide
lemma Xp_pow3 : (Xp:Raw)^3 = mat 0 7 11 0 := by
  rw [pow_succ,Xp_pow2,Xp_raw,mat_mul]
  decide
lemma Xp_pow4 : (Xp:Raw)^4 = mat 6 1 9 6 := by
  rw [pow_succ,Xp_pow3,Xp_raw,mat_mul]
  decide
lemma Xp_pow5 : (Xp:Raw)^5 = mat 11 10 12 11 := by
  rw [pow_succ,Xp_pow4,Xp_raw,mat_mul]
  decide
lemma Xp_pow6 : (Xp:Raw)^6 = mat 12 0 0 12 := by
  rw [pow_succ,Xp_pow5,Xp_raw,mat_mul]
  decide
lemma Xp_order : orderOf (proj Xp) = 6 := by
  refine (orderOf_eq_iff (by decide : 0<6)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Xp_pow6]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Xp_pow1]; decide) | (rw [Xp_pow2]; decide) | (rw [Xp_pow3]; decide) | (rw [Xp_pow4]; decide) | (rw [Xp_pow5]; decide)
def Xm : SL := A * Bm
lemma Xm_raw : (Xm:Raw) = mat 7 5 7 7 := by
  change (mat 5 0 0 8) * (mat 4 1 9 9) = mat 7 5 7 7
  simp only [mat_mul]
  decide
lemma Xm_pow1 : (Xm:Raw)^1 = mat 7 5 7 7 := by
  rw [pow_one,Xm_raw]
lemma Xm_pow2 : (Xm:Raw)^2 = mat 6 5 7 6 := by
  rw [pow_succ,Xm_pow1,Xm_raw,mat_mul]
  decide
lemma Xm_pow3 : (Xm:Raw)^3 = mat 12 0 0 12 := by
  rw [pow_succ,Xm_pow2,Xm_raw,mat_mul]
  decide
lemma Xm_order : orderOf (proj Xm) = 3 := by
  refine (orderOf_eq_iff (by decide : 0<3)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Xm_pow3]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Xm_pow1]; decide) | (rw [Xm_pow2]; decide)
def Yp : SL := Bp * C
lemma Yp_raw : (Yp:Raw) = mat 2 10 10 5 := by
  change (mat 3 2 8 10) * (mat 0 12 1 0) = mat 2 10 10 5
  simp only [mat_mul]
  decide
lemma Yp_pow1 : (Yp:Raw)^1 = mat 2 10 10 5 := by
  rw [pow_one,Yp_raw]
lemma Yp_pow2 : (Yp:Raw)^2 = mat 0 5 5 8 := by
  rw [pow_succ,Yp_pow1,Yp_raw,mat_mul]
  decide
lemma Yp_pow3 : (Yp:Raw)^3 = mat 11 12 12 12 := by
  rw [pow_succ,Yp_pow2,Yp_raw,mat_mul]
  decide
lemma Yp_pow4 : (Yp:Raw)^4 = mat 12 1 1 11 := by
  rw [pow_succ,Yp_pow3,Yp_raw,mat_mul]
  decide
lemma Yp_pow5 : (Yp:Raw)^5 = mat 8 8 8 0 := by
  rw [pow_succ,Yp_pow4,Yp_raw,mat_mul]
  decide
lemma Yp_pow6 : (Yp:Raw)^6 = mat 5 3 3 2 := by
  rw [pow_succ,Yp_pow5,Yp_raw,mat_mul]
  decide
lemma Yp_pow7 : (Yp:Raw)^7 = mat 1 0 0 1 := by
  rw [pow_succ,Yp_pow6,Yp_raw,mat_mul]
  decide
lemma Yp_order : orderOf (proj Yp) = 7 := by
  refine (orderOf_eq_iff (by decide : 0<7)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Yp_pow7]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Yp_pow1]; decide) | (rw [Yp_pow2]; decide) | (rw [Yp_pow3]; decide) | (rw [Yp_pow4]; decide) | (rw [Yp_pow5]; decide) | (rw [Yp_pow6]; decide)
def Ym : SL := Bm * C
lemma Ym_raw : (Ym:Raw) = mat 1 9 9 4 := by
  change (mat 4 1 9 9) * (mat 0 12 1 0) = mat 1 9 9 4
  simp only [mat_mul]
  decide
lemma Ym_pow1 : (Ym:Raw)^1 = mat 1 9 9 4 := by
  rw [pow_one,Ym_raw]
lemma Ym_pow2 : (Ym:Raw)^2 = mat 4 6 6 6 := by
  rw [pow_succ,Ym_pow1,Ym_raw,mat_mul]
  decide
lemma Ym_pow3 : (Ym:Raw)^3 = mat 6 8 8 0 := by
  rw [pow_succ,Ym_pow2,Ym_raw,mat_mul]
  decide
lemma Ym_pow4 : (Ym:Raw)^4 = mat 0 8 8 7 := by
  rw [pow_succ,Ym_pow3,Ym_raw,mat_mul]
  decide
lemma Ym_pow5 : (Ym:Raw)^5 = mat 7 6 6 9 := by
  rw [pow_succ,Ym_pow4,Ym_raw,mat_mul]
  decide
lemma Ym_pow6 : (Ym:Raw)^6 = mat 9 9 9 12 := by
  rw [pow_succ,Ym_pow5,Ym_raw,mat_mul]
  decide
lemma Ym_pow7 : (Ym:Raw)^7 = mat 12 0 0 12 := by
  rw [pow_succ,Ym_pow6,Ym_raw,mat_mul]
  decide
lemma Ym_order : orderOf (proj Ym) = 7 := by
  refine (orderOf_eq_iff (by decide : 0<7)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Ym_pow7]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Ym_pow1]; decide) | (rw [Ym_pow2]; decide) | (rw [Ym_pow3]; decide) | (rw [Ym_pow4]; decide) | (rw [Ym_pow5]; decide) | (rw [Ym_pow6]; decide)
def Zp : SL := (A * Bp) * C
lemma Zp_raw : (Zp:Raw) = mat 10 11 2 1 := by
  change ((mat 5 0 0 8) * (mat 3 2 8 10)) * (mat 0 12 1 0) = mat 10 11 2 1
  simp only [mat_mul]
  decide
lemma Zp_pow1 : (Zp:Raw)^1 = mat 10 11 2 1 := by
  rw [pow_one,Zp_raw]
lemma Zp_pow2 : (Zp:Raw)^2 = mat 5 4 9 10 := by
  rw [pow_succ,Zp_pow1,Zp_raw,mat_mul]
  decide
lemma Zp_pow3 : (Zp:Raw)^3 = mat 6 7 6 5 := by
  rw [pow_succ,Zp_pow2,Zp_raw,mat_mul]
  decide
lemma Zp_pow4 : (Zp:Raw)^4 = mat 9 8 5 6 := by
  rw [pow_succ,Zp_pow3,Zp_raw,mat_mul]
  decide
lemma Zp_pow5 : (Zp:Raw)^5 = mat 2 3 10 9 := by
  rw [pow_succ,Zp_pow4,Zp_raw,mat_mul]
  decide
lemma Zp_pow6 : (Zp:Raw)^6 = mat 0 12 1 2 := by
  rw [pow_succ,Zp_pow5,Zp_raw,mat_mul]
  decide
lemma Zp_pow7 : (Zp:Raw)^7 = mat 11 12 1 0 := by
  rw [pow_succ,Zp_pow6,Zp_raw,mat_mul]
  decide
lemma Zp_pow8 : (Zp:Raw)^8 = mat 4 3 10 11 := by
  rw [pow_succ,Zp_pow7,Zp_raw,mat_mul]
  decide
lemma Zp_pow9 : (Zp:Raw)^9 = mat 7 8 5 4 := by
  rw [pow_succ,Zp_pow8,Zp_raw,mat_mul]
  decide
lemma Zp_pow10 : (Zp:Raw)^10 = mat 8 7 6 7 := by
  rw [pow_succ,Zp_pow9,Zp_raw,mat_mul]
  decide
lemma Zp_pow11 : (Zp:Raw)^11 = mat 3 4 9 8 := by
  rw [pow_succ,Zp_pow10,Zp_raw,mat_mul]
  decide
lemma Zp_pow12 : (Zp:Raw)^12 = mat 12 11 2 3 := by
  rw [pow_succ,Zp_pow11,Zp_raw,mat_mul]
  decide
lemma Zp_pow13 : (Zp:Raw)^13 = mat 12 0 0 12 := by
  rw [pow_succ,Zp_pow12,Zp_raw,mat_mul]
  decide
lemma Zp_order : orderOf (proj Zp) = 13 := by
  refine (orderOf_eq_iff (by decide : 0<13)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Zp_pow13]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Zp_pow1]; decide) | (rw [Zp_pow2]; decide) | (rw [Zp_pow3]; decide) | (rw [Zp_pow4]; decide) | (rw [Zp_pow5]; decide) | (rw [Zp_pow6]; decide) | (rw [Zp_pow7]; decide) | (rw [Zp_pow8]; decide) | (rw [Zp_pow9]; decide) | (rw [Zp_pow10]; decide) | (rw [Zp_pow11]; decide) | (rw [Zp_pow12]; decide)
def Zm : SL := (A * Bm) * C
lemma Zm_raw : (Zm:Raw) = mat 5 6 7 6 := by
  change ((mat 5 0 0 8) * (mat 4 1 9 9)) * (mat 0 12 1 0) = mat 5 6 7 6
  simp only [mat_mul]
  decide
lemma Zm_pow1 : (Zm:Raw)^1 = mat 5 6 7 6 := by
  rw [pow_one,Zm_raw]
lemma Zm_pow2 : (Zm:Raw)^2 = mat 2 1 12 0 := by
  rw [pow_succ,Zm_pow1,Zm_raw,mat_mul]
  decide
lemma Zm_pow3 : (Zm:Raw)^3 = mat 4 5 8 7 := by
  rw [pow_succ,Zm_pow2,Zm_raw,mat_mul]
  decide
lemma Zm_pow4 : (Zm:Raw)^4 = mat 3 2 11 12 := by
  rw [pow_succ,Zm_pow3,Zm_raw,mat_mul]
  decide
lemma Zm_pow5 : (Zm:Raw)^5 = mat 3 4 9 8 := by
  rw [pow_succ,Zm_pow4,Zm_raw,mat_mul]
  decide
lemma Zm_pow6 : (Zm:Raw)^6 = mat 4 3 10 11 := by
  rw [pow_succ,Zm_pow5,Zm_raw,mat_mul]
  decide
lemma Zm_pow7 : (Zm:Raw)^7 = mat 2 3 10 9 := by
  rw [pow_succ,Zm_pow6,Zm_raw,mat_mul]
  decide
lemma Zm_pow8 : (Zm:Raw)^8 = mat 5 4 9 10 := by
  rw [pow_succ,Zm_pow7,Zm_raw,mat_mul]
  decide
lemma Zm_pow9 : (Zm:Raw)^9 = mat 1 2 11 10 := by
  rw [pow_succ,Zm_pow8,Zm_raw,mat_mul]
  decide
lemma Zm_pow10 : (Zm:Raw)^10 = mat 6 5 8 9 := by
  rw [pow_succ,Zm_pow9,Zm_raw,mat_mul]
  decide
lemma Zm_pow11 : (Zm:Raw)^11 = mat 0 1 12 11 := by
  rw [pow_succ,Zm_pow10,Zm_raw,mat_mul]
  decide
lemma Zm_pow12 : (Zm:Raw)^12 = mat 7 6 7 8 := by
  rw [pow_succ,Zm_pow11,Zm_raw,mat_mul]
  decide
lemma Zm_pow13 : (Zm:Raw)^13 = mat 12 0 0 12 := by
  rw [pow_succ,Zm_pow12,Zm_raw,mat_mul]
  decide
lemma Zm_order : orderOf (proj Zm) = 13 := by
  refine (orderOf_eq_iff (by decide : 0<13)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,Zm_pow13]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [Zm_pow1]; decide) | (rw [Zm_pow2]; decide) | (rw [Zm_pow3]; decide) | (rw [Zm_pow4]; decide) | (rw [Zm_pow5]; decide) | (rw [Zm_pow6]; decide) | (rw [Zm_pow7]; decide) | (rw [Zm_pow8]; decide) | (rw [Zm_pow9]; decide) | (rw [Zm_pow10]; decide) | (rw [Zm_pow11]; decide) | (rw [Zm_pow12]; decide)
def AC : SL := A * C
lemma AC_raw : (AC:Raw) = mat 0 8 8 0 := by
  change (mat 5 0 0 8) * (mat 0 12 1 0) = mat 0 8 8 0
  simp only [mat_mul]
  decide
lemma AC_pow1 : (AC:Raw)^1 = mat 0 8 8 0 := by
  rw [pow_one,AC_raw]
lemma AC_pow2 : (AC:Raw)^2 = mat 12 0 0 12 := by
  rw [pow_succ,AC_pow1,AC_raw,mat_mul]
  decide
lemma AC_order : orderOf (proj AC) = 2 := by
  refine (orderOf_eq_iff (by decide : 0<2)).mpr ⟨?_,?_⟩
  · rw [proj_pow_one,AC_pow2]
    decide
  · intro j hj hj0
    interval_cases j
    all_goals change ¬(_ = (1:H))
    all_goals rw [proj_pow_one]
    all_goals first | (rw [AC_pow1]; decide)
lemma ac_commute : Commute a c := by
  change proj A * proj C = proj C * proj A
  rw [←map_mul,←map_mul]
  apply proj_eq_neg
  change mat 5 0 0 8 * mat 0 12 1 0 = -(mat 0 12 1 0 * mat 5 0 0 8)
  rw [mat_mul,mat_mul,mat_neg]
  decide
lemma ac_ne : a≠c := by
  intro h; have h2 := AC_order
  have h2' : orderOf (a*c)=2 := by simpa [AC,map_mul] using h2
  have hc : c*c=1 := by
    have H := pow_orderOf_eq_one c
    change (proj C)^(orderOf (proj C))=1 at H
    rw [C_order,pow_two] at H; exact H
  rw [h,hc,orderOf_one] at h2'; omega
def ConjS : SL := ⟨mat 1 1 7 8,by rw [mat_det]; decide⟩
lemma conjugacy_b : IsConj bp bm := by
  have h : ConjS*Bp=Bm*ConjS := by
    apply Subtype.ext
    change mat 1 1 7 8 * mat 3 2 8 10 = mat 4 1 9 9 * mat 1 1 7 8
    rw [mat_mul,mat_mul]; decide
  apply isConj_iff.mpr
  refine ⟨proj ConjS,?_⟩
  change proj ConjS * proj Bp * (proj ConjS)⁻¹ = proj Bm
  rw [←map_mul,h,map_mul,mul_inv_cancel_right]
end StringIP
