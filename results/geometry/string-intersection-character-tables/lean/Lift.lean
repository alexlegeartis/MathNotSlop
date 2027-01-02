import Numeric
import PairIP
namespace StringIP
open Matrix
abbrev C₂ := Multiplicative (ZMod 2)
abbrev G := H × C₂
def j₂ : C₂ := Multiplicative.ofAdd 1
def central : G := (1,j₂)
lemma j_sq : j₂*j₂=1 := by decide
lemma j_ne : j₂≠1 := by decide
lemma j_pow3 : j₂^3= j₂ := by decide
lemma j_pow7 : j₂^7= j₂ := by decide
lemma j_order : orderOf j₂=2 := by
  apply orderOf_eq_prime
  · rw [pow_two,j_sq]
  · exact j_ne
lemma C₂_cases (z : C₂) : z=1 ∨ z=j₂ := by
  have E : ∀ z:ZMod 2,z=0 ∨ z=1 := by decide
  exact E z.toAdd
def projected (b:H) : Fin 3→H := ![a,b,c]
def lifted (b:H) : Fin 3→G := ![(a,j₂),(b,1),(c,j₂)]
abbrev rp := lifted bp
abbrev rm := lifted bm
lemma project0 (b:H) : projected b 0=a := rfl
lemma project1 (b:H) : projected b 1=b := rfl
lemma project2 (b:H) : projected b 2=c := rfl
lemma lift0 (b:H) : lifted b 0=(a,j₂) := rfl
lemma lift1 (b:H) : lifted b 1=(b,1) := rfl
lemma lift2 (b:H) : lifted b 2=(c,j₂) := rfl
lemma order_a : orderOf a=2 := A_order
lemma order_c : orderOf c=2 := C_order
lemma order_bp : orderOf bp=2 := Bp_order
lemma order_bm : orderOf bm=2 := Bm_order
lemma ord_ac : orderOf (a*c)=2 := by simpa [AC,map_mul] using AC_order
lemma ord_abp : orderOf (a*bp)=6 := by simpa [Xp,map_mul] using Xp_order
lemma ord_abm : orderOf (a*bm)=3 := by simpa [Xm,map_mul] using Xm_order
lemma ord_bpc : orderOf (bp*c)=7 := by simpa [Yp,map_mul] using Yp_order
lemma ord_bmc : orderOf (bm*c)=7 := by simpa [Ym,map_mul] using Ym_order
lemma ord_abpc : orderOf (a*bp*c)=13 := by simpa [Zp,map_mul] using Zp_order
lemma ord_abmc : orderOf (a*bm*c)=13 := by simpa [Zm,map_mul] using Zm_order
lemma sq_a : a*a=1 := sq_order_two order_a
lemma sq_c : c*c=1 := sq_order_two order_c
lemma a_ne : a≠1 := order_two_ne order_a
lemma c_ne : c≠1 := order_two_ne order_c
lemma distinct_ab {b:H} (hb:orderOf b=2) (h:orderOf (a*b)≠1) : a≠b := by
  intro e; apply h
  rw [e,sq_order_two hb,orderOf_one]
lemma distinct_bc {b:H} (hb:orderOf b=2) (h:orderOf (b*c)≠1) : b≠c := by
  intro e; apply h
  rw [←e,sq_order_two hb,orderOf_one]
lemma lift_inv (b:H) (h:orderOf b=2) : Inv (lifted b) := by
  intro i
  have H : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases H with rfl|rfl|rfl
  · rw [lift0]; exact ⟨Prod.ext sq_a j_sq,fun h=>j_ne (congrArg Prod.snd h)⟩
  · rw [lift1]; exact ⟨Prod.ext (sq_order_two h) (by simp),fun e=>order_two_ne h (congrArg Prod.fst e)⟩
  · rw [lift2]; exact ⟨Prod.ext sq_c j_sq,fun h=>j_ne (congrArg Prod.snd h)⟩
lemma lift_string (b:H) : IsString (lifted b) := by
  intro i j h
  have hi : i=0 := by omega
  have hj : j=2 := by omega
  rw [hi,hj,lift0,lift2]
  exact Prod.ext ac_commute rfl
lemma ord_left (b:H) : orderOf (lifted b 0 * lifted b 1)=Nat.lcm (orderOf (a*b)) 2 := by
  rw [lift0,lift1]
  change orderOf (a*b,j₂*1)=_
  rw [mul_one,Prod.orderOf_mk,j_order]
lemma ord_right (b:H) : orderOf (lifted b 1 * lifted b 2)=Nat.lcm (orderOf (b*c)) 2 := by
  rw [lift1,lift2]
  change orderOf (b*c,1*j₂)=_
  rw [one_mul,Prod.orderOf_mk,j_order]
lemma rp_left : orderOf (rp 0*rp 1)=6 := by rw [ord_left,ord_abp]; decide
lemma rm_left : orderOf (rm 0*rm 1)=6 := by rw [ord_left,ord_abm]; decide
lemma rp_right : orderOf (rp 1*rp 2)=14 := by rw [ord_right,ord_bpc]; decide
lemma rm_right : orderOf (rm 1*rm 2)=14 := by rw [ord_right,ord_bmc]; decide
lemma rp_inv : Inv rp := lift_inv bp order_bp
lemma rm_inv : Inv rm := lift_inv bm order_bm
lemma same_marks : SameMarks rp rm := by
  constructor
  · intro i
    have H : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases H with rfl|rfl|rfl
    · change IsConj (lifted bp 0) (lifted bm 0)
      rw [lift0,lift0]
    · change IsConj (lifted bp 1) (lifted bm 1)
      rw [lift1,lift1]
      obtain ⟨x,hx⟩ := isConj_iff.mp conjugacy_b
      apply isConj_iff.mpr
      refine ⟨(x,1),?_⟩
      exact Prod.ext hx (by simp)
    · change IsConj (lifted bp 2) (lifted bm 2)
      rw [lift2,lift2]
  · intro i j h
    have H : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) := by omega
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [rp_left,rm_left]
    · rw [rp_right,rm_right]
lemma right_central (b:H) (h:orderOf (b*c)=7) : (lifted b 1*lifted b 2)^7=central := by
  rw [lift1,lift2]
  have H := pow_orderOf_eq_one (b*c)
  rw [h] at H
  exact Prod.ext H j_pow7
lemma minus_left_central : (rm 0*rm 1)^3=central := by
  change (lifted bm 0*lifted bm 1)^3=central
  rw [lift0,lift1]
  have H := pow_orderOf_eq_one (a*bm)
  rw [ord_abm] at H
  exact Prod.ext H j_pow3
end StringIP
