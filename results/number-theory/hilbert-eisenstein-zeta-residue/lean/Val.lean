import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace EisensteinCongruence
open Filter
open scoped Filter

structure Valuation (F : Type*) [Field F] where
  val : F → WithTop ℤ
  zero : val 0 = ⊤
  one : val 1 = 0
  mul : ∀ a b, val (a*b) = val a+val b
  neg : ∀ a, val (-a)=val a
  sum : ∀ a b, min (val a) (val b) ≤ val (a+b)

variable {F : Type*} [Field F]

theorem sub_bound (V : Valuation F) (a b : F) :
    min (V.val a) (V.val b) ≤ V.val (a-b) := by
  simpa only [sub_eq_add_neg, V.neg] using V.sum a (-b)

theorem close_or_equal_val (V : Valuation F) {A R : F} {B : ℤ}
    (h : (B : WithTop ℤ) ≤ V.val (A-R)) :
    if V.val R < (B : WithTop ℤ) then V.val A = V.val R
    else (B : WithTop ℤ) ≤ V.val A := by
  split
  next hl =>
    have hlo : V.val R ≤ V.val A := by
      have hh := V.sum (A-R) R
      rw [sub_add_cancel] at hh
      exact (le_min (hl.le.trans h) le_rfl).trans hh
    by_contra! hne
    have H := sub_bound V R A
    rw [show R-A=-(A-R) by ring,V.neg] at H
    have low := (le_min (show V.val R ≤ V.val A from hlo) le_rfl :
      V.val R ≤ min (V.val A) (V.val R))
    have y := V.sum (R-A) A
    rw [sub_add_cancel,show R-A=-(A-R) by ring,V.neg] at y
    have g : V.val R < min (V.val (A-R)) (V.val A) :=
      lt_min (hl.trans_le h) (lt_of_le_of_ne hlo (Ne.symm hne))
    exact (not_lt_of_ge y) g
  next hn =>
    have hh := V.sum (A-R) R
    rw [sub_add_cancel] at hh
    exact (le_min h (le_of_not_gt hn)).trans hh

theorem limit_value_bound (V : Valuation F) {A R : F} {B : ℤ}
    (s : ℕ → F)
    (close : ∀ᶠ n in Filter.atTop, (B : WithTop ℤ) ≤ V.val (A-s n))
    (conv : ∀ C : ℤ, ∀ᶠ n in Filter.atTop, (C : WithTop ℤ) ≤ V.val (s n-R)) :
    (B : WithTop ℤ) ≤ V.val (A-R) := by
  have E := close.and (conv B)
  obtain ⟨n,h₁,h₂⟩ := E.exists
  have z := V.sum (A-s n) (s n-R)
  rw [show A-s n+(s n-R)=A-R by ring] at z
  exact (le_min h₁ h₂).trans z

theorem effective_pole (V : Valuation F) {z u R : F} {b k : ℤ}
    (vu : V.val u = (b+k : ℤ)) (cl : ((b+k : ℤ) : WithTop ℤ) ≤ V.val (u*z-R)) :
    if V.val R < ((b+k : ℤ) : WithTop ℤ) then
      ∃ r : ℤ, V.val R = r ∧ V.val z = (r-(b+k) : ℤ)
    else 0 ≤ V.val z := by
  split
  next h =>
    have he := close_or_equal_val V cl
    rw [if_pos h,V.mul,vu] at he
    cases hr : V.val R with
    | top => simp [hr] at h
    | coe r =>
      have hz : V.val z ≠ ⊤ := by intro hh; simp [hh,hr] at he
      obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hz
      have hzj : V.val z = (j:WithTop ℤ) := hj.symm
      rw [hr,hzj,← WithTop.coe_add,WithTop.coe_inj] at he
      refine ⟨r,rfl,?_⟩
      rw [hzj, WithTop.coe_inj]
      linarith
  next h =>
    have he := close_or_equal_val V cl
    rw [if_neg h,V.mul,vu] at he
    cases hr : V.val z with
    | top => simp
    | coe r =>
      rw [hr,← WithTop.coe_add,WithTop.coe_le_coe] at he
      exact WithTop.coe_le_coe.mpr (by linarith)

#print axioms effective_pole
#print axioms limit_value_bound
end EisensteinCongruence
