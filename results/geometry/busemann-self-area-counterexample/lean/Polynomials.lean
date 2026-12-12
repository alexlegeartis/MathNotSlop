import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BusemannCertificate

def eval {A : Type*} [Semiring A] (x : A) : List A → A
  | [] => 0
  | a :: as => a + x * eval x as

def add {A : Type*} [Add A] : List A → List A → List A
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: add as bs

def scale {A : Type*} [Mul A] (a : A) (bs : List A) : List A :=
  bs.map (a * ·)

def mul {A : Type*} [Semiring A] : List A → List A → List A
  | [], _ => []
  | a :: as, bs => add (scale a bs) (0 :: mul as bs)

def substAffine {A : Type*} [Semiring A] (a h : A) : List A → List A
  | [] => []
  | v :: tail => add [v] (mul [a,h] (substAffine a h tail))

def neg {A : Type*} [Neg A] (xs : List A) : List A := xs.map (- ·)

theorem eval_add {A : Type*} [Semiring A] (x : A) (as bs : List A) :
    eval x (add as bs) = eval x as + eval x bs := by
  induction as generalizing bs with
  | nil => simp [add,eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add,eval]
    | cons b bs =>
      simp only [add, eval, ih, mul_add]
      ac_rfl

theorem eval_scale {A : Type*} [CommSemiring A] (x a : A) (bs : List A) :
    eval x (scale a bs) = a * eval x bs := by
  induction bs with
  | nil => simp [scale,eval]
  | cons b bs ih =>
    simpa [scale,eval] using
      (show a*b+x*eval x (scale a bs)=a*(b+x*eval x bs) by rw [ih]; ring)

theorem eval_mul {A : Type*} [CommSemiring A] (x : A) (as bs : List A) :
    eval x (mul as bs) = eval x as * eval x bs := by
  induction as with
  | nil => simp [mul,eval]
  | cons a as ih =>
    simp [mul,eval,eval_add,eval_scale,ih]
    ring

theorem eval_subst {A : Type*} [CommSemiring A] (x a h : A) (bs : List A) :
    eval x (substAffine a h bs) = eval (a+h*x) bs := by
  induction bs with
  | nil => simp [substAffine,eval]
  | cons v bs ih =>
    simp [substAffine,eval_add,eval_mul,eval,ih]
    ring

theorem eval_neg {A : Type*} [Ring A] (x : A) (bs : List A) :
    eval x (neg bs) = -eval x bs := by
  induction bs with
  | nil => simp [neg,eval]
  | cons b bs ih =>
    have h : eval x (List.map Neg.neg bs) = -eval x bs := ih
    simp [neg,eval,h,add_comm]

def negSum {A : Type*} [AddMonoid A] [Min A] (bs : List A) : A :=
  (bs.map (fun b => min b 0)).sum

def lower {A : Type*} [AddMonoid A] [Min A] : List A → A
  | [] => 0
  | b :: bs => b + negSum bs

theorem negSum_nonpos (bs : List ℝ) : negSum bs ≤ 0 := by
  induction bs with
  | nil => simp [negSum]
  | cons b bs ih =>
    exact add_nonpos (min_le_right b 0) ih

theorem eval_ge_negSum (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (as : List ℝ) :
    negSum as ≤ eval x as := by
  induction as with
  | nil => simp [negSum,eval]
  | cons a as ih =>
    have e : negSum as ≤ x * negSum as := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr (negSum_nonpos as))]
    exact add_le_add (min_le_left _ _) (e.trans (mul_le_mul_of_nonneg_left ih hx))

theorem eval_ge_lower (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (as : List ℝ) :
    lower as ≤ eval x as := by
  cases as with
  | nil => simp [lower,eval]
  | cons a as =>
    have e : negSum as ≤ x * negSum as := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr (negSum_nonpos as))]
    exact add_le_add (le_refl a) (e.trans (mul_le_mul_of_nonneg_left (eval_ge_negSum x hx h1 as) hx))


end BusemannCertificate
#print axioms BusemannCertificate.eval_ge_lower
