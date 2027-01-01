import Signs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace RS
abbrev Three := Option Bool
def p3 (d : ℝ) : Three→ℝ
  | none => 1-d
  | some _ => d/2
def q3 (e : ℝ) : Three→ℝ
  | none => e
  | some _ => (1-e)/2
def g3 : Three→ℝ
  | none => 0
  | some b => sgn b
def w3 (d e : ℝ) (x : Three) := p3 d x/q3 e x
def law3 (e : ℝ) {n : ℕ} (x : Fin n→Three) := ∏ i,q3 e (x i)
def est3 (d e : ℝ) {n : ℕ} (x : Fin n→Three) :=
  (∑ i,w3 d e (x i)*g3 (x i))/(∑ i,w3 d e (x i))
def mse3 (d e : ℝ) (n : ℕ) := ∑ x : Fin n→Three,law3 e x*(est3 d e x)^2
def var3 (d e : ℝ) := ∑ x : Three,q3 e x*(w3 d e x*g3 x)^2

theorem p3_sum (d : ℝ) : ∑ x : Three,p3 d x=1 := by rw [Fintype.sum_option,Fintype.sum_bool]; simp [p3] <;> ring
theorem q3_sum (e : ℝ) : ∑ x : Three,q3 e x=1 := by rw [Fintype.sum_option,Fintype.sum_bool]; simp [q3] <;> ring
theorem p3_pos {d : ℝ} (hd : 0<d) (hd1 : d<1) (x : Three) : 0<p3 d x := by
  cases x <;> simp [p3] <;> linarith
theorem q3_pos {e : ℝ} (he : 0<e) (he1 : e<1) (x : Three) : 0<q3 e x := by
  cases x <;> simp [q3] <;> linarith
theorem p3_mean (d : ℝ) : ∑ x : Three,p3 d x*g3 x=0 := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [p3,g3,sgn]
theorem p3_abs (d : ℝ) : ∑ x : Three,p3 d x*|g3 x|=d := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [p3,g3,sgn] <;> ring
theorem g3_bound (x : Three) : |g3 x|≤1 := by cases x with
  | none => simp [g3]
  | some b => cases b <;> norm_num [g3,sgn]
theorem w3_pos {d e : ℝ} (hd : 0<d) (hd1 : d<1) (he : 0<e) (he1 : e<1) (x : Three) : 0<w3 d e x :=
  div_pos (p3_pos hd hd1 _) (q3_pos he he1 _)
theorem w3_some (d e : ℝ) (b : Bool) : w3 d e (some b)=d/(1-e) := by
  change (d/2)/((1-e)/2)=d/(1-e)
  by_cases h : 1-e=0
  · simp [h]
  · field_simp [h] <;> ring
theorem w3_half_bounded {d : ℝ} (hd : 0<d) (hd1 : d<1) (x : Three) : w3 d (1/2) x≤2 := by
  cases x with
  | none => simp [w3,p3,q3]; linarith
  | some b => rw [w3_some]; norm_num; linarith

theorem law3_sum (e : ℝ) (n : ℕ) : ∑ x : Fin n→Three,law3 e x=1 := by
  unfold law3
  simpa only [Fintype.piFinset_univ,q3_sum,prod_const_one] using
    (Finset.prod_univ_sum (κ:=fun _ : Fin n=>Three) (fun _=>univ) (fun _=>q3 e)).symm
theorem law3_pos {e : ℝ} (he : 0<e) (he1 : e<1) {n : ℕ} (x : Fin n→Three) : 0<law3 e x :=
  prod_pos fun i _=>q3_pos he he1 _
theorem var3_eq (d : ℝ) {e : ℝ} (he1 : e<1) : var3 d e=d^2/(1-e) := by
  unfold var3
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [g3,p3,q3,w3_some,sgn,Bool.false_eq_true,if_false,if_true,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  field_simp [show 1-e≠0 by linarith]
  ring

def signEmbed (n : ℕ) : (Fin n→Bool) ↪ (Fin n→Three) where
  toFun x i := some (x i)
  inj' := by intro x y h; funext i; exact Option.some.inj (congrFun h i)

theorem law3_sign (e : ℝ) {n : ℕ} (x : Fin n→Bool) :
    law3 e (signEmbed n x)=((1-e)/2)^n := by
  change (∏ i : Fin n,q3 e (some (x i)))=((1-e)/2)^n
  simp [q3,div_pow]
theorem est3_sign {d e : ℝ} (hd : 0<d) (he1 : e<1) {n : ℕ} (hn : 0<n) (x : Fin n→Bool) :
    est3 d e (signEmbed n x)=(∑ i,sgn (x i))/n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h : d/(1-e)≠0 := (div_pos hd (sub_pos.mpr he1)).ne'
  change (∑ i,w3 d e (some (x i))*g3 (some (x i)))/(∑ i,w3 d e (some (x i)))=_
  simp only [w3_some,g3,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [h,hn'.ne',hd.ne',show 1-e≠0 by linarith] <;> ring

theorem mse3_lower {d e : ℝ} (hd : 0<d) (he : 0<e) (he1 : e<1) {n : ℕ} (hn : 0<n) :
    (1-e)^n/(n:ℝ)≤mse3 d e n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have H := sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map (signEmbed n)))
    (f:=fun x : Fin n→Three=>law3 e x*(est3 d e x)^2)
    (fun x _ _=>mul_nonneg (law3_pos he he1 x).le (sq_nonneg _))
  rw [sum_map] at H
  have E : (∑ x : Fin n→Bool,law3 e (signEmbed n x)*(est3 d e (signEmbed n x))^2)=(1-e)^n/(n:ℝ) := by
    simp_rw [law3_sign,est3_sign hd he1 hn,div_pow,div_eq_mul_inv]
    rw [←mul_sum]
    simp_rw [mul_comm _ ((n:ℝ)^2)⁻¹]
    rw [←mul_sum,sign_square]
    field_simp [hn'.ne'] <;> ring
  rw [E] at H
  exact H

theorem three_ratio {d e : ℝ} (hd : 0<d) (hd1 : d<1) (he : 0<e) (he1 : e<1)
    {n : ℕ} (hn : 0<n) :
    (1-e)^(n+1)*(1/d)^2≤(n:ℝ)*mse3 d e n/var3 d e := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hv : 0<d^2/(1-e) := by positivity
  have h := (div_le_iff₀ hn').1 (mse3_lower hd he he1 hn)
  rw [var3_eq d he1]
  apply (le_div_iff₀ hv).2
  rw [show (1-e)^(n+1)*(1/d)^2*(d^2/(1-e))=(1-e)^n by rw [pow_succ]; field_simp [hd.ne',show 1-e≠0 by linarith] <;> ring]
  simpa only [mul_comm] using h

theorem three_unbounded (n : ℕ) (hn : 0<n) (R : ℝ) :
    ∃ d : ℝ,0<d ∧ d<1 ∧ (∀ x,w3 d (1/2) x≤2) ∧ R<(n:ℝ)*mse3 d (1/2) n/var3 d (1/2) := by
  let c := (1/2:ℝ)^(n+1)
  have hc : 0<c := by positivity
  have hc1 : c≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  let d := c/(2*(|R|+1))
  have hd : 0<d := by positivity
  have hd1 : d<1 := (div_lt_one (by positivity)).2 (by linarith [abs_nonneg R])
  have ht := three_ratio hd hd1 (e:=1/2) (by norm_num) (by norm_num) hn
  refine ⟨d,hd,hd1,w3_half_bounded hd hd1,?_⟩
  have HH : (1-(1/2:ℝ))^(n+1)=c := by congr 1 <;> norm_num
  rw [HH] at ht
  have H₁ : 2*(|R|+1)≤c*(1/d)^2 := by
    calc
      _ = c/d := by unfold d; field_simp [hc.ne',show 2*(|R|+1)≠0 by positivity] <;> ring
      _ ≤ c*(1/d)^2 := by
        have h : 1≤1/d := (one_le_div hd).2 hd1.le
        rw [show c/d=c*(1/d) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h (show 0≤1/d by positivity)]) hc.le
  exact (by linarith [le_abs_self R,abs_nonneg R] : R<2*(|R|+1)).trans_le (H₁.trans ht)

end RS
