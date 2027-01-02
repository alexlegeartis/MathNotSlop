import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BlockEval
noncomputable section
def q (m : ℝ) := 1-4/m+2/(m*(m-1))
def qd (d t : ℝ) := 1-4*t/(1-d*t)+2*t^2/((1-d*t)*(1-(d+1)*t))
lemma shifted_eq (n d : ℕ) (hn : 16 ≤ n) (hd : d ≤ 6) :
    q ((n-d:ℕ):ℝ) = qd d (1/(n:ℝ)) := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (d:ℝ) ≤ 6 := by exact_mod_cast hd
  rw [Nat.cast_sub (show d ≤ n by omega)]
  have h : (0:ℝ)<n := by linarith
  have a : 1-(d:ℝ)*(1/n) = ((n:ℝ)-d)/n := by field_simp <;> ring
  have b : 1-((d:ℝ)+1)*(1/n) = ((n:ℝ)-d-1)/n := by field_simp <;> ring
  unfold q qd
  rw [a,b]
  have p : (0:ℝ)<(n:ℝ)-d := by linarith
  have r : (0:ℝ)<(n:ℝ)-d-1 := by linarith
  field_simp [p.ne',r.ne',h.ne'] <;> ring
lemma shift_error (n d k : ℕ) (hn : 16 ≤ n) (hd : d ≤ 6) :
    (1/((n-d:ℕ):ℝ))^k ≤ 2^k*(1/(n:ℝ))^k := by
  rw [←mul_pow,Nat.cast_sub (by omega : d ≤ n)]
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (d:ℝ) ≤ 6 := by exact_mod_cast hd
  have h : (0:ℝ)<n := by linarith
  have p : (0:ℝ)<(n:ℝ)-d := by linarith
  apply pow_le_pow_left₀ (by positivity)
  rw [←mul_div_assoc,div_le_div_iff₀ p h]
  linarith

lemma shift3_3 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 3 t - (1-4*t-10*t^2)| ≤ 100*t^3 := by
  let a := 1-3*t
  let b := 1-(3+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 3 t - (1-4*t-10*t^2) = ((120*t-22)/(a*b))*t^3 := by
    change 1-4*t/a+2*t^2/(a*b)-(1-4*t-10*t^2) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
lemma shift4_2 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 4 t - (1-4*t)| ≤ 100*t^2 := by
  let a := 1-4*t
  let b := 1-(4+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 4 t - (1-4*t) = ((80*t-14)/(a*b))*t^2 := by
    change 1-4*t/a+2*t^2/(a*b)-(1-4*t) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
lemma shift5_1 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 5 t - (1)| ≤ 100*t^1 := by
  let a := 1-5*t
  let b := 1-(5+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 5 t - (1) = ((26*t-4)/(a*b))*t^1 := by
    change 1-4*t/a+2*t^2/(a*b)-(1) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
lemma shift6_1 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 6 t - (1)| ≤ 100*t^1 := by
  let a := 1-6*t
  let b := 1-(6+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 6 t - (1) = ((30*t-4)/(a*b))*t^1 := by
    change 1-4*t/a+2*t^2/(a*b)-(1) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
lemma shift3_2 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 3 t - (1-4*t)| ≤ 100*t^2 := by
  let a := 1-3*t
  let b := 1-(3+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 3 t - (1-4*t) = ((48*t-10)/(a*b))*t^2 := by
    change 1-4*t/a+2*t^2/(a*b)-(1-4*t) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
lemma shift4_1 (t : ℝ) (ht : 0<t) (hu : t≤1/16) :
    |qd 4 t - (1)| ≤ 100*t^1 := by
  let a := 1-4*t
  let b := 1-(4+1)*t
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h : 1/4 ≤ a*b := by nlinarith
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  have eq : qd 4 t - (1) = ((22*t-4)/(a*b))*t^1 := by
    change 1-4*t/a+2*t^2/(a*b)-(1) = _
    field_simp [pa.ne',pb.ne']
    <;> unfold a b <;> ring
  rw [eq,abs_mul,abs_pow,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
  rw [abs_div,abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb),abs_le]
  constructor <;> linarith
end
end BlockEval
