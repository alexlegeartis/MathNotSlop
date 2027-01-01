import Constants

namespace FromHH
open Finset

theorem central_factor (k : ℕ) : (Nat.choose (2*k) k : ℝ)=
    ((2*k).factorial:ℝ)/(k.factorial:ℝ)^2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)
  have he : 2*k-k=k := by omega
  rw [he] at h
  have H : (Nat.choose (2*k) k:ℝ)*(k.factorial:ℝ)*(k.factorial:ℝ)=((2*k).factorial:ℝ) := by exact_mod_cast h
  apply (eq_div_iff (show (k.factorial:ℝ)^2≠0 by positivity)).2
  nlinarith

theorem factorial_double_succ (k : ℕ) : ((2*(k+1)).factorial:ℝ)=
    (2*(k:ℝ)+2)*(2*(k:ℝ)+1)*((2*k).factorial:ℝ) := by
  rw [show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast; ring

theorem factorial_cast_succ (k : ℕ) : ((k+1).factorial:ℝ)=((k:ℝ)+1)*(k.factorial:ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

theorem a_choose (k : ℕ) : a k=(Nat.choose (2*k) k:ℝ)/4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [a_succ,ih,central_factor,central_factor,factorial_double_succ,factorial_cast_succ,pow_succ]
    unfold q
    have h : (k.factorial:ℝ)≠0 := by positivity
    field_simp [h]; ring

/-- Source Lemma 2.8(c) coefficient c_{m}, reindexed m=j+2. -/
noncomputable def sourceC (j : ℕ) : ℝ :=
    (2*((j:ℝ)+2)-3)/(4*(((j:ℝ)+2)-1)^2*(2*((j:ℝ)+2)-1))

theorem r_eq (j : ℕ) : r j=sourceC j/2 := by
  unfold r sourceC
  rw [show 2*((j:ℝ)+2)-3=2*(j:ℝ)+1 by ring,
    show (j:ℝ)+2-1=(j:ℝ)+1 by ring,
    show 2*((j:ℝ)+2)-1=2*(j:ℝ)+3 by ring]
  field_simp; ring

theorem d_source (k : ℕ) : d k=(1/2:ℝ)^k*(∏ j∈range k,sourceC j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [d_succ,ih,r_eq,prod_range_succ,pow_succ]; ring

end FromHH
