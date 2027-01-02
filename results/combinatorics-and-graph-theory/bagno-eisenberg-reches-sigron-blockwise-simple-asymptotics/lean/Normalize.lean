import Retained
import BlockEval
import Ratio
import Mathlib.Data.Nat.Choose.Cast
namespace Blockwise
open Finset BlockEval
noncomputable section
def sProb (n : ℕ) : ℝ := sc n / (n.factorial:ℝ)
def wProb (n : ℕ) : ℝ := wc n / (n.factorial:ℝ)
def rProb (n : ℕ) : ℝ := rc n / (n.factorial:ℝ)
lemma normalize (n r x : ℕ) (a : ℝ) :
    a * x / (n.factorial:ℝ) =
      (a * (((n-r).factorial:ℝ) / n.factorial)) * ((x:ℝ)/(n-r).factorial) := by
  have h : (0:ℝ)<(n-r).factorial := by exact_mod_cast Nat.factorial_pos _
  have g : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp <;> ring
lemma capTerm (n r x : ℕ) (hn : 24 ≤ n) (hr : r ≤ 12) (hx : x ≤ (n-r).factorial)
    (a b : ℝ) (ha : 0≤a) (hab : a ≤ b) :
    a * x / (n.factorial:ℝ) ≤ b * (2/(n:ℝ))^r := by
  have h : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ b * ((n-r).factorial:ℝ) / n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul hab (by exact_mod_cast hx) (by positivity) (ha.trans hab)) h.le
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (factor_ratio_bound n r hn hr) (ha.trans hab)

lemma term1 (n : ℕ) (hn : 24≤n) :
    ((2*(n-3):ℕ):ℝ) * (sc (n-3):ℝ) / n.factorial =
      a1 (1/(n:ℝ)) * sProb (n-3) ∧
    ((2*(n-3):ℕ):ℝ) * (sc (n-3):ℝ) / n.factorial ≤ 16/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  constructor
  · rw [normalize n 3,factor_ratio_eq n 3 (by omega)]
    unfold sProb a1
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 3≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 3 _ hn (by decide) (sc_le (n-3)) _ (2*(n:ℝ)) (by positivity) ?_).trans ?_
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 3≤n)]; norm_num <;> linarith
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma term2 (n : ℕ) (hn : 24≤n) :
    ((6*(n-4):ℕ):ℝ) * (sc (n-4):ℝ) / n.factorial =
      a2 (1/(n:ℝ)) * sProb (n-4) ∧
    ((6*(n-4):ℕ):ℝ) * (sc (n-4):ℝ) / n.factorial ≤ 96/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  have p3 : 0 < (n:ℝ)-3 := by linarith
  constructor
  · rw [normalize n 4,factor_ratio_eq n 4 (by omega)]
    unfold sProb a2
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 4≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    try rw [Nat.cast_sub (by omega : 3≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 4 _ hn (by decide) (sc_le (n-4)) _ (6*(n:ℝ)) (by positivity) ?_).trans ?_
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 4≤n)]; norm_num <;> linarith
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma term3 (n : ℕ) (hn : 24≤n) :
    ((46*(n-5):ℕ):ℝ) * (sc (n-5):ℝ) / n.factorial =
      a3 (1/(n:ℝ)) * sProb (n-5) ∧
    ((46*(n-5):ℕ):ℝ) * (sc (n-5):ℝ) / n.factorial ≤ 1472/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  have p3 : 0 < (n:ℝ)-3 := by linarith
  have p4 : 0 < (n:ℝ)-4 := by linarith
  constructor
  · rw [normalize n 5,factor_ratio_eq n 5 (by omega)]
    unfold sProb a3
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 5≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    try rw [Nat.cast_sub (by omega : 3≤n)]
    try rw [Nat.cast_sub (by omega : 4≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 5 _ hn (by decide) (sc_le (n-5)) _ (46*(n:ℝ)) (by positivity) ?_).trans ?_
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 5≤n)]; norm_num <;> linarith
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma term4 (n : ℕ) (hn : 24≤n) :
    ((4*(n-6).choose 2:ℕ):ℝ) * (sc (n-6):ℝ) / n.factorial =
      a4 (1/(n:ℝ)) * sProb (n-6) ∧
    ((4*(n-6).choose 2:ℕ):ℝ) * (sc (n-6):ℝ) / n.factorial ≤ 128/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  have p3 : 0 < (n:ℝ)-3 := by linarith
  have p4 : 0 < (n:ℝ)-4 := by linarith
  have p5 : 0 < (n:ℝ)-5 := by linarith
  constructor
  · rw [normalize n 6,factor_ratio_eq n 6 (by omega)]
    unfold sProb a4
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 6≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    try rw [Nat.cast_sub (by omega : 3≤n)]
    try rw [Nat.cast_sub (by omega : 4≤n)]
    try rw [Nat.cast_sub (by omega : 5≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 6 _ hn (by decide) (sc_le (n-6)) _ (2*(n:ℝ)^2) (by positivity) ?_).trans ?_
    · rw [Nat.cast_mul,Nat.cast_choose_two,Nat.cast_sub (by omega : 6≤n)]; norm_num; nlinarith
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma term5 (n : ℕ) (hn : 24≤n) :
    ((8:ℕ):ℝ) * (wc (n-3):ℝ) / n.factorial =
      a5 (1/(n:ℝ)) * wProb (n-3) ∧
    ((8:ℕ):ℝ) * (wc (n-3):ℝ) / n.factorial ≤ 64/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  constructor
  · rw [normalize n 3,factor_ratio_eq n 3 (by omega)]
    unfold wProb a5
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 3≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 3 _ hn (by decide) (wc_le (n-3)) _ (8) (by positivity) ?_).trans ?_
    · norm_num
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma term6 (n : ℕ) (hn : 24≤n) :
    ((30:ℕ):ℝ) * (wc (n-4):ℝ) / n.factorial =
      a6 (1/(n:ℝ)) * wProb (n-4) ∧
    ((30:ℕ):ℝ) * (wc (n-4):ℝ) / n.factorial ≤ 480/(n:ℝ)^2 := by
  have h : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have p1 : 0 < (n:ℝ)-1 := by linarith
  have p2 : 0 < (n:ℝ)-2 := by linarith
  have p3 : 0 < (n:ℝ)-3 := by linarith
  constructor
  · rw [normalize n 4,factor_ratio_eq n 4 (by omega)]
    unfold wProb a6
    congr 1
    norm_num [Finset.prod_range_succ,Nat.cast_choose_two,Nat.cast_sub (by omega : 4≤n)]
    try rw [Nat.cast_sub (by omega : 1≤n)]
    try rw [Nat.cast_sub (by omega : 2≤n)]
    try rw [Nat.cast_sub (by omega : 3≤n)]
    norm_num <;> field_simp <;> ring
  · refine (capTerm n 4 _ hn (by decide) (wc_le (n-4)) _ (30) (by positivity) ?_).trans ?_
    · norm_num
    · field_simp <;> nlinarith [show (1:ℝ) ≤ n by linarith, sq_nonneg ((n:ℝ)-1)]
lemma six_normalized (n : ℕ) (hn : 24≤n) :
    (sixCount n:ℝ) / n.factorial =
      a1 (1/n)*sProb (n-3)+a2 (1/n)*sProb (n-4)+a3 (1/n)*sProb (n-5)+
      a4 (1/n)*sProb (n-6)+a5 (1/n)*wProb (n-3)+a6 (1/n)*wProb (n-4) ∧
    (sixCount n:ℝ) / n.factorial ≤ 3000/(n:ℝ)^2 := by
  obtain ⟨e1,b1⟩ := term1 n hn
  obtain ⟨e2,b2⟩ := term2 n hn
  obtain ⟨e3,b3⟩ := term3 n hn
  obtain ⟨e4,b4⟩ := term4 n hn
  obtain ⟨e5,b5⟩ := term5 n hn
  obtain ⟨e6,b6⟩ := term6 n hn
  unfold sixCount
  simp only [Nat.cast_add,Nat.cast_mul,add_div] at *
  constructor
  · rw [e1,e2,e3,e4,e5,e6]
  · have H : 0 ≤ 1/(n:ℝ)^2 := by positivity
    simp only [div_eq_mul_inv] at *
    linarith
end
end Blockwise
