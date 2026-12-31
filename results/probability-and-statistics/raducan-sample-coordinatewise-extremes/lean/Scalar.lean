import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace RRRZ
noncomputable section
open Real
def w (n : ℕ) (s : ℝ) := (1-s)^(n-1)
def v (n : ℕ) (s : ℝ) := s*w n s
def tail (n : ℕ) (δ s : ℝ) := if δ < s then w n s else 0
def pair (n : ℕ) (δ s t : ℝ) :=
  if s ≤ δ ∧ t ≤ δ then (1-s-t)^(n-2) else 0

lemma w_nonneg (n : ℕ) {s : ℝ} (hs : s ≤ 1) : 0 ≤ w n s :=
  pow_nonneg (sub_nonneg.mpr hs) _
lemma w_le_one (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : w n s ≤ 1 :=
  pow_le_one₀ (sub_nonneg.mpr hs') (by linarith)
lemma pow_exp {s : ℝ} (hs : s ≤ 1) (k : ℕ) : (1-s)^k ≤ Real.exp (-(k:ℝ)*s) := by
  rw [show -(k:ℝ)*s = (k:ℝ)*(-s) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) _
lemma pow_split {s : ℝ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    w n s = w m s * (1-s)^(n-m) := by
  unfold w
  rw [← pow_add]; congr 1; omega

lemma half_bounds {n : ℕ} (hn : 2 ≤ n) :
    let m := n/2
    1 ≤ m ∧ m ≤ n ∧ (n:ℝ) ≤ 3*(m:ℝ) ∧ (n:ℝ)/2 ≤ ((n-m:ℕ):ℝ) := by
  dsimp
  have ha : n ≤ 3*(n/2) := by omega
  have hb : n ≤ 2*(n-n/2) := by omega
  have hc : n/2 ≤ n := by omega
  refine ⟨by omega,hc,by exact_mod_cast ha,?_⟩
  have hb' : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by exact_mod_cast hb
  linarith

lemma v_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    v n s ≤ (2/(n:ℝ))*w (n/2) s := by
  obtain ⟨hm,hmn,_,hk⟩ := half_bounds hn
  let k := n-n/2
  have hnp : 0 < (n:ℝ) := by positivity
  have hkp : 0 < (k:ℝ) := by dsimp [k]; linarith
  have h1 : s*(1-s)^k ≤ s*Real.exp (-(k:ℝ)*s) :=
    mul_le_mul_of_nonneg_left (pow_exp hs' k) hs
  have h2 := Real.mul_exp_neg_le_exp_neg_one ((k:ℝ)*s)
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hk2 : (k:ℝ)*(s*Real.exp (-(k:ℝ)*s)) ≤ 1 := by
    calc
      _ = ((k:ℝ)*s)*Real.exp (-((k:ℝ)*s)) := by ring
      _ ≤ _ := h2.trans he
  have h3 : s*Real.exp (-(k:ℝ)*s) ≤ 1/(k:ℝ) := (le_div_iff₀ hkp).2 (by linarith only [hk2, mul_comm (k:ℝ) (s*Real.exp (-(k:ℝ)*s))])
  have h4 : 1/(k:ℝ) ≤ 2/(n:ℝ) := by
    apply (div_le_div_iff₀ hkp hnp).2
    dsimp [k]; linarith
  unfold v
  rw [pow_split hm hmn, ← mul_assoc, mul_comm s (w (n/2) s), mul_assoc, mul_comm (w (n/2) s)]
  exact mul_le_mul_of_nonneg_right (h1.trans (h3.trans h4)) (w_nonneg _ hs')

lemma tail_bound {n : ℕ} (hn : 2 ≤ n) {s δ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hd : 0 ≤ δ) : tail n δ s ≤ Real.exp (-(n:ℝ)*δ/2)*w (n/2) s := by
  obtain ⟨hm,hmn,_,hk⟩ := half_bounds hn
  unfold tail
  split_ifs with h
  · rw [pow_split hm hmn, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (w_nonneg _ hs')
    apply (pow_exp hs' _).trans
    apply Real.exp_le_exp.mpr
    have hh : ((n-n/2:ℕ):ℝ)*s ≥ ((n:ℝ)/2)*δ := by gcongr
    linarith
  · exact mul_nonneg (Real.exp_nonneg _) (w_nonneg _ hs')

lemma near_pair {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 1/4) (ht' : t ≤ 1/4) :
    w n s*w n t*(1-2*(n:ℝ)*s*t) ≤ (1-s-t)^(n-2) := by
  let D := (1-s)*(1-t)
  have hD0 : 0 ≤ D := by dsimp [D]; exact mul_nonneg (by linarith) (by linarith)
  have hD1 : D ≤ 1 := by
    dsimp [D]
    nlinarith [mul_nonneg hs (show 0 ≤ 1-t by linarith)]
  have hD2 : 1/2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ 1/4-s by linarith) (show 0 ≤ 1/4-t by linarith)]
  have hz : 0 ≤ 1-2*s*t := by nlinarith [mul_nonneg (show 0 ≤ 1/4-s by linarith) ht]
  have hST : 0 ≤ s*t := mul_nonneg hs ht
  have hA : D*(1-2*s*t) ≤ 1-s-t := by
    dsimp [D] at hD2 ⊢
    nlinarith [mul_nonneg (show 0 ≤ 2*((1-s)*(1-t))-1 by linarith) hST]
  have hB := pow_le_pow_left₀ (mul_nonneg hD0 hz) hA (n-2)
  rw [mul_pow] at hB
  have hBern := one_add_mul_sub_le_pow (a := 1-2*s*t) (by linarith) (n-2)
  have hnc : ((n-2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 2
  have hBern' : 1-2*(n:ℝ)*s*t ≤ (1-2*s*t)^(n-2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnc) hST]
  by_cases h : 0 ≤ 1-2*(n:ℝ)*s*t
  · have hDpow : D^(n-1) ≤ D^(n-2) := pow_le_pow_of_le_one hD0 hD1 (by omega)
    have hw : w n s*w n t = D^(n-1) := by simp [w,D,mul_pow]
    rw [hw]
    exact (mul_le_mul hDpow hBern' h (pow_nonneg hD0 _)).trans hB
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (w_nonneg _ (by linarith)) (w_nonneg _ (by linarith))) (le_of_not_ge h)).trans (pow_nonneg (by linarith) _)

lemma pair_bound {n : ℕ} (hn : 2 ≤ n) {s t δ : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hδ : δ ≤ 1/4) :
    w n s*w n t - tail n δ s*w n t - w n s*tail n δ t -
      2*(n:ℝ)*v n s*v n t ≤ pair n δ s t := by
  have hv : 0 ≤ 2*(n:ℝ)*v n s*v n t := by
    unfold v
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hs (w_nonneg _ hs'))) (mul_nonneg ht (w_nonneg _ ht'))
  by_cases h1 : s ≤ δ <;> by_cases h2 : t ≤ δ
  · simp only [pair,tail,v,h1,h2,not_lt.mpr h1,not_lt.mpr h2, and_self, if_true, if_false, zero_mul, mul_zero, sub_zero]
    calc
      _ = w n s*w n t*(1-2*(n:ℝ)*s*t) := by ring
      _ ≤ _ := near_pair hn hs ht (h1.trans hδ) (h2.trans hδ)
  · simp [pair,tail,h1,h2,not_lt.mpr h1,lt_of_not_ge h2]; linarith
  · simp [pair,tail,h1,h2,lt_of_not_ge h1,not_lt.mpr h2]; linarith
  · simp [pair,tail,h1,h2,lt_of_not_ge h1,lt_of_not_ge h2]
    have := mul_nonneg (w_nonneg n hs') (w_nonneg n ht')
    linarith
end
end RRRZ
#print axioms RRRZ.v_bound
#print axioms RRRZ.tail_bound
#print axioms RRRZ.pair_bound
