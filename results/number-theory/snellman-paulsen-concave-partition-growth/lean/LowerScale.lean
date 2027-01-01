import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
open Filter Real
namespace SPScale

def q (l : ℕ) : ℕ := 2^(4*l)
def size (l : ℕ) : ℕ := 4*l*(q l)^6
lemma bracket (k n : ℕ) (h : size k ≤ n) :
    ∃ l ≥ k, size l ≤ n ∧ n < size (l+1) := by
  have large (l : ℕ) : l ≤ size l := by
    unfold size q
    exact (show l ≤ 4*l by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let P := fun l => size l ≤ n
  let l := Nat.findGreatest P n
  refine ⟨l,Nat.le_findGreatest (P:=P) ((large k).trans h) h,
    Nat.findGreatest_spec (P:=P) ((large k).trans h) h,?_⟩
  by_contra! h'
  exact Nat.findGreatest_is_greatest (P:=P) (show l < l+1 by omega)
    ((large (l+1)).trans h') h'

lemma size_mono_bound {l : ℕ} (hl : 1 ≤ l) :
    size (l+1) ≤ 134217728 * l * q l ^ 6 := by
  have e : q (l+1) = q l * 16 := by unfold q; rw [Nat.mul_add,pow_add]; norm_num
  unfold size
  rw [e,mul_pow]
  calc
    _ ≤ 4*(2*l)*(q l ^ 6 * 16^6) := by gcongr; omega
    _ = _ := by ring

lemma log_size (l : ℕ) (hl : 1 ≤ l) :
    log (size (l+1) : ℝ) ≤ 60 * l := by
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  have e : (size (l+1) : ℝ) = 4*((l:ℝ)+1)*((2:ℝ)^(4*(l+1)))^6 := by
    simp [size,q]
  rw [e,log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  have h4 : log 4 ≤ 4 - 1 := log_le_sub_one_of_pos (by norm_num)
  have hl' := log_le_sub_one_of_pos (show (0:ℝ) < l+1 by positivity)
  push_cast
  nlinarith [log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_lt_d9.le (show (0:ℝ) ≤ l by positivity)]

lemma scale_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1/3:ℝ) * b ^ (2/3:ℝ))^3 = a * b^2 := by
  rw [mul_pow,← Real.rpow_mul_natCast ha,← Real.rpow_mul_natCast hb]
  norm_num

lemma scale_le {n l : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) (hu : n < size (l+1)) :
    (n:ℝ) ^ (1/3:ℝ) * log n ^ (2/3:ℝ) ≤ 10000 * l * (q l:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := (Real.log_le_log (by linarith : (0:ℝ) < n)
    (show (n:ℝ) ≤ size (l+1) by exact_mod_cast hu.le)).trans (log_size l hl)
  have hsize : (n:ℝ) ≤ 134217728 * l * (q l:ℝ)^6 := by
    exact_mod_cast hu.le.trans (size_mono_bound hl)
  have hb := Real.log_nonneg hn'
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [scale_cube _ _ (by positivity) hb]
  calc
    _ ≤ 134217728 * (l:ℝ) * (q l:ℝ)^6 * (60*l)^2 := by gcongr
    _ = 483183820800 * ((l:ℝ)^3 * (q l:ℝ)^6) := by ring
    _ ≤ 1000000000000 * ((l:ℝ)^3 * (q l:ℝ)^6) := by gcongr; norm_num
    _ = _ := by ring

lemma log_at_size {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (l : ℕ) (hl : 2 ≤ l)
    (h : 2^(l*q l^2/32) ≤ (size l+1)*p (size l)) :
    (l:ℝ)*(q l:ℝ)^2 ≤ 128 * log (p (size l)) := by
  have hq : 256 ≤ q l := by
    exact (show 256 = 2^(4*2) by norm_num).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : 4*2 ≤ 4*l))
  have hq' : (256:ℝ) ≤ q l := by exact_mod_cast hq
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hu : size l+1 ≤ size (l+1) := by
    have e : q (l+1) = q l * 16 := by unfold q; rw [Nat.mul_add,pow_add]; norm_num
    unfold size
    rw [e]
    apply Nat.succ_le_of_lt
    apply lt_of_lt_of_le (b := 4*(l+1)*q l^6)
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (show 0 < q l by omega) 6)
    · gcongr; omega
  have hs := (log_le_log (by positivity : 0 < ((size l:ℝ)+1))
    (show (size l:ℝ)+1 ≤ size (l+1) by exact_mod_cast hu)).trans (log_size l (by omega))
  let m := l*q l^2/32
  have hreal : (2:ℝ)^m ≤ ((size l:ℝ)+1)*(p (size l):ℝ) := by
    exact_mod_cast h
  have H := log_le_log (by positivity) hreal
  have hp' : (0:ℝ) < p (size l) := by exact_mod_cast hp _
  rw [Real.log_pow,Real.log_mul (by positivity) hp'.ne'] at H
  have hf : (l:ℝ)*(q l:ℝ)^2 ≤ 32*((m:ℝ)+1) := by
    exact_mod_cast (show l*q l^2 ≤ 32*(m+1) by unfold m; omega)
  have hbig := mul_le_mul_of_nonneg_left
    (show (65536:ℝ) ≤ (q l:ℝ)^2 by nlinarith) (show (0:ℝ) ≤ l by positivity)
  linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (show (0:ℝ) ≤ m by positivity)]

theorem lower (p : ℕ → ℕ) (hm : Monotone p) (hp : ∀ n, 0 < p n)
    (h : ∀ᶠ l in atTop, 2^(l*q l^2/32) ≤ (size l+1)*p (size l)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (1/3:ℝ) * log n ^ (2/3:ℝ) ≤ 1280000 * log (p n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (size (max k 2)),eventually_ge_atTop 1] with n hn hn'
  obtain ⟨l,hl,hlo,hhi⟩ := bracket _ _ hn
  have hx := log_at_size hp l (by omega) (hk l (by omega))
  have hy := log_le_log (show (0:ℝ) < p (size l) by exact_mod_cast hp _)
    (show (p (size l):ℝ) ≤ p n by exact_mod_cast hm hlo)
  linarith [scale_le (by omega : 1 ≤ l) hn' hhi]
end SPScale
