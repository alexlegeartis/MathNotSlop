import Ratio
import Mathlib.Tactic
namespace Trace
lemma rcInc {x y : ℝ} {k : ℕ} (hk : 0 < k) (hx : (k:ℝ) ≤ x) (hxy : x < y) :
    rchoose x k < rchoose y k := by
  have h := ratio_strict hk hx hxy
  have h0 (a : ℝ) : rchoose a 0 = 1 := by simp [rchoose]
  simpa only [h0,one_mul] using h

-- Compare the two secants after normalizing by opposite endpoint values.
set_option maxHeartbeats 900000 in
lemma rcAux {x y z : ℝ} {k : ℕ} (hk : 0 < k) (hx : (k:ℝ) ≤ x)
    (hxy : x < y) (hyz : y < z) :
    rchoose x k * (rchoose z k - rchoose y k) * (y-x) <
    rchoose z k * (rchoose y k - rchoose x k) * (z-y) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h0 : (k:ℝ) < x := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hx
    have hc : rchoose x (k+1) < rchoose z (k+1) :=
      rcInc (Nat.succ_pos k) hx (hxy.trans hyz)
    have h1 := mul_pos (mul_pos (rchoose_pos (h0.trans hxy).le) (sub_pos.mpr hxy)) (sub_pos.mpr hyz)
    rw [rchoose_step x k,rchoose_step z k,div_lt_div_iff_of_pos_right (by positivity)] at hc
    have hp : (0:ℝ) < k+1 := by positivity
    have h3 := mul_lt_mul_of_pos_left hc h1
    have hprev : rchoose x k * (rchoose z k - rchoose y k) * (y-x) ≤
        rchoose z k * (rchoose y k - rchoose x k) * (z-y) := by
      by_cases h : k = 0
      · subst k; simp [rchoose]
      · exact (ih (by omega) h0.le).le
    have h4 := mul_le_mul_of_nonneg_right hprev
      (mul_nonneg (sub_pos.mpr h0).le (sub_pos.mpr (h0.trans (hxy.trans hyz))).le)
    simp only [rchoose_step x k,rchoose_step y k,rchoose_step z k]
    field_simp
    linarith only [h4,h3]

lemma rcAdjacent {x y z : ℝ} {k : ℕ} (hk : 0 < k) (hx : ((k+1:ℕ):ℝ) ≤ x)
    (hxy : x < y) (hyz : y < z) :
    (rchoose y (k+1)-rchoose x (k+1))*(rchoose z k-rchoose y k) <
    (rchoose z (k+1)-rchoose y (k+1))*(rchoose y k-rchoose x k) := by
  have h := rcAux hk (le_trans (by exact_mod_cast Nat.le_succ k) hx) hxy hyz
  rw [rchoose_step y k,rchoose_step x k,rchoose_step z k]
  field_simp
  linarith only [h]

lemma rcChord {x y z : ℝ} {e r : ℕ} (he : 0 < e) (hr : e < r) (hx : (r:ℝ) ≤ x)
    (hxy : x < y) (hyz : y < z) :
    (rchoose y r-rchoose x r)*(rchoose z e-rchoose y e) <
    (rchoose z r-rchoose y r)*(rchoose y e-rchoose x e) := by
  induction r with
  | zero => omega
  | succ k ih =>
    have hk : e ≤ k := by omega
    have h0 : (k:ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_succ k) hx
    have ht := rcAdjacent (show 0 < k by omega) hx hxy hyz
    rcases hk.eq_or_lt with h|h
    · subst k; exact ht
    have h1 := mul_lt_mul_of_pos_right ht
      (sub_pos.mpr (rcInc he ((le_trans (by exact_mod_cast hk) h0).trans hxy.le) hyz))
    have h2 := mul_lt_mul_of_pos_left (ih h h0)
      (sub_pos.mpr (rcInc (Nat.succ_pos k) (hx.trans hxy.le) hyz))
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (rcInc (show 0 < k by omega) (h0.trans hxy.le) hyz)).le
    linarith only [h1,h2]
end Trace
