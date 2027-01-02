import Blocks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real Filter Topology
namespace Blocks
noncomputable section
def shift : ℝ := Real.exp (Real.exp 1)
def llog (k:ℕ) : ℝ := Real.log (Real.log ((k:ℝ)+shift))
def g (k:ℕ) : ℝ := 3*Real.sqrt ((k:ℝ)*llog k)
def h (j k:ℕ) : ℝ := (1+(k:ℝ)/(4*(n j:ℝ)))*Real.sqrt (n j)
lemma llog_ge (k:ℕ) : 1≤llog k := by
  have H : shift≤(k:ℝ)+shift := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have he : 0<shift := Real.exp_pos _
  have E := Real.log_le_log he H
  rw [shift,Real.log_exp] at E
  have D := Real.log_le_log (Real.exp_pos 1) E
  rwa [Real.log_exp] at D
lemma llog_mono : Monotone llog := by
  intro k l hk
  unfold llog
  apply Real.log_le_log
  · have H : Real.exp 1 ≤ Real.log ((k:ℝ)+shift) := by
      have E := Real.log_le_log (show 0<shift from Real.exp_pos _)
        (le_add_of_nonneg_left (Nat.cast_nonneg k) : shift≤(k:ℝ)+shift)
      rwa [shift,Real.log_exp] at E
    exact (Real.exp_pos 1).trans_le H
  · apply Real.log_le_log (by unfold shift; positivity)
    exact add_le_add_left (show (k:ℝ)≤(l:ℝ) by exact_mod_cast hk) shift
lemma g_strict : StrictMono g := by
  intro k l hk
  unfold g
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.sqrt_lt_sqrt (mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0:ℝ)≤1).trans (llog_ge _)))
  have H := mul_lt_mul_of_pos_right (show (k:ℝ)<l by exact_mod_cast hk) ((by norm_num : (0:ℝ)<1).trans_le (llog_ge k))
  exact H.trans_le (mul_le_mul_of_nonneg_left (llog_mono hk.le) (Nat.cast_nonneg l))
lemma n_pos {j:ℕ} (hj:0<j) : 0<n j := lt_of_lt_of_le (by positivity) (grows hj)
lemma n_ge_two {j:ℕ} (hj:0<j) : 2≤n j := (Nat.pow_le_pow_right (by decide : 0<2) hj).trans (grows hj)
lemma nb (k:ℕ) : ∃ j:ℕ,k≤n (j+1) :=
  ⟨k,(Nat.le_succ k).trans (n_strict.id_le (k+1))⟩
def idx (k:ℕ) : ℕ := Nat.find (nb k)
lemma idx_right (k:ℕ) : k≤n (idx k+1) := Nat.find_spec (nb k)
lemma idx_left {k:ℕ} (hk:0<k) : n (idx k)<k := by
  by_cases q:idx k=0
  · simpa [q,n] using hk
  · have hh : idx k - 1 < idx k := Nat.sub_lt (Nat.pos_of_ne_zero q) (by decide)
    have E : ¬ k ≤ n ((idx k - 1) + 1) := Nat.find_min (nb k) (show idx k - 1 < Nat.find (nb k) from hh)
    have h1 : 1 ≤ idx k := Nat.one_le_iff_ne_zero.mpr q
    rw [Nat.sub_add_cancel h1] at E
    omega
lemma idx_at {k j:ℕ} (hl:n j<k) (hr:k≤n (j+1)) : idx k=j := by
  have hi : idx k≤j := Nat.find_min' (nb k) hr
  apply le_antisymm hi
  by_contra! h
  have H := n_strict.monotone (Nat.succ_le_of_lt h : idx k+1≤j)
  exact (not_lt_of_ge ((idx_right k).trans H)) hl
lemma idx_mono : Monotone idx := by
  intro k l hkl
  exact Nat.find_min' (nb k) (hkl.trans (idx_right l))
lemma h_lower {j k:ℕ} (hj:0<j) : Real.sqrt (n j:ℝ) ≤ h j k := by
  unfold h
  apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
  have hp : 0<(n j:ℝ) := by exact_mod_cast n_pos hj
  linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0≤4*(n j:ℝ) by positivity)]
lemma h_upper {j k:ℕ} (hj:0<j) (hk:k≤n j) : h j k ≤ (5/4:ℝ)*Real.sqrt (n j) := by
  unfold h
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hp : 0<(n j:ℝ) := by exact_mod_cast n_pos hj
  have H : (k:ℝ)≤n j := by exact_mod_cast hk
  have E : (k:ℝ)/(4*(n j:ℝ))≤1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith
lemma h_strict {j:ℕ} (hj:0<j) : StrictMono (h j) := by
  intro k l hkl
  unfold h
  have hp : 0<(n j:ℝ) := by exact_mod_cast n_pos hj
  have H : (k:ℝ)<(l:ℝ) := by exact_mod_cast hkl
  have J := (div_lt_div_iff_of_pos_right (show 0<4*(n j:ℝ) by positivity)).mpr H
  exact mul_lt_mul_of_pos_right (add_lt_add_right J 1) (Real.sqrt_pos.2 hp)
lemma h_jump {j:ℕ} (hj:0<j) :
    (5/4:ℝ)*Real.sqrt (n j) < Real.sqrt (n (j+1):ℝ) := by
  have hp : (2:ℝ)≤n j := by exact_mod_cast n_ge_two hj
  have hs : ((n j:ℝ)^8)≤n (j+1) := by exact_mod_cast jump hj
  have H : 2*(n j:ℝ)≤(n j:ℝ)^8 := by
    calc 2*(n j:ℝ) ≤ (n j:ℝ)^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have H1 := Real.sq_sqrt (show 0≤(n j:ℝ) by positivity)
  have H2 := Real.sq_sqrt (show 0≤(n (j+1):ℝ) by positivity)
  have HH : (5/4:ℝ)^2*(n j:ℝ) < n (j+1) := by nlinarith
  by_contra! C
  have HH' := mul_self_le_mul_self (Real.sqrt_nonneg (n (j+1):ℝ)) C
  nlinarith
def a (k:ℕ) : ℝ := min (g k) (h (idx k+1) k)
lemma a_block {k j:ℕ} (hl:n j<k) (hr:k≤n (j+1)) :
    a k=min (g k) (h (j+1) k) := by rw [a,idx_at hl hr]
lemma a_le_g (k:ℕ) : a k≤g k := min_le_left _ _
lemma a_strict : StrictMono a := by
  intro k l hkl
  unfold a
  apply min_lt_min (g_strict hkl)
  rcases (idx_mono hkl.le).eq_or_lt with q|q
  · rw [q]; exact h_strict (Nat.succ_pos _) hkl
  · have h1 := h_upper (Nat.succ_pos (idx k)) (idx_right k)
    have h2 := h_jump (Nat.succ_pos (idx k))
    have h3 : n (idx k+1+1)≤n (idx l+1) := n_strict.monotone (by omega)
    have h4 : Real.sqrt (n (idx k+1+1):ℝ)≤Real.sqrt (n (idx l+1):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast h3)
    exact h1.trans_lt (h2.trans_le (h4.trans (h_lower (Nat.succ_pos (idx l)))))
lemma a_lower (k:ℕ) : Real.sqrt (k:ℝ)≤a k := by
  unfold a
  apply le_min
  · unfold g
    have H : (k:ℝ)≤(k:ℝ)*llog k := by nlinarith [llog_ge k]
    have HH := Real.sqrt_le_sqrt H
    exact HH.trans (by nlinarith [Real.sqrt_nonneg ((k:ℝ)*llog k)])
  · exact (Real.sqrt_le_sqrt (by exact_mod_cast idx_right k)).trans (h_lower (Nat.succ_pos _))
lemma a_pos {k:ℕ} (hk:0<k) : 0<a k :=
  (Real.sqrt_pos.2 (by exact_mod_cast hk)).trans_le (a_lower k)
lemma a_tendsto : Tendsto a atTop atTop :=
  tendsto_atTop_mono a_lower (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
lemma a_endpoint (j:ℕ) : a (n (j+1))≤(5/4:ℝ)*Real.sqrt (n (j+1):ℝ) := by
  rw [a_block (n_strict (Nat.lt_succ_self j)) le_rfl]
  exact (min_le_right _ _).trans (h_upper (Nat.succ_pos _) le_rfl)
end
end Blocks
