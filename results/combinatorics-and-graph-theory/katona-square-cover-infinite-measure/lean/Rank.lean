import Shift
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Katona
open Filter Set
open scoped ENNReal Topology
def rank (j : ℕ) := 8*(4^j)^2-1
def size (j : ℕ) : ℕ := 4^(j+1)
noncomputable def weight (j : ℕ) : ℝ≥0∞ := (1/2:ℝ≥0∞)^(j+1)
theorem card_gen j : Fintype.card (Gen (rank j)) = size j ^ 2 := by
  change Fintype.card (Fin (rank j+1) × Bool) = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold rank size
  have h : 0 < 8 * (4^j)^2 := by positivity
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 8*(4^j)^2),pow_succ]
  ring
theorem d_eq j : (Fintype.card (Gen (rank j)) : ℝ≥0∞) = (size j : ℝ≥0∞)^2 := by
  exact_mod_cast card_gen j
theorem u_le j :
    ENNReal.ofReal (Real.sqrt ((Fintype.card (Gen (rank j)) : ℝ)-1)) ≤ (size j : ℝ≥0∞) := by
  have E : (Fintype.card (Gen (rank j)) : ℝ) = (size j : ℝ)^2 := by exact_mod_cast card_gen j
  rw [E]
  have H := (Real.sqrt_le_sqrt (sub_le_self ((size j:ℝ)^2) (by norm_num : (0:ℝ)≤1))).trans_eq
      (Real.sqrt_sq (by positivity : 0≤(size j:ℝ)))
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by simp)
theorem size_ge j : 1 ≤ (size j : ℝ≥0∞) := by
  have h : 0 < size j := by unfold size; positivity
  exact_mod_cast (show 1 ≤ size j by omega)
theorem size_pos j : 0 < (size j : ℝ≥0∞) := zero_lt_one.trans_le (size_ge j)
theorem weight_pos j : 0 < weight j := ENNReal.pow_pos (ENNReal.div_pos (by norm_num) (by simp)) _
theorem weight_le j : weight j ≤ 1 := pow_le_one₀ zero_le (by norm_num : (1/2:ℝ≥0∞) ≤ 1)
theorem weight_top j : weight j ≠ ∞ := ((weight_le j).trans_lt ENNReal.one_lt_top).ne
theorem weight_total : ∑' j, weight j = 1 := by
  simp only [weight,one_div,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (a:=2) (by norm_num) (by simp)
theorem weight_size j : weight j * (size j : ℝ≥0∞) = (2:ℝ≥0∞)^(j+1) := by
  simp only [weight,size,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  congr 1
  rw [one_div,show (4:ℝ≥0∞)=2*2 by norm_num,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp),one_mul]
theorem weight_growth :
    Tendsto (fun j => weight j * (size j : ℝ≥0∞)/6) atTop (𝓝 ∞) := by
  have H : Tendsto (fun j : ℕ => (2:ℝ≥0∞)^j) atTop (𝓝 ∞) :=
    ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (by norm_num)
  have he (j : ℕ) : weight j * (size j : ℝ≥0∞)/6 = (2/6:ℝ≥0∞)*2^j := by
    rw [weight_size,pow_succ,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  have hC : (2/6:ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp : (6:ℝ≥0∞) ≠ ∞)).ne'
  have G := ENNReal.Tendsto.const_mul (a:=2/6) H (Or.inl (by simp))
  rw [ENNReal.mul_top hC] at G
  simpa only [he] using G
end Katona
