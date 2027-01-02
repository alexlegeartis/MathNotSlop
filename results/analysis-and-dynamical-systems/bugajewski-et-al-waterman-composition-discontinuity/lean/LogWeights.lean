import Core
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real Filter Finset
open scoped Topology
namespace Water
lemma lp (i : ℕ) : 0 < log ((i:ℝ)+2) := log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) i])
lemma log_water {α : ℝ} (ha : 0 < α) : Waterman (wlog α) := by
  refine ⟨fun i => Real.rpow_pos_of_pos (lp i) _, ?_, ?_⟩
  · intro i j h
    unfold wlog
    rw [Real.rpow_neg (lp i).le, Real.rpow_neg (lp j).le]
    simp only [← one_div]
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (lp i) _)
    exact Real.rpow_le_rpow (lp i).le
      (log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)) ha.le
  · intro hs
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 2).mp
    apply Summable.of_norm_bounded_eventually_nat hs
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2))
        tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually ((isLittleO_log_rpow_rpow_atTop α
      (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1))] with i h
    have hp := lp i
    have hv : log ((i:ℝ)+2)^α ≤ (i:ℝ)+2 := by
      simpa only [Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_pos
        (Real.rpow_pos_of_pos hp α),abs_of_pos (by positivity : 0 < (i:ℝ)+2)] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_ofNat]
    unfold wlog
    rw [Real.rpow_neg hp.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _) hv

lemma bv_major {α K : ℝ} (hK : 0 ≤ K) (x : ℝ → ℝ)
    (hx : ∀ i : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      wlog α i * |x v - x u| ≤ K * ((v-u) + 1/((i:ℝ)+2)^2)) :
    BV (wlog α) x := by
  let z : ℕ → ℝ := fun i => 1/((i:ℝ)+2)^2
  have hz : Summable z := by
    have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < (2:ℕ)))
    simpa [z] using h
  refine ⟨K*(1+∑' i, z i), ?_⟩
  rintro _ ⟨n,f,rfl⟩
  unfold total
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    hx i _ _ (f.ha i (mem_range.mp hi)) (f.hab i (mem_range.mp hi))
      (f.hb i (mem_range.mp hi)))).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (lengths f)
    (hz.sum_le_tsum _ (fun i _ => by positivity))) hK
end Water
