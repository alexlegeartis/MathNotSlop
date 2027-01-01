import Blocks
import Hit
import StrictGap
import ArrivalLimits
import NullStat
import Cut
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

def bad : Set Ω := {ω | ∀ j : ℕ, 1 ≤ j → ¬ (2 ≤ ω j ∧ 0 < ω (j+1) ∧ ω (j+1) ≤ 1/5)}
lemma bad_meas : MeasurableSet bad := by
  have E : bad = ⋂ j : ℕ, if 1 ≤ j then {ω : Ω | ¬ (2 ≤ ω j ∧ 0 < ω (j+1) ∧ ω (j+1) ≤ 1/5)} else univ := by
    ext ω; simp only [bad,mem_setOf_eq,mem_iInter]
    constructor
    · intro h j; split <;> first | exact h j ‹1 ≤ j› | exact Set.mem_univ _
    · intro h j hj; simpa [hj] using h j
  rw [E]
  apply MeasurableSet.iInter; intro j
  split
  · exact ((measurableSet_le measurable_const (eval_meas j)).inter
        ((measurableSet_lt measurable_const (eval_meas (j+1))).inter
          (measurableSet_le (eval_meas (j+1)) measurable_const))).compl
  · exact MeasurableSet.univ
lemma pair_ae : ∀ᵐ ω ∂μ, ∃ j : ℕ, 1 ≤ j ∧ 2 ≤ ω j ∧ 0 < ω (j+1) ∧ ω (j+1) ≤ 1/5 := by
  let a : ℕ→ℝ := fun i => if i = 1 then 2 else 1/10
  let b : ℕ→ℝ := fun i => if i = 1 then 3 else 1/5
  let P := prefixEvent 3 a b
  let A' := (fun (ω : Ω) i => ω (3+i)) ⁻¹' bad
  have hp : 0 < μ P := prefix_prob 3 a b
    (fun i _ => by dsimp [a]; split <;> norm_num)
    (fun i _ => by dsimp [a,b]; split <;> simp_all <;> norm_num)
  have he : μ A'=μ bad := by
    change μ ((fun (ω : Ω) i => ω (3+i)) ⁻¹' bad) = μ bad
    rw [← Measure.map_apply (shift_meas 3) bad_meas,shift_law]
  have hsub : bad ⊆ A' := by
    intro ω hw j hj
    have H := hw (3+j) (by omega)
    simpa [Nat.add_assoc] using H
  have hd : Disjoint P bad := Set.disjoint_left.mpr fun ω hP hbad => by
    have H := hP 1 (by omega)
    have J := hP 2 (by omega)
    change a 1 < ω 1 ∧ ω 1 ≤ b 1 at H
    change a 2 < ω 2 ∧ ω 2 ≤ b 2 at J
    norm_num [a,b] at H J
    exact hbad 1 (by omega) ⟨H.1.le,by linarith [J.1],J.2⟩
  have hind : μ (P∩A') = μ P*μ A' := by
    rw [he]; exact prefix_tail 3 a b bad_meas
  have hz := hit_cancel bad_meas he hsub hp hd hind
  rw [ae_iff]
  have E : {ω : Ω | ¬ ∃ j : ℕ, 1 ≤ j ∧ 2 ≤ ω j ∧ 0 < ω (j+1) ∧ ω (j+1) ≤ 1/5} = bad := by
    ext ω; simp only [bad,mem_setOf_eq]; push_neg; tauto
  rw [E]; exact hz

lemma positive_G : ∀ᵐ ω ∂μ, ∃ n : ℕ, 0 < G n ω := by
  filter_upwards [eval_pos,pair_ae] with ω hp hpair
  obtain ⟨j,hj,hc,hd,hd'⟩ := hpair
  have H := Tent.strict_gap (gamma ω j) (j:ℝ) (ω j) (ω (j+1)) (gamma_pos hp (by omega)) (by exact_mod_cast hj) hc hd hd'
  have H' : 0 < chord (xarr ω) logRank j (j+1) (j+2) := by
    unfold chord frac xarr logRank
    rw [show j+2 = (j+1)+1 by omega, gamma_succ ω (j+1), gamma_succ ω j]
    push_cast
    simpa [add_assoc] using H
  refine ⟨j+2, H'.trans_le ?_⟩
  simpa only [G,one_mul] using (le_stat (show 0 < j by omega) (show j < j+1 by omega) (show j+1 < j+2 by omega) (le_refl (j+2)) (xarr ω) logRank (fun _=>1))

lemma B_lower {w : ℕ→ℕ→ℝ} {m : ℝ} (hm : 0 < m)
    (hw : ∀ n j, 1 < j → j < n → m ≤ w n j) {n N : ℕ} (hN : N ≤ n) (ω : Ω) :
    m*G N ω ≤ B w n ω := by
  have H : G N ω ≤ B w n ω/m := by
    unfold G B
    apply stat_le (div_nonneg (stat_nonneg ..) hm.le)
    intro i j k hi hij hjk hk
    simp only [one_mul]
    by_cases h : 0 ≤ chord (xarr ω) logRank i j k
    · exact (le_div_iff₀ hm).2 (by
        calc chord (xarr ω) logRank i j k * m ≤ chord (xarr ω) logRank i j k * w n j :=
              mul_le_mul_of_nonneg_left (hw n j (by omega) (by omega)) h
          _ = w n j*chord (xarr ω) logRank i j k := mul_comm ..
          _ ≤ _ := le_stat hi hij hjk (hk.trans hN) _ _ _)
    · exact (le_of_not_ge h).trans (div_nonneg (stat_nonneg ..) hm.le)
  rw [mul_comm]; exact (le_div_iff₀ hm).1 H

lemma B_positive_tail {w : ℕ→ℕ→ℝ} {m α : ℝ} (hm : 0 < m) (ha : α < 1)
    (hw : ∀ n j, 1 < j → j < n → m ≤ w n j) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, ENNReal.ofReal α < Cut.tail μ (B w n) a := by
  let A (N : ℕ) := {ω : Ω | (1:ℝ)/(N+1) < m*G N ω}
  have hmono : Monotone A := by
    intro N n hn ω h
    change 1/((n:ℝ)+1) < m*G n ω
    have H := G_mono ω hn
    have K := mul_le_mul_of_nonneg_left H hm.le
    have R : (1:ℝ)/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact R.trans_lt (lt_of_lt_of_le h K)
  have hu : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, A N := by
    filter_upwards [positive_G] with ω h
    rcases h with ⟨N,hN⟩
    obtain ⟨K,hK⟩ := exists_nat_gt (1/(m*G N ω))
    let J := max N K
    have hJ : (1:ℝ)/(m*G N ω) < J+1 := by
      have hh : (K:ℝ) ≤ J := by exact_mod_cast le_max_right N K
      linarith
    have H : 1/((J:ℝ)+1) < m*G N ω := by
      have h := (div_lt_iff₀ (mul_pos hm hN)).1 hJ
      exact (div_lt_iff₀ (by positivity : 0 < (J:ℝ)+1)).2 (by linarith)
    exact mem_iUnion.mpr ⟨J,H.trans_le (mul_le_mul_of_nonneg_left (G_mono ω (le_max_left N K)) hm.le)⟩
  have hU : (⋃ N, A N) =ᵐ[μ] univ := hu.mono fun ω h => propext (iff_of_true h (mem_univ ω))
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [measure_congr hU,measure_univ] at hlim
  obtain ⟨N,hN⟩ := (hlim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr ha))).exists
  refine ⟨1/((N:ℝ)+1),by positivity,N,?_⟩
  intro n hn
  apply hN.trans_le
  apply measure_mono
  intro ω hω
  exact hω.trans_le (B_lower hm hw hn ω)
end
end SP
